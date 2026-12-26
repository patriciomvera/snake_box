import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4342021) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (leaf 39035280089091) (.fork (leaf 13745036271623) (leaf 22541129293831))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 31338833059849) (leaf 48933166587913))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 43431850270727))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4292879) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128))) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 683387635040034771392100712452) (leaf 48933971894293))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64327134912533) (leaf 4342037)) (.fork (leaf 17044108140551) (.fork (leaf 47830433718279) (leaf 48934106112023)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292363247137775041065943048))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953378329) (.fork (leaf 4276505) (leaf 4342041))) (.fork (leaf 85216110813211) (.fork (leaf 698225385127853240133640929290) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 34636831121435))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 29140078338053) (leaf 55528357404677))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 727958917284696619459446849542) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 57728185999397))) (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441))) (.fork (leaf 4374825) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 95111044505643))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 34637770743847) (leaf 96214717030447)))) (.fork (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 4210991) (.fork (leaf 26941189365801) (leaf 26941189365777))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 98414008639539))) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 57, 89] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 31339772715033)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (leaf 35737953443865) (.fork (leaf 34638576115739) (leaf 34638576050203))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356211759))) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 4211007))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391237) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 48934106505287) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 827006209980988204657079271438))) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211023) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 51133398212635) (leaf 67626072629275)))) (.fork (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718491165))) (.fork (leaf 4366867) (.fork (leaf 124801348558915) (leaf 876496006111077417330701516834))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4243813) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 62129453998121))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (leaf 62129856929871) (.fork (leaf 62129856897103) (leaf 62129856897071))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856700463) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 65428660183123) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 926053502972490749277473914934) (.fork (leaf 4358519) (leaf 4301323))) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4325757) (leaf 4391293))) (.fork (leaf 4235779) (.fork (leaf 70926889525313) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 108311895646339))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4571525) (leaf 109411004637315))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 110510650499207))) (.fork (leaf 110510650499205) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113811198713999) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4505999) (.fork (leaf 88520417992841) (leaf 114909770817679)))) (.fork (.fork (leaf 97317584773137) (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433))) (.fork (leaf 4424081) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 1005271995260933923337441165334) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (leaf 88521357615255) (.fork (leaf 123705863954577) (leaf 123708011454623))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 105015642808487))) (.fork (leaf 102816082665643) (.fork (leaf 97318390292525) (leaf 103915460059181))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232573485) (leaf 97318390243373)) (.fork (leaf 130304007577645) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 106114751783085))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 136905775063223))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719541))) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136902151184565)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115691372719) (leaf 140200686117047))) (.fork (leaf 140200686117039) (.fork (leaf 105015911309487) (leaf 140200551866543))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4596271))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 125908377215173))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111478853765) (leaf 1119166711812874212685653246020)) (.fork (leaf 4506053) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247))) (.fork (leaf 4587975) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)) (.fork (leaf 136904835801289) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 129207314800843))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4506063) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085524113)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 134704470204501) (leaf 1158785629363652716748094996564))) (.fork (leaf 4440533) (.fork (leaf 123709622509781) (leaf 119311441764553))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136904298930377))) (.fork (leaf 138003542139035) (.fork (leaf 123709890978005) (leaf 1178595087880760525202285363292))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440541) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 141302345490593)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (leaf 4489697) (.fork (leaf 4538849) (leaf 4563499))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 138004750229731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4530727) (leaf 138005152948451))) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 136905641205973))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775308983))) (.fork (leaf 141304358969591) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495))) (.fork (leaf 4555263) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 1089541) (leaf 1105927))) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1368103)))) (.fork (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))) (.fork (leaf 1712209) (.fork (leaf 1810525) (leaf 1826911))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617058443311) (.fork (leaf 138000991215671) (leaf 9664815120))) (.fork (leaf 10200743947) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 10939924496))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 22 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 10201751576))) (.fork (leaf 12886106176) (.fork (leaf 10200834072) (leaf 95667712540696))))) :=
  ⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (leaf 548899) (.fork (leaf 1335363) (leaf 13422362659))))) :=
  ⟨⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨(jointC h 16 0 32 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 105565196386356)))) (.fork (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) :=
  ⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035)))) (.fork (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 3022859))) (.fork (leaf 3285131) (.fork (leaf 3678219) (leaf 3678347))))) :=
  ⟨⟨⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940491) (leaf 4137099)) (.fork (leaf 19932512272) (.fork (leaf 20737818640) (leaf 21543125008)))) (.fork (.fork (leaf 22079995920) (.fork (leaf 24764350480) (leaf 28925100048))) (.fork (leaf 30133059600) (.fork (leaf 32280543248) (leaf 33891155984))))) :=
  ⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 35 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34293809168) (leaf 2236563)) (.fork (leaf 2629779) (.fork (leaf 18321965080) (leaf 20201013272)))) (.fork (.fork (leaf 21543190552) (.fork (leaf 22348496920) (leaf 24764416024))) (.fork (leaf 25569722392) (.fork (leaf 28925165592) (leaf 30133125144))))) :=
  ⟨⟨⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩⟩,⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30669996056) (leaf 31072649240)) (.fork (leaf 32280608792) (.fork (leaf 33891221528) (leaf 34293874712)))) (.fork (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059))) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883))))) :=
  ⟨⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3940515))) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 30133305390)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 21543419956) (leaf 24764645428))) (.fork (leaf 25569951796) (.fork (leaf 28925394996) (leaf 30133354548))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨(endpointC h 25 0 61 0 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891450932) (leaf 34294104116)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20738211904)))) (.fork (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 23019913280))) (.fork (leaf 24764743744) (.fork (leaf 26912227392) (leaf 28925493312))))) :=
  ⟨⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 62 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 32280936512))) (.fork (leaf 33891549248) (.fork (leaf 34294202432) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2629699))) (.fork (leaf 2629827) (.fork (leaf 2728003) (leaf 2744387))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 31 0 62 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3530819) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 18322358344))) (.fork (leaf 21543583816) (.fork (leaf 24764809288) (leaf 30133518408))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34294267976) (.fork (leaf 18322407502) (leaf 21543632974))) (.fork (leaf 25570164814) (.fork (leaf 30133567566) (leaf 18322456660)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 25570213972) (leaf 30133616724))) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 30133633110))))) :=
  ⟨⟨⟨(endpointC h 35 0 62 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4342021) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (leaf 39035280089091) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 31338833059849) (leaf 48933166587913))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 43431850270727))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4292879) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128))) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 683387635040034771392100712452) (leaf 48933971894293)))))) (.fork (.fork (.fork (.fork (leaf 64327134912533) (leaf 4342037)) (.fork (leaf 17044108140551) (.fork (leaf 47830433718279) (leaf 48934106112023)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 35737953378329) (.fork (leaf 4276505) (leaf 4342041))) (.fork (leaf 85216110813211) (.fork (leaf 698225385127853240133640929290) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 34636831121435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 29140078338053) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 727958917284696619459446849542) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 57728185999397))) (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441))) (.fork (leaf 4374825) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 95111044505643))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 34637770743847) (leaf 96214717030447)))) (.fork (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 4210991) (.fork (leaf 26941189365801) (leaf 26941189365777))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 98414008639539))) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 31339772715033)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (leaf 35737953443865) (.fork (leaf 34638576115739) (leaf 34638576050203))))) (.fork (.fork (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356211759))) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 4211007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)))))) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 48934106505287) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 827006209980988204657079271438))) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))))) (.fork (.fork (.fork (leaf 4211023) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 51133398212635) (leaf 67626072629275)))) (.fork (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718491165))) (.fork (leaf 4366867) (.fork (leaf 124801348558915) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4243813) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 62129453998121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (leaf 62129856929871) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 65428660183123) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 926053502972490749277473914934) (.fork (leaf 4358519) (leaf 4301323))) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4325757) (leaf 4391293))) (.fork (leaf 4235779) (.fork (leaf 70926889525313) (leaf 955748349207967563039883952259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 108311895646339))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4571525) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 110510650499207))) (.fork (leaf 110510650499205) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113811198713999) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)))))) (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4505999) (.fork (leaf 88520417992841) (leaf 114909770817679)))) (.fork (.fork (leaf 97317584773137) (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433))) (.fork (leaf 4424081) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 1005271995260933923337441165334) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (leaf 88521357615255) (.fork (leaf 123705863954577) (leaf 123708011454623)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 105015642808487))) (.fork (leaf 102816082665643) (.fork (leaf 97318390292525) (leaf 103915460059181))))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 97318390243373)) (.fork (leaf 130304007577645) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 136905775063223))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 106115288719541))) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136902151184565)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115691372719) (leaf 140200686117047))) (.fork (leaf 140200686117039) (.fork (leaf 105015911309487) (leaf 140200551866543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4596271))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 1119166711812874212685653246020)) (.fork (leaf 4506053) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247))) (.fork (leaf 4587975) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))))) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)) (.fork (leaf 136904835801289) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 129207314800843))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4506063) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085524113)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 134704470204501) (leaf 1158785629363652716748094996564))) (.fork (leaf 4440533) (.fork (leaf 123709622509781) (leaf 119311441764553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136904298930377))) (.fork (leaf 138003542139035) (.fork (leaf 123709890978005) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (leaf 4440541) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 141302345490593)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (leaf 4489697) (.fork (leaf 4538849) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4530727) (leaf 138005152948451))) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 136905641205973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775308983))) (.fork (leaf 141304358969591) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179)))))) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495))) (.fork (leaf 4555263) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 1089541) (leaf 1105927))) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1368103)))) (.fork (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))) (.fork (leaf 1712209) (.fork (leaf 1810525) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))) (.fork (.fork (.fork (leaf 100617058443311) (.fork (leaf 138000991215671) (leaf 9664815120))) (.fork (leaf 10200743947) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 10939924496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 10201751576))) (.fork (leaf 12886106176) (.fork (leaf 10200834072) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (leaf 548899) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 105565196386356)))) (.fork (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035)))) (.fork (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 3022859))) (.fork (leaf 3285131) (.fork (leaf 3678219) (leaf 3678347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4137099)) (.fork (leaf 19932512272) (.fork (leaf 20737818640) (leaf 21543125008)))) (.fork (.fork (leaf 22079995920) (.fork (leaf 24764350480) (leaf 28925100048))) (.fork (leaf 30133059600) (.fork (leaf 32280543248) (leaf 33891155984))))) (.fork (.fork (.fork (leaf 34293809168) (leaf 2236563)) (.fork (leaf 2629779) (.fork (leaf 18321965080) (leaf 20201013272)))) (.fork (.fork (leaf 21543190552) (.fork (leaf 22348496920) (leaf 24764416024))) (.fork (leaf 25569722392) (.fork (leaf 28925165592) (leaf 30133125144)))))) (.fork (.fork (.fork (.fork (leaf 30669996056) (leaf 31072649240)) (.fork (leaf 32280608792) (.fork (leaf 33891221528) (leaf 34293874712)))) (.fork (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059))) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3940515))) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 30133305390)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 21543419956) (leaf 24764645428))) (.fork (leaf 25569951796) (.fork (leaf 28925394996) (leaf 30133354548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 34294104116)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20738211904)))) (.fork (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 23019913280))) (.fork (leaf 24764743744) (.fork (leaf 26912227392) (leaf 28925493312))))) (.fork (.fork (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 32280936512))) (.fork (leaf 33891549248) (.fork (leaf 34294202432) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2629699))) (.fork (leaf 2629827) (.fork (leaf 2728003) (leaf 2744387)))))) (.fork (.fork (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3530819) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 18322358344))) (.fork (leaf 21543583816) (.fork (leaf 24764809288) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 34294267976) (.fork (leaf 18322407502) (leaf 21543632974))) (.fork (leaf 25570164814) (.fork (leaf 30133567566) (leaf 18322456660)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 25570213972) (leaf 30133616724))) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 30133633110)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,204715715923834479875035254791665913868,2795589178279578608743152335584827031729545696354209435670,42512821916204311943080085215842328,29856974738307891843248747082846236,43567269502090665129625028923592734,3169205089899514502266808700961,145237708835,3644650234838908665822849798183,147387617321,42269670743487100654289191162679339,29856974738307892383682901658996780,139865002032,146311647283,146312695860,3644632100508856551023087980598,15578396065443909484708332898619448,42918648374063510722972253082226746,101030090274871637800221066389944143931,3288099320137791868688260272188,3288099321908733349556975439933,3268289863133344097525284802622,28337441763843861024834,26611640623527778859129845882032197,26936109646286007343011323707789397,43162096766047774152942870219264089,24989711368122979023220606944546907,34887626399937359663897861271523421,43242750948432238402841872903016553,180786690857339584946068513693184036970,285803329829594543882776625237187825776,2911758290802637286683556647031,218945261953392403207286431149619806537741740918545668675231350978101384614011,203564857769148403360203826653948024418292695055758896851962771132999208833149,180786691213871151963536491380830638206,40891863459700451058728490971697281,34887794776707811614253449079099524,22068687848796335998934887491473544,42594189297145527381072347183255692,1209316981637982925833821559922239118967665937712713872,1306785320689796263687372213384875025666195,29856974723800339286011030179057812,111888578896210651663694414904897626853032212529726892513988760,44542568424457712653901311507501210,41945152189828673927506035142103195,334986226591504507170974256626002563230,2733473160643470340087429075103,110281640851951661388152452812556464250510009535944099678687393,26936099741556029352577140663914663,5189572799381311270169442848942,43486615319706200879726026239840433,110080773668263785091654912276050850574172621652302531984134325,45434994447018386152554990564085943,138791063736,138790801593,138791588026,138791981243,138792112316,41944676733798531495709248820711613,5120248157181329974775091892414,139867361471,139865788609,42269433000960491897992718200410308,5159862238438462143571863867589,145240330438,145236660424,145236922569,145237971146,145238757579,108674702807692671112610490720215301647987806542161306843386060,108674702879537168600555695445252333296965694032742588253245645,146310598862,146312958159,109478171829822166250381471766385882949248908039052703261036753,44218049870799285927118155486925010,140937826515,140938350804,140939399381,42593713841115384949275560861864150,142011306199,142014451928,143085310169,143086883034,143085048027,143085179101,143087014110,43242988661935772078342186262139103,144159969504,144158789857,144159576290,147385389283,147386044644,148459786469,148459655398,148459983079,148457885928,149534314729,112692047918340146801465395951068208154293314026618288931639531,112692047990184644289410600676105239803271201517199570341499116,42269848960903835281478738002481389,43243404621879115461828206064210158,42270086674409139736314939791773935,42269611266746657269405941041074416,42270799756893072633023721590886641,45515668438861625791706024665813234,43893095480028267547037878207058163,44218069680258061298283212308615412,25963197756440607443559670334099701,1215303292433693286310134361157562240415890800448409846,26936753373896771997326899487871223,36672854840490146402280107889758456,2931578632419250345192301826297,26936753365434291260024493385879802,2931520601028285667213412929787,3169281252668908119266956415228,3169281252668872081673844429053,3763492480381300689683561189630,3644650234838872628229737812223,2674044787859293618926168248576,4516285764802221305012859179265,4516285765982939033117443494146,4516285765982939033116906623235,3941811461496542637806823084292,3941850147122770305940413681925,3307889435804919377075756273926,3307908778618033211142551572743,2931567749578026538715247284488,2931509719957967308410813944073,3248480404358026903089242706186,3248480404358026903088705835275,5051104882929962842485103202572,4575694797429831507103957061902,4575714142308998702820923478287,215350837716757361801984392577199214864,3704068939906147500674023887121,3288099321908733349558586052882,3288099321908679299764377227539,4753999269073820613670764810516,4575714142308998702820921643285,4892629212726920901417802076438,4714380351523042100809141457175,4437086614293820249297305211160,3644650234838908665829292249370,3307908780684086572792722690331,3149471793893482829642153791772,2931567749577900431328611143965,2931567749578026538715785072926,2931567749578026538715784155423,2931567748397308810611199840544,3248480404358026903089244672289,3248461060364195340917863092514,3248480403177309174984658391331,3248480404357900795702069694756,4496476307207549781085215985957,24015492156778941549673108507726118,26936159182022499016046890506031399,36348613544294680262278551577202984,25962722369331634563314672255537449,38944762048520955777487549300511019,40891863459700451058748290502496556,40891863459698679883016460899717422,4549711394572603867728902718383357571207631152,354244615838900883189965544579389296946,4516285765982939033100798300467,265862476172014914599450145013847560500,1889953982804489472723706196526360261121569688928934798266193974219586925185241400,1481023850745019859579198114395175669469498,26936753373896771997313699174060348,36997412993724048735567014506139966,901787724717357277320336534814344842313703540221317357257065009472,163707363415856724000925370810305104239307542401347,212690516020761455292052988652118085956,2874788520043643710325391624171279861748037,25962752094399687247816819930992966,903427202030923292005805462607105530741970090064832581912698851655,36348613619248818930129712503492938,923173256718777764511665092797793736801762920452435540272882159948,101033011130056508903720690379796517198,25962752094399687139712835882324304,41378641290187205579067107781087575,168818248102473926860467644548136189739921695969625,1355834505569181663658741819946406215291227,3644650234838800511252675727710,101033011466776199589308067765889012064,41378651200962255605644567039119713,41378641290188386404914592797888866,763345604529806369196325082930390545991394698870919529,30830530399283615249887734573470058,30831689227219036242540476075774316,3451282951841979339230448156524810556097420571786270271199993075077507,763345604172994457320788333316564016785796975349731720,36348613619248819020208302120735113,8141604095638547892120304075643675190909192072249525735823,421300393341951195444008995314520943212037446997692722578843242896,3644650234838314113696827478418,4068883382382565570106183526457693197603284310830278184827375978220849249287180691,119642852593410636267825210153010729388,51227256296516950097767300588643011797086350369368728922493379,26286993318060046824709804441833924,3437802978910138413653109376205697259094371794354122559217437311242727,2040857530385278419919432908265722283661843902977603202465524999219598957486168810494625672787896313753687888130746925383648358273535]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 43346469706245725120829581876732579681470613741412083805603085996091518181827431673149590387460743639190657668518899089950822148514875842290792469003133260728351803275197342832020737632150205679228149865779433495257068156493073238191607678790619726325609923967648286517906409432653194612911329746397569468176141050628064361497165156434002647541873996042901313010246604059205501851281880592541875800581820612554358622854420148589095833347448168999999392281379627308990513244756958194340204021892906928715161055674821586630739527822516041355213937036502552389992841812636104559650682862897501788690755395782252561285183562910567054176185119517038638005288927370790439758772279039150779649652861346151573625836240439480938899030692857897132573495231318681096225531211239775673468671664258547184319563342243895093097436036864455715168857772308572782591205240844046917151792334966812597279236712918619236201708564796627453355148048275444297540498398811593007369860897749830460011105850511355717236564804607711512078446582009566821869023804649668629922040765892707420568936730596837707565606734025392102226980022404748190011921552924095049775221452594202128260998085162791933395110591388041189905428764911452538261158505556510633042306769385846072673303570481268769895984964070458900735671925910191085687279667236786815421017118415719859663019735383421573780324971763461262120806061647850529736417278571322582247642230246601815697600444648932812522738471027467228862688131833066589234523218131046439193742542074927834005226133001286944940676061864966989220491395155515439585194049195249928440534362838440207675215974257112767693240204887613608641481739135455774806895637022250912770315823546225929092895207295126985375548318692211911331972325979087218926082364001548118417930950303945694185688653915016704549826662975251328723584864689225687915901912019472989635501220682333420575187063752176569240423494297560400946339335561189102996024512464379661269835622158035347835146872363091540512003843592882068857226037532609288591979434121641059800371337778565494929745246213069135516248491044654574503616373396597501449097949397165985782188821311067988239638994307273378412015078078503263684259972036960338849818647502311188413168910421653654270942093033952610139719042185714127106257899448416502203503856197679154116606552830160306160199763058265491313222133428564996605597935649534656864158247412393269278377061269052782990080688516447765565796095576758497748811662078875220633935370494789277444686614757332737683665439104358275939235892087890651643448170019259246148258977937225107186173844332242809368521864372050293885587074635555755012374003397766288072138651176585204646559053379497066113046346577680319423129435764830041303769784874232170482756715876369918550902945997379468053142997983656100010975146245604166102514776586406633832039507423397437631434078171226263073364423714195488666117096233867551596587248161808584877478738174362963264426483502556946707459301103939055781585006291613405384335711092338244181302894222646127535085522229177139721293921694531054232444482960938337217842621076284726618093686675313468232380832489460963337317868493347231523219279098579791437481107001264300393767257130542727816729557265062997959190782550726932279614354996553371471241871466569466160241107404573893164118359616681827928756880080370276218870152130108226252901995064831054606219721677946307268641458858924677464257185538293799136919401726102470952388285665104019605221094927110932444869612376558830631998489680734072327613762402822096803954068557820079923546685629687982397204936844504543814374206274811792182685328101209457221777755247968409983258608732824512342663993133127030014180543463466439776006467718418670688883611833603809596056290121162111028088387959412499703691734824234122012433930982563178571628852324253499271805560455137950732913371926225348738298495176179330991740737421398)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43486476661956663344217073532375771,334986145461851586930250754379193520892,265862476172013705378482625205320028929,2384862337841862140300303956764093941650178,751327671079381300143742187551609514912241527158018819,40891873363221060705815666282468104,168821191800840131848027118312841203506587338117899,334986226650931676047007904981048890125,1209316981637982925169207562029781182515762407572542223,29856826164950110498593756398719762,41378641290187205579067108586394388,2931567750906282192812317610783,334986226591506926498353009581555979040,334986226650931673833344533357150343969,334986226591469448026535107444248154914,28162481978540848854851634520181948432801045977095430690961742084710699811,25800472935574820990574969593107236,334986226591503298392206174830169166631,204715715527663444600999124053932512040,13661006355209123772158361058837619502255302207173765775495531809403073390075345933100,41378651200962698327495732555649838,137187070767,354245183993966258135752028319805182769,2814898825899734948486219871193763530478386,289791500574969112473386972039515607859,901781697890431901286620567691261276143937706708229457360928936757,3307889435804919377075757355831,285803329829580036330057194135986017081,24015403000916416018380015402783547,4437085413632196007489959269182,200727545634048443732645679314963469121,993845963730354090201080174089524756296421469681980226,1140866979290656593186159680177954529046939585809764705383285347694645893143795127785504215879,24015403000916416018380011912565576,180786690857339584946068513695331816265,230707052368206633818944589989330521561506168644365768220358483069361543287627,2901971893925831704530549098773975979365196,1140866979290656593186159680177954529046939585809809306873682408940928964580376453305535140685,24016086405474498940258565040116559,30830530399283615249872344632398674,3644650234838872628229469377366,24014927625896258540359344638301018,3288119872614595078127415235425,24989711416483701102559725712348003,36348613611995264102518327780741988,354245183993957794326849152608494523240,180789044280397931634582743388680098666,24014897915335315691232747059417966,4437085413632196022885269640047,29856826167367962137818616701555568,1889953982804489472723706196526360261121569688928934798266193974219586925185241970,34887626399937359663776897543934841,204715715834672573900997489475398570874,311059554472671179879322269063951553406,24015403025095670316473141196264321,24014927624687332720740317417149315,5051103673118321141768980501381,269067353400732563513057713609781967513955846918139808551002398088849840658042950497112967,2896650335486922270927977336381814061732744,3644646608061341673967591003017,30830500677841897302371705392894859,34888101777375073651259213396513676,354244615838900884223001227105633670031,334986226650931677965631449019753173905,41378651200962255371417799433360274,334986145461851586929980538401551291283,334986145461851586929980536201991164820,334986226591506929155026502343768937365,3248491284690277327364642050969,42269383506330724808859309045879706,42269383506330724898931301593289627,3049095516132774056459739129932759820211100,36997581370494795833821169830859678,22068687892318255800852101250421665,54455112777958980424614,32291636405231357677767748917236647,23853123972658047252902510973785000,3169277632975053047279622984618,4437086614293694133112160031661,3644646608061449760358647894958,24016086405474351366305971874010031,3644646608061449813135206028208,3644632100508784434046025896881,1140866979290656593186159680177954529046939585809318576137128371211983031161261125606710547379,5159845313771883211573554451380,5556111869978225804651614344117,5159874335076400882013458011062,5358043881839388128300522247095,5397713584015876623325587444664,5159816296010221388152397009849,22068687852418981315028874801877947,2931508511032147689380639904700,25401486880417512377032883561395784763646082213857466322726036911907181501,35374988619123491063346348387079102,38944752137747086576750978258146239,993848156205877428237179536917616913653569662451258304,330041766593454182076879809,26773830569670458164952863059579842,41945072953197184699051416328704963,42269591506855611425834572349281220,38944762012252738467190892680221637,9345982294349058811381020100017803501952529086953592823426138931817605985631817240399535077954506,26611640600556564756721445286187980,197402041161182599931878019291787924432,180784175838518508550489500568850273234,2373971973440353332822661843203198518170580,388070205934956382462776282,25962128096456084878763556424651739,26611551472500956498200064340235228,43242770778445114142980012639425501,24990355211792098100055484337361886,4714380351523042100796253967327,36672854840489556052283616873845728,36997413005813306931700094663300065,12176773166748799625150492976980727700895405028,13202983128245516506623520665225158532456879078,1595471651057511637145781069908116348316134054427726823,24015403004543193477223899436585961,116933333969616434252208668891460359412122296521706,886073739766463936135585282934099888884527057478980588,4516285765835365080527230211054,29856974723799896546138862640337903,29856974723800044570458016686969840,180786690877116401986188154424785015793,334986226650931673685770582966497186802,334986226650931677965757549813882950643,26611551472501989533882590584607732,25962722369331634455210688206869493,38944762048520955777487551448224759,117293535295683707425618002597225946623524535899131,960866084763298995719095220484887620528316991672521727]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16123976599498110590031084360414020295047579119318044315882888870771320953177179656439084453242240706898267135555021026096227974383318786821270563522092263105244721118605732427807196878765724618055060805717004611280027257149362353839583139717497560059327267874509570717643147977965762040935670072557965698125543918471984537563256828864573958020689183894490629503952660228453887566351550111071062374482945398056983949115700525835611646190065576294390169016180391531490873368663077304934340343665354736857063829287572713298679240326821458155678497862255076972003605313115913001229482020232922486096700037353120011449526020342757254351775702694413355637590599579993362837542196649131959581820529969229249628504564389372901820465376022872602830767707818927102744457433090564466188833886601243399133261197935710908349516073319063479424021470456777069842103132390702968427895448656920185144823285362189796217787427474739482253717988835452311150270874381656872593532472906972034046979551262808227388176486277174262295967671334504727284701156048812850253903012517737274498270244019948484191116244636196728100665534072201299883670001277563350376792109178393178813185608581719331484587478904578057759978311888301806562965324140561620526790018516427454730173136281273561765232502455890657271940970724882531546897541290504829767193012721377396470234749585066348291784431871098666643153850971878793134905035135702140101336585988406924038987601334883311097551721907053326616019424174400823724681161491966534490949121852473571477077317466981154252074835062561301589287680483712733855215761189757979114361259099992041216743986126439084117870776422340809278799299471924608709857725710358808017000127500607853303024011418987029250534591761083393171476685045194068989803900695119195068118454597445550512963930081675368147756028416993518279079775974392563903189304446501417620586401009036364263341618452584733364644248539244028141921599436088777376770674319358571946261819940197707886451054522382577123328234956464284026317484733254097914282187935215562771308211051428540985207367230596843944490347157527473799698044454104278130394542082221497701513667146527459166194308328302100326174911376558943477435982661847037598608087610386022626811649148993808977364081819589560733343030596019028022920480295964482561415796992182536954064229977309179363209956301985451014888905880623926675940285878132630732560639416896222129021290351985795885337525479681592724439202973232366475170539269368433300500184496762042258242446047210431642729270518909613683777795188787988614187776003015532260449949735261651757658577424717380033206440558952093436528980366272612383545481479456629711335415150222074372672089469587796889246307854610264121334585571975657370322441664989700792113906073855230947442678468600338444144789048138633581936590259946975959029145375973408406552514524242001349150792309961938048203218218193721959460470330766136700588299923681322456593248901851382000389009478692071380740175340378957072234707293667218006624684232779792984711850843597327936881631216253071579838193015138955173275502294919501279803266324033060018831974666145792174274897938682820721697794498925124759727633440005222660034404462043322453556293523279413081826333526343217271966646028904415412729807444080701254325094082450739755661104656972070279965768851847528205573244517966417532400829719516989675366467960110863905609902891874644537712240147388652525363445085141585412266312816231563432215095354097666576843156970788895312000966405247620406119782214654183840679085)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [40891873363220765341770689896256513,890269192816108835025251750536443388778824389161882298213624747022,1643333277851200350167818181110087466559919368892453908,168821191800840131848027118312841203530778204541974,40288013329350044783639,2989205819798157031505740475954141049459736,12383237509811000044020613529018200875231686202357183714330,163707363415893943764100342857590378020980091425823,1140866979290656593186159680177954529046939585809675502402491225202079750270740563136499258402,338973910638286424698899163458362119203,289791500822561956476607513468725761063,15578673360389326224006584719938601,334986145461851586930250752179633394730,47371563053654512604210,41378651200962698039232371055105075,41378651200962255371417797554312244,3773490297352181487535102891072,388068877769407265973048386,388071239078751689385284676,319035490701483669729178021451203646533,38944762048520955777485350545691718,2009110840776696811857920514226550019822669,42269452840646544884311788559406160,3169277632975053034082530235480,4516306319640423952865722373210,3248491284247627533779473306715,4549891071638355204385110300131858758770988127,175755608101048824083102898321861261149639844074592,14318200083846341834907335207573727594965734499,2874788522477691342063081152862347763979365,388070943804739122054141030,496665130060215251830835486230242078839771091564956209304224919694275641644137,1069699889406013868998261838958,1486409877147907927196495103754901710279792,22392612131991309025996220290667633,1508725698576007191921357810928753318219063019377005689,3288099321908715335158465959040,204715715527662235232439632857025090690,40891863459697646811283146866955396,36348306535164199564146639960577159,40891873363221060489675868712211598,334986226650931677818183599426451018895,2461072961177627450983056458230886516036763,29856826167367962137818615896118428,285804709508816567281951479211538977951,3307912409379988781548408607904,343615579333458902830439810956124034209,252563705030939839641123597313348867249,2901985852442746694258853760808720586085565,3268310416200443119517873312963,43242859928264339102089824987944132,204715715834672573900997509266607871173,353595011656118440685056017081438377164,8511596062154642634556774598479814932763332669168961292487113000723650335881465336111894823539917,8511596062154642634556774598479814932763332669167133434093320444287630505929925866384052092769486,1039013191180986649726168774228493033784586507466914220274305786191433325552768844273310340304,126832664939085284390401461697814091038157532649742565068392166065575409188595988269470930,1039013191180986649726168774228493033784586507466691093034951712426054090204712614947142603987,1039013191180986649726168774228493033784586507466914220274306516437412055673168760253628650708,8511596062154642634556774598479814932763332669168961292487111006881656658507951128321879602992341,8511596062154642634556774598479814932763332669167133434076986890675425459682355683625223111939287,8511596062154642634556774598479814932763332669167133434093320444287630505928597664781947180782808,8511596062154642634556774598479814932763332669167133434087875926416895488095332031833781076858073,8511596062154642634556774598479814932763332669167133434093319779673632611052809573649159228069082,8511596062154642634556774598479814932763332669168961292487113000723650335880137134509789911553243,8511596062154642634556774598479814932763332669168595917077780274994099414673286265356980840404190,8511596062154642634556774598479814932763332669168961292487111006881656658506327778799200296342751,311059554472669970953502654434776847584,3644632099622890358545768158468,29856974723795764439373782738965816,1039013191181001509108974872885865935084432001103425027865161724415853840796525392034145604927,3644646608061449744965485106497,29856945013238510939116907483534658,40891863459700450932625502382069059,314022468434721420738168699859513475562376008511285926138348268631924739195626049365819711759494690415788595974608197,12358966026938541713632423240168055296501873005062968186185,21696115886713367581569410883856090192613504910596813965333838,8511596062154764362620722158681013740211666953039257828271404846414773703846048317909866670822756,126832664939085284390401461697814091038157532649742565068392195776136352037707189196002662,1193906715539294152926500755268492259619773694041970650020560826035532108701347887922430620560280799778160,40891873363220617479515155763828081,1039013191181001509108974872885865935084432001103425027865161724455506608270433260694092748155,74375036238684560193027696444157807435747972317322262096304472022784816647442587263642888673891030396,1747805223165612392653747998189517231199614,5159836853800137316764074808703,60127369418430766422287905125627186893823166550935533112343626060520892320869953462842180524670836722969102882176,4991224191936953688893709428904269893743799412518944531193251715568871180267920513704358341540274115975419265,60127369418430766422287904627939700066744200194755885857993376165069290241199959862143488804685295156959750755714,74375036238684560193027696444157807435747972317322262096304472022784816845517830580747779877384590723,69726994941171829658588955923914864559813975679297600129199348503825453225704567031681328666105714053,716788044491838518210843818879412915683298967948927718440913769864382934069002344600787053688782218958214,4460688102808745235149596245723932246663075207,203564857769148405971502677482927136156787011134174136043338707208854075381128,18172382338862000858691394784592354689601066294790666296618488929260558193226871195513582191751291894783747992275343204218972089878680970,8511596062154764362644245519086295988808420499412351693998648741936468862294585959489722088789387,1108274403790899518028314493470180336924133644036755821782634205381210719796082164699112773004,74375036238684560193027696444157807435747972317322262096304472022784816924749620463018977694337570189,154207973622649109478481197839203603854,9780049302124222996968071369854906752063621097449832605767980886727954932750846495535362131945214109921940879,33090088986724474366611087660716038757034214660247426778292093399232979987045257876885,23775039039284600321690659780095257676659922327,42269779679792558284298376375834008,1486422505625510940827396693403717146351051,1829385139413307592567344267167100205936353455394497254507827924452661699912303358688035444182,14986323062073815798311683132218649919944683346659495514187578941602205866767762508973338290918873,139265988682941478660419882834222964971550242408407654101866604638925012805627520441488858,8238820473017329328758287757648006902129252950479178567311534979362177195675238884651317471022084809612695034,102234189620388279529457337087988107152289099087045356379271148357305971611135]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1793911511641446960992746815567958344398556550096093011910832487909003541617523127227575954555377138804468803117722203398973282136107229437646274576714464515096257568586506929367418155140082773424177531237420172571499258455510135919729076059521227201977176494416608927422884758387831977275680285008174317696893089409289236819666059133583544747803476135011407330116368685678842111714262093728429441553228593288158216931895753471256879581629238257864297931821098721973883692777520524055028345912182360676940598443262097622432421269421811945770518741329128157483871571784607363744085499022444108913547853152757335233230598582676069939212739797439620611978186465070436358991766739917677452832232694837068149695075722626092023402304493163456780772246030634613731607025849182589751457961071014972014235234152698505246315486627566238320531679167742350717074520604141879630499062592692813458452707948458685860611643213803273999582566664828204032848474556730001376255376250567288660764745594111890236614484418221898827353116206097189804757744418280352633128160862043100586423773694453304925875619214761790755459274148857317634017233370908499851751513422414180314163284516623204672440319438500195440893271014342999114810549587917132408626632615790721380621649214536115628312833085971375122908690615069145303364540445747036993315075781634193402315166752556800843868851879718459907210616143939949441549724293057333663797514948692921032030039400007611237642892543133983442064483853281938908232951772159211716055366357329293138999368121793674491091399598237250173608650356487901654758797359952728836982665734297973772204338670747459381835814000402248412957747612669788121051664596383782036139458887479061409299999316327896605014551694230500949652234847501447529185898665356528281475981239110462345279702684089440134807141892873889707023530913735457111209718812484134848310406706753531909436426289061019923335935231032426761096469294512229572718475975579615325670462763641319149376247133552594942007893638973330238714273454746384396137712089068312242188844281979739457811260252401102289498951578120210260935849439435895509356701902522756374514726253977069526598263859541733306319963654351153219945740632884510704596488412912277224923304484415870790793443155534389954548320848844732607122336392752381205832510592517666103616075437917844900085672984212834824953135734671462360243423890255124436094628630535709033907230926300046704123044624703376799014435220333853305464974849013179233033580609918966495096288451333999057983563069213614398858185730085687921179536637424465753948096238854667056331727113959355158219491919303272425719033352973804772908306707986886209769926013079865073342613208390408011450638582535702791328308623191227239192254031808453582819217392499936644210299126175993161343895769239278043250440774523197166067398516061718099976703206062524573688391950871537944528539846331832074137660226504524606667421512158332253951891291498844822785614350754153712985370913310854458675987275565249659187832773005017151616208854397718416508310712920599279607215715401940656287622397178367838953041591581355249246940259626604597960570650081228110246724671453345959677453440929608519620592667128390637548536038571256329774801564245789514175821589061221079408694592529174104648727163910240730341738775811617195236459037215638388664725669353067106670318725279357996126207986621806813333496350237094112501892951384913014003077691386087485892276017925109291828754639600834776177416733366)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962752094399687247799226938988318,1829385139413307592567344132350909414055747474090390127183791460857821183017856905374429452122,69726994941170832462289097510746643929197221225817157092493894493177820321125595626451948032172857179,26938219232724961664535191617935196,87771946927980508108081208637693037099728686747259317972876532695200087743210839056351868632130754399,290413011272435562184528962476620325861711434465278822435893184123732800673640,2902011111831505045450090534905467262801769,1039013191180986649726168774228493033784586507466914220274305542802518080109374249622835402602,6794696466794142298129297579407159459404570601820458263311352610592628,592309658777674441925358274187671923139756252693804005225004108493999000127305597329114292568182834573492471120107397,180784175838539060289296848475253905399,395289707478435969343167160382402605565033480119004007935342100173104975246778720689967442550424496603287469672208383]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 50793587568336059818540163602897830611037760054802427374797167599997043044723897192939823457315103273435522419167859054794362198526271332056668888266705547552372297749895326628767955525165312116777492175737991630108355303781851669869547037360760692455039356891921500232866435241721954254821267211234513868957012242113222024621100373705658209981347223340918634357918899014171829737476840423587992055524450368463043457405972613880687377002293160492539562465142794273401152306951539043547128731081151209689261588477575969149659055155675180613207620332948085561313754691548531910972578203723366904651519802553048615964754057770400814268874402997411621472140345945473025395823814581850635393566878743037233433542056582425620311816177635669823475197721031968481163389611344625936061741690815966512373890628570636317432483247481213538835355366463169209814016821963779851696445826812949211127461912847898971776598951456148950892672514680325150220191153172754861780447827498725223622782558704159610895337461954812214363535339402770429836475954717439616563022268111750378751999082731215996741470596508787791983929282896957161300765803578874458949879293584496582914765605812718404127570255235787379424401926288968142318335955230158907448118928055098266755668704224997760630007012344074116361502142458977106227338631180683553460573489605896504572225197774714253761332610608281829905096715824178557354654273663424167860649344053040786345867824158715204602001785031704089757540094562010970208932830811798862576366545069324662500700805389301700838881032244615035100915991758327280662711806086057306320770017907933508825980749661475839209468264117390694018030824026845454311024113380422956236398481401980093096140097025203183554417180615501261233506233964547704628856169493589139651187324617501678074726541299891639320967849772739554062382915664460685088162944927460723458001647963466132712263841198407674677404677987001898484551314117121372119801664882835666303859638274369698147588661342961326337219623844647745019923136574859646059998906513294423507795689764832646794871531545762695135543906017979915500730430114657179429816469295203475514893980748968131440953639523686622530957442595568330509293283130071846404061592869026259499816750899877879378491475387091555940038282110191371532788886741376470694393614613101006623152629765025112447028876058280280452558587443921916485653195015397611258767469131794012542529816931757222747144986913358182616900020029787780973663580032605041027834005394516760804640840511146450152560433736291445800675558536310961751969727224399465355024551559255065149353206378068370623099984240454767997166757365121211525755927070844846372245329530480146681322067661625452006493282492714171335540593390196884620543928743369613264722765593551607569506354187233109877099423654503683107633622548544)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [35534340886376417536981015437320421094128051656522586060545699571601964712363110460543262237184269493936786963634892975479102,573444380992459049732363886897431227759676432117322938306850890890653393715804412507169324057297831434559,69726994941171829658663076432841902250946007027096886543145309255511905171904474825762855850677999936,573444380992459049732363886897431227746196458783747618409517383347143578378985840295899037816746026309953,69726994941171829658663071909492547055211491677337475120173500412859356864638278394399539214604671298,529502941465026401534393659797127254008558389924503136285306158239894765459902987410084610792724594863689134956976451,69726994941171829658663071909492547055211491677337475120173500412859356864638278394399539214604671300,303082807244572898360213390717087914309,319035490701483669729160002654647654737,4679299420635788317189412674999996993322800724444869263493582211206153231999709330947626913164539887303629216,4714342874379803979978128136609,69726994941171829658588955923914864559811364404975679270001592813430583257439857193995022228493801890,80569084058894210837837931804936417384088736958470512798526350641884700916958063761951838151085855265939181902243,38332820853848377894415668633599975369300383494209157393925384348075112744138573210840189298786155693732370946468,69726994941171829658588955923914864559811364404975679270001592818748468905165920648340286871993162149,69726994941171829658588955923914864559811364404975679270001592813430583198005436533823068167123081638,314022468434725911711053157446450998225308741584561417371036748576430128961895350645157622605652240711638920449857959,38332820853848377894415668633599975369300383534652369006539425476028665621330191125109655643920541396758715013544,9780049302124223005137103458295027426127027088510756272381658664194166753685360270765616908004609257354926505,1191613929833533011846217882218336270825275215893238528246064203321899548543815881181168181998386453518762,21073691127130314086293073639844467322566485697009476658000145990830099046292114005202646360255332482434118329839822999493035,656327998529549392757417177336650667416228707607184305220407687389828006623236938797417222209852979613745503776381356,4679299420635788317189412674999996993322800724444869263493582211206153231999709251719464398810125903165757869,100895451276678579776044285947958966490655151348143390387862058086969315392774115971399461932565109166,1633829685685196928285573346263609110594806508298460247122721977719800578240576581580823304631,611520041609481721311840405667093896861982795484091749685464606057349025624491087977306268354795354036718,74648442579282436683574268269908922956785009214366668662776441169109988479552134762854769084399196655,330042799737249488999389681,611520041609481721311840405667093896861982795483944624126134335704904759943756057731998691988441097411070,1140866979290656593186159680177954529046939585809675502402491225202088212751405785956183284223]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3500481966518528192525173051915771544877055051875288732826641933997263002359636281346792118534378643172139892029268034978356798961961313574367517334785928734367346944977111197818515931495043865730971934343813838355438674935465743869351359032322064918220237816968709600250522736481134199502821279734754930999067084419373751130021969520373190039531765624843211717833981904871512532737355891454042749089010475055308027473669627870426050233332031280090944599223822677143328815381153135430507915442238038390488927329054607501228590800531456914291157404937401215375255234593534756736680171750926326632006685859735589015290949228011931919224998265624244647912381477912258241476531457350600281432059261671481627804812426291443273024825934933432764728089556854915073797132461764005266400787902813582977652089195494449454522291712800877769593871806201887109095541153254047401984371106763511331026037890774395347848581891857297561330622017251318344059724842108494876845944331817705456103179937791834050873274262518056952368125518089291882766995085689406736616175986796482680114070858571175991619784853439803131316758441854617355211096198059614444929675437399945830977175291068865649892169658907153608994419836388567445953561669172729405259597568590309749301283279714312290881798160531485368244907223552628871446771137027184762755973112482098166173210285074384214811202196998681102703418491429048875696813426533684544232148008615350824649930958829387019327727671009660157410985897031322713605759616547985178344521613120082712671603158880523648736830958519358521283583224534881957397230316674524304211908360723299360504130123295253691275603662981813770425482960322580400614280658374560013010804762815008391606709428576934203351721247684663862376093801095951266433773933203271883855842535183260993901028760985866896283156724313256041595231922651781602178929120639244824404324080854884996517405818813251458006638226770779691935385224167762902404434183636828266279031832640407386516644113809320164780151539729752001736643443037374831377118194539539204809943177851321935822967877644016270900613085136576831876072365994486728812250143082272416302095532263950375410196883529589473969330635478679828413082977829518380892936556245580555225194558843862218614495485507736701100104776125419585304884874960201789853537700964622617389050786819427128711705414488482240325571104593377995267878604022618688658621119988534389356339526473061557156448840643575042367159942702676336853860456979015171491844184849570510188573596116132271269874433154716321100115815914253069009830165741261629178998285260533554928046114524010546743462363006176679525494596737330748881386928974133621720539779182326786627496369281676091387266147476222929728635908122038282894924295338295566395988513325740475445152934652667705536911959404018754780268616134303450235206973039015158947576890475260459130897745228283842331694699895485742939705567948983582)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69726994941171829658588955923914864559811364404975679270001592813430583089061876045175495761619688092,69726994941171829658588955923914864559813975826423159459469700951414203554051452418751477483709766505,4679299420635788317189412674999996993322975969034719414615865673269126412586915546592879533210321440362044266,1039013191181001509110079287120833021008591935521761443727932784465622783151961591203682687852,8511596062154764362641529654157029034200091563959214612660573103159995901572657824758438056532853,69726994941171829658588955923914864559811364404975679270001592813430583257426558419431244971687123831,30343732755711160325528212798643064,8511596062154764362636101899974029837539611674036932366979951072628784090568364869392722062056357,8511596062154764362620722158681013740211348193966757723388866310882381458150136797893099545271207,38332820853848377894415668633599975369300383534652369006539425476028665621330190232644008120919628250874913070001,8511596062154764362620722931838374134387856855722184614920966935137148014799803368922924863036403,571203542558079628564739286226728241082561249373478647268637244762988906039791553016864645306642333801460,379282642461150710796080176635997874049431760468501978165863324876684307099080186234785195975365445137706244689206261,379282642461150710796080176635997874049431760468501978165863324876684307099080186234785195975364116936099739046353910,4516285767311194678402851445751,5144855431942728227875282573777708321145030577765177517166875315829057468505811794525405552762915623108461837017956981756,184170616407601921839088980378490181359641741237247]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2572885059166687338046794644157471208230736735103776782447563867095537940546888978007746003000071993175711251402709112709783757239954239833289881980114523907743211766937476760199241235200062915933579033831996635520775767535275251059719315491136409884542525584262283050128864500281676594804113313990348311384013497853134538002269688968684949584495280594187057787622659191129985403983655573732228368397059227892418589589459720487714526538439724611695059296305098806081307748403505757351040221634210808683881517326469102023485820383189592493611718677926968100183653352960852766552328315301703327204663379388927843468763211196323407579915586028453011658941981855718083600691008747884459207952431684993945279680040912243655516585525394640465382023059262805706805526057800762722400728826923578476931132375855468201912615960249788875583916465721019758682350045916859903753700927154704967081649136764354590055817284165726281755426138226494249422590875076542872326362775812640689979782433851973239994012136438965235654018636589028363700733289729738139213039048739215855379781681679587067674674759307191891713408378637412871196063074250984064111387677094432636768579828392328433013771788067332524563463225729068499641788597835976437480314675259835805156277310067798591862839783733200635535849234399233623092106033678423950947337384990808511592789618664512994978318718188078951219859464295141173673621993590142421951666687773968211156261787201860745826909790046155436262724863772989905806069719399964429437531089729617960716461661480702896491384726696303465226710216428839019504424874221361669129179281326058149502616763278229078641198221603261699382167957038478795713330081920916312511802024316361885543715265311393238305162081990293658837406713336241179242129189685847921173118388035872134182486079918682963070025788929298685005874110406349086926223541283144047113851677086303691798795322567644073320403533072377525619264016228688578655513487690095978493723688851204106083923326380176078072575095788714000343324023288754772056522707467224736278293569647253150928550572304231226842644201334595012847588549488734654244843562984511693693120033274084398345023073150038593582981276878173621874162911602373846809014234550041338417017751047940228823074781950361022637055472076261107951703749654173560826351535671536399949418632806107699547383097617831758859402492663624519833524644293682670031960156053744217346504783854466668794882946230958421431449759911541902895609542137076112415362749296464600204434806311191047676199426476986169260989502102163423207404184236919294125910663121170369337978123218953152904999835441306427184489055336808135686311942784102877931888794472360677487354337008320484402285164454299657901293944605598526645378609947766714461559242479633692318462520492397132346343210760103908966287394303483323540794383642685159262106630349949710764719499550988731229246189002197890620550822590790858387903878059880757038432600239145527629261198157)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [126832664939087098279904159287825431528856578379374112537337337586775830380543221738609904]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 241 s6 7168 (Replay.Compact.unpack 241 7168 56667008572890988413913777975456955089264190228747382201770198149572621215239600834500439960454546938328957737357673454991295808279980198362066223920483084242034632401573886664944228649435291392824877100598806032303904633995474214004401503668736613869801428564105240804348243531333947492796907327575922519931940106382112083787744367709117902221096718725861841339153944950176225527973109639184184021243034035490733596481663821051984412655171546762368781738064576611223159126769226301851081844393452740262996154532626641286314072074431918539342021194757691604858661695750481866479203641650079808722184920703168520714420692948099215239568196528276114787992870082669225278720386853424826701661472444238780519567177927619799394707060198542517145440555254970495363614163598069891909446922386276100000051658985156563344896958277988702314235056540716677690752722408512585827739762457235362766682852506911963856692570345943641912367865437716157354760441962529022180392852460684327454056341020421457165093742832055929403874069667438279439554850043417617337237203026065805055654114089245051919867929685358057939672815314906489819896225776598172368837322903157285513258893966073704408980205109815670067655226027808767153255857680810404138329032764866057227293723661216697370925619572605237386445010810600194155916825944307325193981700242118867554111223892710346463075641453946816443214244699525607588160729350545227411094)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228267037403992838700517349218606544362602899175688779105304584 := by
  have h := step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))) 7408
  rw [show get s7 7408 = 62419173374090228267037403992838700517349218606544362602899175688779105304584 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228267037403992838700517349218606544362602899175688779105304584)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228267037403992838700517349218606544362602899175688779105304584 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228267037403992838700517349218606544362602899175688779105304584 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b112 b113 b124 b125 b127
