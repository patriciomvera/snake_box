import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 39033266823171)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 4227337)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 9346855575561) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 4227349)) (.fork (leaf 4276501) (.fork (leaf 4325653) (leaf 4342037)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 65426780774423) (leaf 4210967)) (.fork (leaf 18143619768341) (.fork (leaf 84114854322197) (leaf 84114854322185))))) (.fork (.fork (.fork (leaf 84118612484121) (leaf 48932092846089)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 4342041) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (leaf 4325661))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 18143888220177)))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044))))) (.fork (.fork (.fork (leaf 4358437) (leaf 30239724199943)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4358445)) (.fork (leaf 4374829) (.fork (leaf 34637770743823) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4210991)) (.fork (leaf 4358447) (leaf 4374831))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (leaf 4374837))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (.fork (leaf 35737953558553) (leaf 35737953542169)))) (.fork (.fork (leaf 772530199529286403885105479704) (leaf 772530199529254877038446444568)) (.fork (leaf 4325689) (.fork (leaf 4358457) (leaf 4374841)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 4358463) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4342085))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4211015) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57729259970569) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 53332287299657) (leaf 62129454063689)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61029271330887) (.fork (leaf 52232104501263) (leaf 61029271330831)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 51132995625029))) (.fork (.fork (leaf 64327403610133) (leaf 53332555800661)) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 846815667870933741150711365654))))) (.fork (.fork (.fork (leaf 53332690018391) (leaf 4342103)) (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 53332287348761)))) (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 51133398212635)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 58, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605901) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (leaf 70926889394269)) (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 53332690001999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150))) (.fork (.fork (leaf 4211039) (leaf 53332690051161)) (.fork (leaf 53332690051105) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 64328209031237)) (.fork (leaf 61029942616163) (.fork (leaf 65428391780451) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454227529) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4358511)))) (.fork (.fork (leaf 70926084202601) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627683438643)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 69827243663455) (leaf 4235779)))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023743073) (.fork (leaf 70926889525345) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 108311090339971) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4571525))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 84122371432583) (leaf 92918464454791)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 88520417992721) (leaf 114909770817673)) (.fork (leaf 88520417943569) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 118208171548823)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 119311441272983) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4538775)) (.fork (leaf 119307817394313) (.fork (leaf 88520954814489) (leaf 119307817394201))))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 136903761797273) (leaf 4424089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4571547) (leaf 103914654638235)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 88521357615247)))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 88521357598865) (leaf 106113677910169)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (.fork (leaf 106113677861009) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4555175) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4506027)) (.fork (leaf 4555179) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4571565) (leaf 105015105872015))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 133603213615283)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4440499)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551768223) (leaf 141304358510783)))) (.fork (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 1119166711812874212685653246020) (leaf 121510330736837)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4587973) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 4587975) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 129207314784459) (leaf 129207314800843))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4489677) (leaf 4587981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 140203773386959) (.fork (leaf 4407759) (leaf 4587983))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 1148880900271092483463989821520)) (.fork (leaf 1148880900271092483464258715728) (.fork (leaf 4424145) (leaf 4506065)))) (.fork (.fork (leaf 4538833) (leaf 4587985)) (.fork (leaf 120410953392339) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 136903762043093) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 121510733455565)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612367) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 4563499))))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 133606435217507)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (leaf 128108608643239))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 136904835915945) (.fork (leaf 136904835899561) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 4424169)) (.fork (leaf 129207851638955) (.fork (leaf 130307900154029) (leaf 130307497500845)))) (.fork (.fork (leaf 140203773485263) (leaf 140203773255855)) (.fork (leaf 4530727) (.fork (leaf 136905641320661) (leaf 139104933028021)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021))) (.fork (.fork (leaf 140204444672243) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 141304358969591) (leaf 141303956283609))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 141303956185305) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))))) (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388927) (leaf 1262776220732490710621275799678)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304358969537)) (.fork (leaf 141304224751809) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 117107719839761) (leaf 99516070404121))))) (.fork (.fork (.fork (leaf 117108256710681) (leaf 99517815234611)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138723) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 16 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (leaf 1138755)) (.fork (leaf 13691347020) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 1204259) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11678277678) (leaf 12080021539)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 1597475)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 42 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 37 0 (by decide)),⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659019165736) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 105565330604086)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856))))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3842059) (.fork (leaf 4137099) (leaf 20737818640))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22348431376) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25569656848) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30938365968)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 41 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩,⟨(endpointC h 7 0 37 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2236563) (leaf 2531475))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2891923) (leaf 3022995))))) (.fork (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (leaf 3793043)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 38 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971))))) (.fork (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3121187) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3514531)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 21543321640))))) (.fork (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 23690805288) (.fork (leaf 24764547112) (leaf 25569853480)))) (.fork (.fork (leaf 26912030760) (leaf 28925296680)) (.fork (leaf 30133256232) (.fork (leaf 30938562600) (leaf 31072780328)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩,⟨(endpointC h 19 0 47 0 (by decide)),⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 33891401774)))) (.fork (.fork (leaf 18322194484) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 24764645428)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (leaf 28925394996))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33891450932) (.fork (leaf 34294104116) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 23690919990) (leaf 24764661814)))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 28925411382)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 25 0 62 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 11 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 31072895030) (.fork (leaf 33891467318) (leaf 18322292800)))) (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640))))) (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25570050112) (.fork (leaf 26106921024) (leaf 26912227392)))) (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28791275584) (.fork (leaf 28925493312) (leaf 29328146496)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 38 1 (by decide)),⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 21 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (leaf 31475630144))) (.fork (.fork (leaf 33891549248) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243))))) (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3023043)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667)))) (.fork (.fork (leaf 3481795) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3792963) (leaf 3842243)))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4186179) (.fork (leaf 21543616588) (leaf 23691100236)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 38 1 (by decide)),(endpointC h 32 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 62 1 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764842060) (leaf 25570148428)) (.fork (leaf 26912325708) (leaf 28522938444))) (.fork (.fork (leaf 30133551180) (leaf 33891647564)) (.fork (leaf 18322407502) (.fork (leaf 20738326606) (leaf 20872544334))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 30133567566) (leaf 30938873934)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23691165780)))) (.fork (.fork (leaf 24764907604) (leaf 25570213972)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 28925657172))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 18322473046) (.fork (leaf 20335738966) (leaf 21543698518)))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 22 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 4227337)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 9346855575561) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 4227349)) (.fork (leaf 4276501) (.fork (leaf 4325653) (leaf 4342037)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 65426780774423) (leaf 4210967)) (.fork (leaf 18143619768341) (.fork (leaf 84114854322197) (leaf 84114854322185))))) (.fork (.fork (.fork (leaf 84118612484121) (leaf 48932092846089)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 4342041) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))))) (.fork (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (leaf 4325661))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 18143888220177)))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044))))) (.fork (.fork (.fork (leaf 4358437) (leaf 30239724199943)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))))) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4358445)) (.fork (leaf 4374829) (.fork (leaf 34637770743823) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4210991)) (.fork (leaf 4358447) (leaf 4374831))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (leaf 4374837))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (.fork (leaf 35737953558553) (leaf 35737953542169)))) (.fork (.fork (leaf 772530199529286403885105479704) (leaf 772530199529254877038446444568)) (.fork (leaf 4325689) (.fork (leaf 4358457) (leaf 4374841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 4358463) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4342085))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4211015) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57729259970569) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 53332287299657) (leaf 62129454063689)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61029271330887) (.fork (leaf 52232104501263) (leaf 61029271330831)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 51132995625029))) (.fork (.fork (leaf 64327403610133) (leaf 53332555800661)) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 846815667870933741150711365654))))) (.fork (.fork (.fork (leaf 53332690018391) (leaf 4342103)) (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 53332287348761)))) (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 51133398212635)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605901) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (leaf 70926889394269)) (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 53332690001999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150))) (.fork (.fork (leaf 4211039) (leaf 53332690051161)) (.fork (leaf 53332690051105) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 64328209031237)) (.fork (leaf 61029942616163) (.fork (leaf 65428391780451) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454227529) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4358511)))) (.fork (.fork (leaf 70926084202601) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627683438643)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))))) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 69827243663455) (leaf 4235779)))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023743073) (.fork (leaf 70926889525345) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 108311090339971) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4571525))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 84122371432583) (leaf 92918464454791)))))) (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 88520417992721) (leaf 114909770817673)) (.fork (leaf 88520417943569) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 118208171548823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 119311441272983) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4538775)) (.fork (leaf 119307817394313) (.fork (leaf 88520954814489) (leaf 119307817394201))))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 136903761797273) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4571547) (leaf 103914654638235)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 88521357615247)))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 88521357598865) (leaf 106113677910169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (.fork (leaf 106113677861009) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4555175) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4506027)) (.fork (leaf 4555179) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4571565) (leaf 105015105872015))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 133603213615283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4440499)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551768223) (leaf 141304358510783)))) (.fork (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 1119166711812874212685653246020) (leaf 121510330736837)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4587973) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 4587975) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 129207314784459) (leaf 129207314800843))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4489677) (leaf 4587981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 140203773386959) (.fork (leaf 4407759) (leaf 4587983))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 1148880900271092483463989821520)) (.fork (leaf 1148880900271092483464258715728) (.fork (leaf 4424145) (leaf 4506065)))) (.fork (.fork (leaf 4538833) (leaf 4587985)) (.fork (leaf 120410953392339) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 136903762043093) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 121510733455565))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612367) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 4563499))))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 133606435217507)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (leaf 128108608643239))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 136904835915945) (.fork (leaf 136904835899561) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 4424169)) (.fork (leaf 129207851638955) (.fork (leaf 130307900154029) (leaf 130307497500845)))) (.fork (.fork (leaf 140203773485263) (leaf 140203773255855)) (.fork (leaf 4530727) (.fork (leaf 136905641320661) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4588021))) (.fork (.fork (leaf 140204444672243) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 141304358969591) (leaf 141303956283609))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 141303956185305) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))))) (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388927) (leaf 1262776220732490710621275799678)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304358969537)) (.fork (leaf 141304224751809) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 117107719839761) (leaf 99516070404121))))) (.fork (.fork (.fork (leaf 117108256710681) (leaf 99517815234611)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138723) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (leaf 1138755)) (.fork (leaf 13691347020) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 1204259) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 1597475)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659019165736) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 105565330604086)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856))))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 116562057658446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611)))))) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3842059) (.fork (leaf 4137099) (leaf 20737818640))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22348431376) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25569656848) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30938365968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2236563) (leaf 2531475))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2891923) (leaf 3022995))))) (.fork (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (leaf 3793043)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 4137107)))))) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971))))) (.fork (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3121187) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3514531))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 21543321640))))) (.fork (.fork (.fork (leaf 22080192552) (leaf 22348628008)) (.fork (leaf 23690805288) (.fork (leaf 24764547112) (leaf 25569853480)))) (.fork (.fork (leaf 26912030760) (leaf 28925296680)) (.fork (leaf 30133256232) (.fork (leaf 30938562600) (leaf 31072780328)))))) (.fork (.fork (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 33891401774)))) (.fork (.fork (leaf 18322194484) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 24764645428))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (leaf 28925394996))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33891450932) (.fork (leaf 34294104116) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 23690919990) (leaf 24764661814)))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 28925411382)))))) (.fork (.fork (.fork (.fork (leaf 30133370934) (leaf 30938677302)) (.fork (leaf 31072895030) (.fork (leaf 33891467318) (leaf 18322292800)))) (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640))))) (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25570050112) (.fork (leaf 26106921024) (leaf 26912227392)))) (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28791275584) (.fork (leaf 28925493312) (leaf 29328146496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (leaf 31475630144))) (.fork (.fork (leaf 33891549248) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243))))) (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3023043)))))) (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667)))) (.fork (.fork (leaf 3481795) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3792963) (leaf 3842243)))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4186179) (.fork (leaf 21543616588) (leaf 23691100236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764842060) (leaf 25570148428)) (.fork (leaf 26912325708) (leaf 28522938444))) (.fork (.fork (leaf 30133551180) (leaf 33891647564)) (.fork (leaf 18322407502) (.fork (leaf 20738326606) (leaf 20872544334))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 30133567566) (leaf 30938873934)))))) (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23691165780)))) (.fork (.fork (leaf 24764907604) (leaf 25570213972)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 28925657172))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 18322473046) (.fork (leaf 20335738966) (leaf 21543698518)))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31289353161211282100225,43893531317140859200334999466348547,513829190448619188720340998,62721974620447916003343,29856974738307892275596510602104849,1862084285640941804983915515925,29856945013238511299420266272559126,2416681423240792168138723168289,334986226650931677965469319433167835170,43974660955555465882030788471492654,4476666847251496850742612987951,252573765106094788093570493781053444145,180786690887054981592196098807461842994,2795589178279578608743152335584827031729545696354209435707,43567507215594198805125342282715197,42512821916204311943080085215842366,180786690887057399296261342489443831872,206045106109574001498458168018311352473,3763488851832612090560235606202,2341300876828104719811335405163223560130747,24942754513920459280573,180786690887057399296261375476134842564,32886730854116157514563312765433374896712696565960,29856974738307891843248747082846484,25151990491887668129870123727786267,244597423605431251298329449129104019881,2308629783299049774904388932634775343337900,334986226591506927531424742891830645165,233962301564917945434038904101108486575,126832664939084380869105050160999895144661094166118066350371176109246100210742689357992434,204715716399240931661029344854877540852,180781498580256658232740009300354929142,43567269502090665129625028923593208,252573765581478272060221599536183153146,17525824332698954829484502415053309,233962301535226727747133575536386150911]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 54173907036984868276754324153897086936494658780949292438722551983848835630240669523652585241828226258978904259015632533049328039630568762541641691914206853804512299715182624799021492845020028735785439416637517944677164845433884481594660053340357035422248010851039204881319915980100419931901253146805967952600676911462384669800594171555522530954440783639351855220895702288270440778487826476182717112537467524358089211530450143488958976005867156393710857077771547675869268099146137199723951560517420033365838831596520821086795037114677840902648995822842426637155044220158562644084166184712784274378092113560771396507517762897751511615760018067914901771222957443231435801246122308050246124800457524546317582840378204517684219933344497816011622212677663424606706374437795933600139930570987516688421327236461717063942614982174249260344250931335553641314712682770698515954589558630433561094213099250703037172463636207319033462342833533271232231591590784713903381994658532353970580277859137870985136922015229909788091048626397299923854083598966717229196127800707326867129457553839027062752705764775344851284979249131732499386886733060529495132719159959158549793564626241791678162283258626953739483808150101046251101042868359760488243426494615433821335808358264707826391594793875076646842223175699448934871976694041540058729021905055027976233641633957954588452971841039168544851226612420183771297861076789973856405140781613681164468401636983163062398848170705691896415540369931591847697783138082017783209654082919035696758493239678765152583265419377155072421921349759859484524830108758119361328937590426607289994324051481388017469871350735371975743366065821408883154289051308203658023160360089040011102439599926327961784262100725535508172032709538211545091774233947954338947165417153105758882924226403558097671424011451453529154890039526504051841510642120568072935573018904572666492189889052060820647716778591873335268622631558155175165980441803524706988314144663320966083500311532523620091817458290721114031631246742093619301413354618523383136600842342116855379452407574883574244240073133280179887500643951686061744329643788907306423009087123755696005395696909958904855061641701535092084320542872155625474865207033700265300662351915539602422323322451812575340127285971130416434623299434958858376631220510905092790593384580893935029766801290088860655217439586704571463606840231442420280678651705054614692871211217994377781210381593006295712336874219414429097094238444087472874861961380345145651793351572965328613097458554710608478968653825769532664273316949735835755510374803755418512579788477511694846321798963396048009453617365042586763449406481722934043241470395379222232122984476933342296417599701816468441731558571690886742843799415907219977335031887975611261504997935608141933009353562665218402989082679725260727696370679949330487039926937894265725936017634593102578984070442549454452071420236811927578075819040425124300750)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [180786691055414826934773596026428461568,180786691055417244786286724495748370946,3169205089899514502266808701443,281811994949073091083036218040371122692,34400878286054996355003299541553671,145237709320,3644650234838908657026756776459,281815159004971260743622292214492959245,3644650234838908665822849798670,24989711405599679413259709092336144,147387617809,42269670743487100654289191162679828,29856974738307892383682901658997269,139865002520,140938744345,146311647772,146312696349,142013272606,3644632100508856551023087981089,285804709508823820836869160389517447714,307072357253233727294579514814862135844,1287211731688800043706501192404475069912759643485245990,3288099320137791868688260272679,3288099321908733349556975440424,3268289863133344097525284803113,28337441763843861025323,10397551317006367000822953176407099044461141174114772587055,233962301564917945434128989302559871536,233962301564951795799709967101868380732,3169281252668872079474821173826,212692057335377215059369014069516309062,3624840776063483376198047175266,3169205088866370713557492830869,26936109646286007343011323707789981,43162096766047774152942870219264690,271180036964453118732863071963556090547,24990355211806855621439434022064829,244597423605431251298635693903765213887,220668398865760987745790957904384791233,43242750948432238402841872903017155,180786690857339584946068513693184037572,24502874215652749248897149036860159,29856945013239396743135804331037440,25962722349988821341376621411570436,21073691127132568852409719913462497515607019136528499483631095527408343896354358588425819701840691771409913499279856526004998,244597423605431250413191978365706736393,265862395022569459364472591800288678666,334986226650931677965451236856615932683,265862475835286759219624245176182510349,289791500535351403257753963260164870927,314022468434759510344411729476787112707950664542644063775027110808018649971269223045096645487361026310064681550713617,29856945013238511299404873109771028,38332820853847557441815114208235237302193144134083621885984087168567020003783660013629517966371450999148583686934,180786691213871151963536491380830638871,40891863459700451058728490971697945,25962603507745050016945417319125787,289791500822561956476607493682885169948,311059148824479106845913790120268010269,36348603640774365979220955191317279,904032306555553959086944797447808493758212629883982626,41657524977320113908159717963498964063937754141478,122047429718497046194311240301905140033911867413291,285803329997958016003047179914728379180,42594189297145527381072347183256366,4575714140242945341170752361263,29856974723800339286011030179058480,212692057454238801643915383324452229938,152295843309079359816443147229388449159475472242765299927907045754090324848832152932636160723779687219,44542568424457712653901311507501877,113278777098418822272698911679437475072252835992377,41945152189828673927506035142103866,1807715528375983369304425462184607456072510,2733473160643470340087429075777,204715715923870748239973569215937516355,4555904682500627811459051950916,30830530399281991810323858977592135,30830976061325863755319076650914634,3268289863133308068728265839435,150108592584296347892070645002270827794122302811872087491481275147680371849632777009412647546756633421,4476666848432088471460024292175,24502874109260193320881697697502033,265862475864968302991017218532130722643,38332820853849198080107484094985224045717336598359880567090322350306038182397537819978970655594004195302657069911,220668398984575424452448907742681633624,22392612138036380899976930207601497,1101580559825538042718301262144090851154053824177017693,10073617124970952146385655593849679006756076359970167072999128195959144132582943923319755534019951877794403167,38332820853848651267499630590366876699851558016589893203913943311331775289418957358710599566910774586576797274979,265862475865002157194043504385235358567,380176407275923842260080016913644009504578146004177768,314022468434719187282473312119078780853645912674717499249665896161720392337259793944679775204747985876081393793078124,1644360053834124834132871930343372253205357,180786690887057403723516010550748517230,1807715528375983369304425462182401990366064,149014967221904841930062254157277323212329057320527457441283284576365094679498338213584425833050772338,34401264537855543892709526683784053,42837340469862738669863241236419450,43162591934802553608735312398390140,43486615319706200879726026239841150,149835186243698471401701942492446431224336495857112412104942948553768827054198104184793243274434417539,150928811606089977363888193606005241907013080572559018323155833856973803553797792146404999862945944452,45110396607160740651623352146137993,45110475893359959425771834543510411,45434994447018386152554990564086668,138791064461,138791326606,138790015888,138790278033,138791850898,138791981971,138792113044,138792637333,138793161622,41944676733798531495709248820712343,41944914447302065171209562179834776,139867362201,139865789339,139867100060,145237447581,145239020446,145236661151,145236923296,145238758305,147921341859513335967698142775153206428769133380978875055055504541270418850433401086189134369733579682,147921341859513335967876003043718512529652472605080851223070399273160118179898650251972669244539245475,43893452030941640426186517068977060,146311582631,146312172456,149014967221904841929884393888712017111445718096425481273268389844475395350033089047800890958245106601,44218049870799285927118155486925738,44217970584600067152969673089553323,140937696172,140939400109,42593713841115384949275560861864878,142011306927,142013141936,142013207473,142014452658,42918232394773811676058716882441139,42918707850803954107855503203832756,143087670197,143085310902,143087342519,143086883768,143085048761,143085179834,143086752699,143086949308,143087014845,43242988661935772078342186262139838,144159773631,144159970240,144158790593,144160101316,144160363461,147384931270,147384472519,147385390024,147386438601,147384996810,148457952204,148458738637,148460049359,151202217946687853854256896115829638476798887527318693709694160450885348349232464971024404135268160464,44867007691916920606535985130705873,149531956178,149531694035,149531890644,149533791189,152295843309079359816621007497953755260358811466867276095921940485980024178297402098419695598585353174,150607008727,150605435864,150606222297,153389468671470865778629398342947259842152056958211906146119931057295301348431840894247917312291214300,153389468671470865778807258611512565943035396182313882314134825789185000677897090060031452187096880093,42269848960903835281478738002482142,41945350216704183943947613135672287,43567942984996317577863393238553568,42837994143311386508185462827783137,43162037289307330768059620097659874,8762595218031459531729805416698851,8762595218031459531729811590747108,43567685481380364176538565123380197,44217594224227918884573400583508966,44542112777886345611356556604085223,44866631331544772338139712624661480,45515668438861625791706024665813993,130279922101853633253984182421229278186,44461220852975272587126889360790507,43812342201985809133755960339600364,44461379309302662587322272380752877,19148456740462739700920832449975278,44217990394058842542234905365320687,45516064608692549449367529447625712,156864482255270293048355539223127790577,45435014256477161523720047385777138,25963197756440607443559670334100467,13551206772314454314460495796724494225913480970818666810651180924731234043336549300127865487070196,118666863415540552572211768252611948737574256022478973619823691051689647706819178529673917459209491445,26936753373896771997326899487871990,36672854840490146402280107889759223,30830976061325863755319075576124408,3644646608061341711345616720889,26936753373896771997313700248065018,32291636424574613711617968346076155,3169281252668908119266956415996,3169281252668872081673844429821,4437086614293784211702045217790,4437010451524426632295009489919]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6071296697743441294014176126476409402211252904139653520868997550678209233526501145097410119478640356480198284517098451333702719404620341390205705710890139674824331946301164206203507980929359729303271026971837675678816034946953837417217828545762594132456386792417203234003457791640169420336889162323116141537376903791967000165793126033348380195190297271553859616566727642915034531196753704959469158361360526767148431131227056543998951370116883995402723855564248460397420730644189955103366725491927028978788527324049284398383817473969562593951948248186375628982829190893672318337353509484746779960264495363481489013790357939353091004131381951167468870830506704621273777400488145290134593347311602816990792055909381144825488941208788616643497860699217068470324756752154668097800669310050647608359710350884732663299244395941776924739213830139603107658284195244735113656142260844951491980269049837342522583848331114437163535707983895937905842834408088213877840180868433723673434931579123765303042516635093365995404105206970586597512112303111851302007457402540317298382272176883587629661284392361583216138790516296111572332158515024827329208537193953765718947451905522579904163666295693063372057361863455127663241963144321790142188836975493303480795705767353989304950957888897827509993409808515945783458526087958425572561798308035463079464188093738268697288742325656644637509515325347009339174565487648976914162486730862797303733556547695747579189904377467446699285880511897559761703441798056095288936056349183646296498744104913575172032715047767504357624899078086570137484665834853742354830165843849597180882176508532978121806705653094704926511818530887186422500415686838732308273907828749494291755987807980175424854861153776670510432453035661036610598104812323661483233470038336109660136684500058954057117279709841910647602027179340831774073003684669598254754817484479185129810581347693373413644735383847584372858561237177474896323644151684319937394789268847530397965998760094936592479479425712069240489908168611391636482912144283721282245333881131399247298893234030734078004930608452963732883148488032684828724853754895368506066844737456394622471849180545773000301985981129301288337361337731520824271293035177634199095112943275742117683359378984929983073244387460018077769827523047416620310118918616724244804269050792505252759902036904501007612631408249754788869945560408709532620863348185890062976461028649359246730932498891635062944932496890256249909484544979514536032114913409956145223977499119216542298343953906514625052621266313175284096945233627622537109349357085591887371998480511159261341777872611804230379247469564643842052587782432608696928312073140468059693633762834532585315802775637999804010741860912207943761237604795595008983747122495287771691618349371345073527855563895003912346385644300350209725234109776373405520327775858295168944691824245936797252073085284597497793790101481777922296842510220218394886878773952795409217320777722599250618096377101768559399051092345254083116213240590036212455454755226234730176641607465690627464189938577736324191130071067513929465686845692279438690702046827811863295836390774204532374402411059625458851528130891736618078459435032446812356875576416150552797156586205849711677554986393270227490158137728617704997846295094278484753137509299990822653559530985968797773204340638381443871678180307526998493746098558066000602307001027387772121289695404255220974836347008474555080766540710253111203009931916787196969294550553657988750450221166925505444152092349211603847122513636451114515235729729032898723056605243257870952547765133171141857679964344046972110243428995233170966408553465944575520680598072301418799032816325171697909867114417199629053425206457899164727171395870687890578995032177210187641240530460386145732476114043387305955631560072974747308911655902233692365168303727523053193771840609929311879530426994278596695496079348850948420947502698306)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4437086614293820249297304687616,30830500677841897104213320446415873,3763492480381300689683561190402,2614577723545570838075144279043,3644650234838872628229737812996,2674044787859293618926168249349,216680227991626147812073671582868935686,3941811461496542637806823085063,3941850147122770305940413682696,3307889435804919377075756274697,3307908778618033211142551573514,3466384448673483194015612343307,4952064842608042356492755145740,3248480404358026903089242706957,3248480404358026903088705836046,3684254645279851767947855533071,5051104882929962842485103203345,4575694797429831507103957062674,3288099321908733349558586053652,4555904681762703998716461061142,4555904683533645479585176228887,215350837716757361802056450171237143576,4575714142308998702819847902234,4575714142308980677426222142491,4595523601084369933855959290910,3090043418600422822463457203231,3090043417567351111140193866784,4437086614293820240499064181793,4437086614293820249297305211938,4437086614293820249295157204003,3644650234838908665829293298725,3644650234838908665829292250150,3307908780684086572791647114279,4595523601084369933857034867753,4555904683533591429792578016299,4555904683533645479586786841644,3248480404358026903089244673070,3248461060364195340917863093295,3248480403177309174984658392112,4496476307207441694694159094834,28559851265248772635984480359683123,25962603507745050016945417319617588,29856974723800339592255804840252470,29856974723799454148540266781774903,4437085405367964597072870511672,25962722369331634563314672255538233,220668399459958907385740074008964404282,26936277996459205673996728802874427,220665883688486002845391156707193164860,28559851261624356414445016544875581,37484418610013882726389100929553470,38332820853848651367672917730652548836355644719504672293024860809297699387872603264835030071255736396310932198463,38332820853847557041317542983285983990923573324550475982527145763761992390416270221481096386692262525672007767104,1269232338501753784280145374108639786889889920920589377,26611551472501989533895802172478530,111284892219397886234458730470933048559103545413517566744923846883903706113843854372195288654597428291,220660853759855111717377115745044272197,38332820853849198213741139103270344247451116762343613113603154337742467839935309097537633152674734410460521665609,244588336937369961579110928389862036554,5457542365090772873683105527779497683529720329770902789221356093106134140005191049891830210816894780218088953110740440142,354247131342993247830427383323773178960,265862395022569459069324686621476656210,233962301564917944548451073376853660755,37321812696675042520708286523020373,18290428008263973559745501190925182102478409013156271089879395608654887898603728033515397705733207,30830530399283615249872336041448537,37321812696675042628810070742701147,244591987919657472651178308204752180316,36348613544294975356125141701792862,27098388731365660535821866190967903,2341268975356205881830385713793776831861856,25962752094399687139712835882325089,350926170773647339050603343604129010786,927979741990535555492863606823867602261265081113449571,36348603708474949747403141386605669,3644650234838800511252675728488,41378641290188386404907991969535082,26773880095735248403402004212552811,55660805509654696436816868863805648613869297501200990381335310990289409135,30830530399283615249887734573470832,4679299420635788313123299169145683688337769492780195864269400959977029526592659214727994944584200199870714995,4679299420635888437513120617063625982143229565229477608287392865027592551562199440915401691356665773574689908,26936159168723281982628836965651576,233962301564917944105729211220783797370,281815159004980933183323050757386933374,1227449845708377877723046010540718866552405349425642671517425940712076784671904943398297603019656482886783,26936109645077081523396694264648832,26936109651121710621469840138179713,8141604095638547892120304075643675190909192072249525736583,1256566527356689332458532031225424725716863598502236579697013715685698636027391536134959226182952208667785,5620408538847735341439116704470729969573631115,2068999877609126981555367684919829447742604,61873882743110768079272927116355900239228074247995471080002702,2945653665003042088581688901435088437089423,28559851265248772599960081387230353,204715715834672574343773432228915319954,204715715923870747649659740058528388244,174443973988401363246565036099699655027577094983116954663274222741,3288099320875715681430851163286,233962301564917945138945061923259389079,233962301564917944991317059540984763544,34238985495089327422093531833013402,1238648569419266898774072492980877171491890434524359383417813802877988301057950248571912206236779351741596,233962301564951795799709984695933473951,233962301564951795799655930503409702048,281815159004974888111430989679873496225,233962301564954213651331188558778078370,233962301564937288689946671139265156259,25962752021863400093087530986476711,32453905642403350847595833979311272,265862476172013705378482625205320029353,212690516020761455292179093841878455466,751327671079381300143742187551609514912241527158019244,2373971972710146969380657909356829996651693,36348613619248819002193903611188399,29856974723799896564089489206973617,281815159173344405303593612030386640050,36348613619248819020208301852234931,244592150178934301568871253892473001140,5268825141150053860269454464188,196210475538831934647383962920441103879536285684925,7405832655303098032860191661111268814701209764465127920834,4575714142308980684023291909316,41378651200962255191273814338540742,168821191800840131848027118312841203506587338118345,36348603708474949747400941826479306,29856826164950110498593756398720203,16414829489969283978913743081716961676645405901,233962301564917944548577176378059789522,297767842154857183824535649307485181139,25962752021863252519134941309998293,29856974723799896564157659196331223,36348613619257083251618719209002201,233962301257902770029004739477326795994,281816538684196910920219998687172236507,297767842768954025997386648549674226908,3049099504547007381474554782094345973372125,27098388734991847698855393933858015,36348613611995263976402144514282723,22068687851214777970012093631698148,5716005690453829319751669583890992020991286702870328944601574228399334,200727545010072261828227523482348885224,3248480403915305045320213468394,233962301564917945138872986736766784747,348928272010818129802198241841128772845,30830530399283615249898732911465710,30830530399283615051696364278158575,341258444614200919313745958197302217302307576102360305,41964343434077515671559410883274785456876090745899158254309677809013167347,334985658654310537019091836544430642420,3248480404358008888690196354294,4209304437401512788352527504633,36348613544294680208219958858781948,314022468434719190563783320555099959594616440206391728115266722265034946967469061854827362586670553347392436248351998,4437086614293658086717048526081,67495499777097852517266896227230105286549613074231771781271944464718251710403873705578984690375580318088088884506,265862476172014912385984982352971142428,1045463084402588041173337117660152505734438,38483200975587119293864798920141190086625781092767529488568521369289158054394270715970169689660820042393487250730,16713943590072228864698048586487138,95714558020539306799624430553372562789,13631205511711584465151279251068262,14117795160804815050362431677699481,2703812178204452702422282311103,397739251164516792961963464,115654519539296047557230777772704011724,750889624695647154716805006715500988244111190711127072105128034577571052153194530539628176632618815993997553003138008213502029197694273843312643796021384658,150108592584296347892070645002270922165454571842681780124791136911150127261997894265948021444413855188,233962301535226727747097546739365713365,245260739499398512666779906751748642263,9991937194404147590525899998209305416487704027,2278359634476715892568659470318027613487563722579676177097440751829661841085724847695262947309780652445059733627219350547426286635640122505598042994479816720473488522996793741360076287]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 39777881550253689602819653134986492961322070732936659924657494573754397240584507505398700385343070038843862806559318531953480674779476243444956939045931068669816178653861831553123361128724134518388552178729398527145167763691668847119293540769492794853195779710241387345874384705372662656393606342322986338588220654211135577043128679373090147787115451268021454759089819298035126466421968680437451854837284039460334202254493923618752957252244763576868919913832276874819733369257907005407485146370994389499533278069681125266888926594036882825735460033960244310815465288899196327992606121018076301412125565848899050196321169510781591052902182937247869429445281215185046723958500354348937190465398283304741839160611249303243496759880716322633727660140561408798852901675154069165088435435611050568927715193339857190432893855438318058369847421907705789521060117853243662074462681463400202825491140292170755275345232801206294150971970531991820108577754046452683336843324564496056052868799916010316714440137353899282939975085356903440610411499958298532019727254890784988842116101450766652820437504881130184821980642058340802101696109403551593464910175859824498122855661961238294886444069299657622434056975296150307952245119466617370421992225764689264304019872799849009909536624918704233500785956175973818896272466055644645839764791784808417932863291616890949587396307670329697149774596833968625023940811626520990200453942911838640499915746611976851131251072120985178117197337407456843833756363514347646832623275316038206226005773556399832010179509806943134086823540825048321498703050141653101718160227192323147675366872684762215046801910592074942472045766261258917453569350641006880015560972433881324689631878239091423758481381546849261769269531061110205390730621772866485980751006946176279290484451405642820000510670934155333771145220116059109550631290557264115096118657065609406583638878419623660027303692308970750213301434392973360350186374332212878158477023418815834826858545501892637466518187881247142568990888641728060499098123740214529931382408263985074754545425586794879802998077103542060410570555175372496554138700372731166139988691663221353394521453918780279870411855424493289051773437540635072460065646444083312940278569902825118985015051328049624686122410674507459894910982222381884607635320104690405770126892569773030164025420767606008902972890812290156775791743907516861763891449773996952296261469047474688613334775687452739837254291576665001140053576439825465313436036132941277027857019414253870111259502702247256765379959199770551433634929649114872160146788673305679271854018829693766795073036577819038525412900608535055879444626047788136487568560232668563123458863103053522317972257997125040165989571503911536836587522560869969725633851480686587463661078709574299004407765192346524961932063172955328829363257914217602555345220344195060000211532695563628554484681817573564579687523914899988520818328319955207262469034496872030734131267348684108537159895024645174166189993908459405794370617719327704375583088899014038017565823893864570531295309471590918477448326680651062691094850048514662988784774082088417223106443340926209323600663757770056797524755475103906908642338262041943792864396198976526086863595422786414231077315802684960056849087325734581235757657077802861602702247612023643278896845899783599229027453582943662456963562653250873196235317892640220603852169296379266091914331567134841424524968522415419009294665023033477053456560016373122605899600722776308000096032008495618124045222140128476693550656309228087012037998472885951993390068829044296314295492105031282082543443910)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2814859607507293618933214021940750292457052,271182714529760371142857923549102610024,446096283949101959950210667,271182714529760371142984030935738750588,311059148814575586827084950650304992973,353583896776798888393265819896591226611,26611551472501694385977413647636213,11683460271360928952060639893886712,233962301535207383458027994200604153670,52093929536524157818735,244591987919657471765212080543328802672,147926214596236314518904707544538765742344760727853275828274652310504298672905878559358758993690466161,150108592584296347892070645002270827794122302983523562516750888704149811231223058260562225200627816307,2337505251030925999026462627702,233962301257902770029004739477327878008,28559851247114885305742838762870651,4575734691981878789866722367357,41378651200962255605622572242147199,2572472061417219609094958412544927215434901505477338977624539710097613057100684915540721405360118859281422384730472552320,265862476172049973448723401007897778049,7847311080477194340112942255050740625309284784678437132162,271182714559505990934475874395163989946,2582563900555343344684860054662418105686711961219542629057790992504965513354979808075375543140427411471315625728700159970,2814898825899734948486219871193763530479587,26449272401930184010181749831210980,289791500574969112473386972039515609063,446104400660633770826766312,2874788520368320758998605213999064519350249,29938074632308680851132003371259884,180791640716103037802978328794078910446,26611551483382321910427464744835055,233962301564917944400877120798183135216,36348603640774365979214356245157874,269408099157023010857464874322448136472502234062624756,362234832558000212017263669949102102518,36348613544294975266037752501409783,312389269503781738784198393634795231225,36347989618887069809970807240136699,29856826164950110480566163481204733,4437085413632196007489959270398,1229689590450555681931842723858603394419855291469978663905391730320302695353333327156775724832987539412991]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 114830765777028716816003729246463972348143931570003101884580000598100327907014469185157182197597651483627600058262196799425124779267306672716917169653607162818509151085360807633208211631900454127895002820952192409467872600113326807696459906246469223537208746536315470054394542041812340478682943465623169286173492119105667797476897732891515242455246318210889075479425612891667624283308649773512968142404707655295881054801773783200836624216419423919016831550168658553359894696671847495017428579511990132863570709216681887538991641662911791690480138142636298012972159756803849909952424855148386789892066793776325980249183060274540877959456778756635055912579605107657693688894283590155843240154936379609388011401048380249119709636445440597696561375812416094497171856242341631494196551194729706822979645574324967604908769200110782321991510089209756244960731497882213469157501270554261529947923866131763415861147316710912729009472267692529622690048131432510552454698422511721724763814839272322735618220472275863698391450010317688731410164794013272242317014997303714105425845942318978582990911424182787351219299601402834152479411909037823548108562041541779157325479225562763548876568471872779327121448949791197479936923805620682471080175681441009360479862503193367697820066220254722083382978836546886216664987949248237758130690869859284442185866345200981780873577595345246648000201477326872622026975784285647855716819284536702250902180099968730931002950647110900429201322174338134773956504093175413976163826681503152020002482368347014678144828064199987074522579506911621529547361760912171544939781038363834000926423527850825416994752625078237323363373879512204129393234144678521789326164706612189850783215995965374171774600965700896677748729152097076886274488375092314433727956558015198399028000049110664701432432730579979341074436926373084269992753332859026970994692066274347837668674344043967227810222140379329374386194360481308639189438786005452248299888594922678003831038306438970252471709535280362186276628560555613281601331167658853242425926513649285162114692190253887157992255582132283840896666044684061795384361572181890969627830219415165905362711597716525524583488119474526645210655203747590139589924931524453446486175095785459548746829076643589962237972441076192607023819222320456534015149527013614642983089780013556769367794223720087461254386129946986648298002642892861430178630082895386606094692399872993610664866436254570235535491603678631310905966950517100007220826899285959503996975225179492097589167435317405937570145045834569169955973570071721423200581760992499297281064540367226472223824945722351902836777869989383363748362923045592015037227246092964939668233467194625465650048045994698817890390060023780139889251271188152364843724981388064532944031991128785110119898864545924572015152479371902091394773436696704049524563706632062353972985673359229510403554056207978757212660936527369128295388516704664740433931612957031595356388962470392)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [200727545634048443732645679314963470347,3644650234838908665820970752013,2177932774376709174826369230320620253517843,180786690857339584946068513695331817494,271180037132861326126063841157587933209,2308629782974481707271758689410057663420446,134472423808343525672186717381100637300792832268322,289786957275600183955413390601866614819,30830530399283615249872344632399908,26936109645077081469344695127152677,281816538377193826839723596556755277864,3644650234838872628229469378604,200728924847881181770702995869718222895,252563705030939839788697532302248220720,37484418648699361344060452782938162,3288119872614595078127415236666,697754600885477211883748728502318361967122274891102690549785204796,4277165383049877088729419292831707141009556893244714276849845020879680995933788842732626626256390323193776344236428466240,4437086614293820233901189404737,354245183993957794326849152608494524483,180789044280397931634582743388680099909,41378651200962255605622568215615558,206045106109574001941288112178397485127,4555904683533627465186666747979,29856826167367962083766625080088653,153389468671470865778629398342947354213484325989021598779429792820765056760796958150783291209948436559,348267877318712142683245419468543039572,13551206772314454314460496790697312606325204058590144870972172775979867926811630323394270189426773,2308629782568744379888528690664498496018524,38332820853849198213741139103270344247451116762343613113603154337742467839935309097537633152674734410460521666653,281816538684202956582497904731738085470,34401432877147376757435356195068003,354245183993957793293813470082250152037,233962301564917944991317048532981880937,26611551472500956462171267321206891,214361797395662364592658015106521916124779203225329934016378091442133225760038501038004338,25962752021862366931282220647487606,36348613544294680064089377620138105,233962301564917944548451073376585029754,2177924134394696958790757577728824579725461,2308629782568754283408842757536114598484118,29857420400348812579478538015905943,22068687851210498055109441380161689,41378651200962697913131583367780506,180786690887019922300471196623978010779,233962301564951795799655915099240568991,334986226591506927531406708697816897696,4679299420635688147987783505046259077901559496120930565753610834692474494782645198529869496813042101110544545,289791906470754029510015972627910891682,36348613544294975410161736666749092,61873882743089940253562598620828544181005100395953135930480845,4437086614293820249295156975823,28559851261621995177147189905332433,26286993318060046896767398479763666,289791500822568000662839593871653607636,4679299420635688115395207883701902342642037759344540525210833223115477586720736111020641648766145327840467174,34401264526974473574284728154101991,334986226650931676194563869560494889193,40891873363221060489669272447752427,2069082299643563028440709961457790699313400,281815158975264327168581900466495166713,134472424053356799471116692638978624781721787177210,5457334272644284552493048657322904781883776575884150458990736516751853412607705738394153922338254406551379436034846726430,29856974723800044570442618959862047,1287211729547928504647561370817046115738516938911127841,281811021314183953288591506791925553444,281811021314183953288591506789509634341,3169243775968373949579543353641,34401264523347253393620483181910315,2896650335486922270927977336381814061734188,119857585710319015125355296985217002404918193133869,271180036964461581656322212317681588526,3644646608061341673967591004463,30830530399281401352353118770600286,265862394705648344612942549387177367906,2943916169519694873247561717574021342166096228,2572472061417549908741420887873840027303531843934113300850408926861811955741761785690520880974079423199366001220644870501,1039013191181001508206668283831360844660576324834465273866978914517401125545594048015627295078,265862475835275876673440246468148992360,33103002145452433817909320525551978,372204529363633854591404245344308795755,212690516020761455144461021662589786476,28559851227771334232054041977854317,38332820853849198080188974487374724575517519271617335378092342419680695904513863128836055211699315329521112160623,5620277838513471104152997434859958932336875888,2308641080357651632479820136886931633215857,351586728002387962581041538487933835635,334986226591506929155026502343768938868,180786691055414826935007816193742739832,1211771632513133248248658151011045582102324660323362360231706047000199763711191896129153287290235973114233,218001829662727834746766376423557011834,233962301564917945434110974904051734907,85178064444127090759227918082405688099050111331610770401401213,26936109651121710621469832621758848,2177924133907869592566920800272141586536833,23059329904700641910780984190823566856069159299,22068687892318255800852101250423172,149014967221904841930062260490651176196438906270153471581963566293918629715600159202444317670502406534,69145772936282286317764843644814191141737763501397029997184684526241608513959955209293478460502399723906588055948,271182714549567408672370972777689913742,927990703253169466154378442547320940739615716728248721,54455112777958980426130,1426203646406363384273394833812,21905774902143333542426947486849429,32291636405231357677767748917238166,36672854840491326993900825301064087,3169277632975053047279622986138,90779416674557149625814071451962433170195990823321360051192998457281506193477672755688624706577078683,26936753379942138965160789619939740,3644650234838854561045811730847,3644646608061449760358647896480,4437010451524300507314308258209,4437086614293658086721343986082,36672854840491326993900826643241379,5159836853209985630387390552484,32453915507237153225034192329906597,5546266388730122256313482353062,5229169955971864506967905409447,5427395123654208079483262867880,5397655544949697129464526444969,5556111869978225804651614345642,5120204632899912386988392815020,5437269626206829298261298420141,28559851265248772473837299709254063,36348603708474949819458535864703409,28559851265248772599960081120139698,28559851261621995051026607250610611,3248480405686318590380841638324,281815159173355285193176217340144261557,28559851265248772509870494774729142,32453905642403350847580440816523703,36348613544294975211994556972964280,24502874146737336648951355551455673,28559851264042208053658877703494074,4575734695966591693565215578556,15903310803448929840574241018223037,19983776342956023431629691417193557049031793086,4679299420635888449750256900722957138644804865676573349784798721961161459787130249072660228937400632601582015,180786690887050145741343654714395564480,265862476172011286936547585587996531138,22068687872975737888951016173574595,38332820853847557441868081122448725536452202173631802748445644805551226709582693413683286436201359054453233260996,163707095806951563424863613256323665909027014187462,666203901988619735557019717746520713321498158846130175844025459711498707583042377956758925522057805488307300691188167,993848156205877428237179536917616913653569662451259848,41657524977319448158416254658033963592196535982537,84326752191332344169331019340391336424846789412546262650985873206406790762535041450572678394821804888774303390155,41964343434077515671559410883274785456875522759202093493273469692433209804,55661398556079173228759282760315905720178101651437247101841575900556696013,48552154674371923909070,217345736814121084445590308595402841165381940130114020321020875303492182742113701291203023,211377857977203644739725721617640991084176466320545847711735307580774268777963300784806352,330041766593454182076881361,26773830569670458128924066040617426,26773830569670458164952863059581395,8762595218031459423623622881810900,8762981469831269181649889574099413,43161958108293513674419926818986454,69726994941171829597999132284306923280826738709322846127602110873907288416422629215186132737804311000,3169281252668782003083959245273,4679299420635788313120811824403513715500698947580771452379828384203440849715130425343218798703175118264310234,82526172306850385175788100001374078860786733046622265449241585082253786357118209805922241882783365738342759111131,5538237673780988767109853235662638125941057641742719660523544427309634606393919913864872862791547472544254121496513976796,233962301564937288689874613543615076829,44542112798440445962242664922520030,44542112798441774127815972010236383,2221506863867792269269239825649769678379488,26773880087272767395863820668869089,36348603708474949585266953704741346,388070205934956382462777829,25962445012733657300747364502116838,33103021952493062383989320865028584,26611551472500956498200064340236777,5279133646005376947520297605612,122050105807928846778535973530233553192811432614382,281815159450642974103518793608595773935,690847744849045183872830034514156709099567057278565883647449478882307748390598359217965583030091843069465599810836976,2510156700711238957638960281565734357211633,180786691213895330479694563797010487794,271180036964461581656322210144965106165,1481023850745346749501718801246537436633591,99063208440,1287211729547928504647561370788031010606035902150220281,2308595886605814757216916190020372488526330,2703749302401941072917420939772,13463060212789432521674420614228582073061701765996546890239]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10749426986558263308340084986322003254368159157493443723941623281628001221996240458047493638050840788656250533835642113169640033381733538833463899634541839930541777248226097648477512785756642995363515372743360939435494718504487741320611166894485524453138607454476102087243683243259949812134049527705591630739535911268302057264037666138556190785104285811623492977807199309110157404187415303533177831525782962362233607660873739401184928879072631102148961849687548348576575233336699873445153944770231858091533709016301361409940165092597742076925006510990903420960386876861133730810671645576835313931487309765611555848228531266257173235836226291101763987932186827623717060423516059365989645969064872228836175960925598551770746706666384980035033873101116183736651760561886271558535190045704368695870889022778726030374024549706677195524489936002757146489738106431093903747438807843091671409873531984367472471775882380837590427432912510540530365376794039884970720528638794795110928813753302267744161998171576559662816886607714875840535047255887697123912977058572612597836653166208892798015920810177866175087988166052708238162102200694177223107532326541429046791680821303440374518899537031121549930855574853217757563136496436408148102187262984691352702370204343206590368866769997332504997674984298965870562364515290563081710479190267769685880405921851064724594146592554222061360741041624990196479969736530367614333837218853610391674916089672890205895868645805704857739622152534702391444703857068075428661008217983419241184239015961693419314200334026599953156181114617894984861514183805021782018334575456988124960156111381346095571899921588381931099472477821084402324075700667960770550003730291013524258816255508238739153296625458558744921345188618400473353044934652136108053577512368073711586889978862003043958322892699441463622762200230142691834933799352021198667211036982627769675448930752243342255219435300474151795530554605475930368178855233541265550358681812817821447173924136141482375311195342961553829987356780822701371093293602733086570791471201159939242972263982618231979047984550302293233173321378579411791251959138389927644597729648504271827926946641470660936268455081533867270048833935917114028277012818208580070489535839525651914961641615050820324021079663767276468117342161534824035103929281107409530239371455111680434153179825016436768798525768260258737943653436671647601605567051339039553467431181569563085650343922611235274314080286486627983265919841036961317059733186908657280012284758719097385666720528434057508477724206179989311520873381225786427867585749903821060778319110501412807813120799198323566965192610933940585969053370615826397115561896780775028692555216213863982045804021495014149219231536214441999798833531619241550282554254370927698109802407284817924368328390704263294774860794240535340897623419874613079224467815751412026943469544239296241147828877675101544863064565410204019450772644575274675016152173496875789063778872950827602259472345976900362993296338921181797011564508933792247818525411612689756676906386504125506268216774180841884351803034168416338961641874010039988578738249675131460927376553601132998539370910639772421591157702746848810215966543781890444438940987499405642768644301929249377670970660283563233910732310376188298331305898794115454281765452683066951181224041821184761102774745036086092166495850173790801356201862511699649075606357749537024120574600281179717460333450713991889019566626292401698927381556319269237808650885149850120630594227259908235089141726424451019441237937702909238728088280240941715349762230651952533581849198587384751960422196848073344954196295068334949140412186000715895266459145577744508795008103611006980059146224898214594424)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [23059569502703561583224357057891538744301951496,69726994941171829598073261837944658321859978352182143518636895658986294713097626751810981398573062665,44708025664206230949407226844134236518753480001118630561599692318693774813856615543431320382142721283621820245576995915799052,244591987919657472651088220817162934807,8511596062154764355209123821714727567909666371813850946601572750724471692063719238014911996074520,492563410275784838531349143979268144930263969519951909470354119169329809038401202870254216303908167893945629775338009,69726994941171829598102895566532439602560644763622019973053870933540517481463299055895345082296015386,218001829662727834747757170540064905755,1379964465623246016439138519183670572194137420840671777,69726994941171829598162195590233100162433352393871644176826485354746243644037047311117522117471607330,69726994941171829598147368777375648808832179355497060488148065235957722511461482556038309784970172963,69726994941175808366200909185230933448052450402125541765593131573928331321126667671919218991447513636,4595523601084369933855957096997,8511596062154764355209123821714727567106001190255124975056721836134415151227114542515876077345318,8511596062154764355209123821741690807192869698279592547168919588440281404480194071438535138843175,69145772936282286317764843645542736445912433215410067523981637374671372414900649666941400705216322119871250930216,8511596062155371476332126706552077583458560501246639570589279645578646144836359287865904694663721,8511596062155371520796288973681496626109818744582796186244953757184622735988071546904546476399146,36672854840489556052283616873847339,69726994941172824426782455892469616504468335833381124748155433666218913277838390955215791836637534764,69446386386877336670549295532351094034268909322037932917816924279749655941199398565291108574216214622246656907821,69145772936282286317764843645117777625738054981146435231863992613843345918857994146667566740585936807482611571246,90779416674557149625814051549203001389721628514519871197817119241832387104777911324867858080053959215,8440646110386021242355888978672511447604859590583440299832057246250462175032368711898179594790421492949686832,60127369418430766422283830554833512152452260123172249318531338553247801506193593378532274583947365038727345838641,2582563900555343344684860054662415617977771242476654754241558958261238936161510764922229165740376210295314627495410637362,7339766774710786916782694159525575213922327631407640693057913979151771477283409698662656554581215045440608819,571203542558116296207870524421041049308726737345325092391057066273569371147455032527801071929534701476404,4720989580846064529452647087733449419291583670371473011948753020946060528978731420011531480912464621839107424374145260085,334955385490206921682232877648345736164288858802154127490538601321933783065174328663437768037081919014407045317237302,8477342088241862386541661323713995910941684431423734629026383324407692980936291266881445614328041505133009463,69145772936282286317764843645542729029790967844174363754958706896363024124999600534743400740581371363060026022456,69446386386877337037684292034581621051712842989498664202462562894098153372174889995298802625620644865124522367545,2069082299643335183399969983785124686076474,492563410275784838531349139905196192261291796983060532652803123217190196688477235797143945026173489039077727426157115,69446386386877337037684292033670928297763626544595326964339961076389970095329433722138187519000496679976505023037,312775743064150272094412374692573233888697404319074623871067513326295483153732257486238100223054761831934527127145352658549840448,12176773166748799625150492976980727700895406659,281815159004974887521045105129060309573,180786691213895330036846605238414875215,1481004571746467187767210688394810408147546,12947480185720137138603302991204687833554586469442569706075,1287211729280270560274804496209987176329378737536899680,281811021304280432974074240026029595233,676029001627746632363523444815921427863117955270309878492866930190417157982970990564176650648462686619796243069639266,38097072586673880157425539335577590319826444815097489425563107320791231024005201596663678104353651154177880251877067403139716,690804753951394562068128084853475283040022857496734420993347540217009303647282444543457000494044529985098728566004357,26936278024267008336379222115621510,85177524867992925080116921078228803872552133784470001495317130,1032592053138908911403637735638458549830332358426639764303940301044024941107983465893144799140505343597210,1595471651057511637145781069908116348316134054427728539,36348603640773775629360802011060892,6092103527612188014466406074704453528654828511795786093803527713619641537017716147482917111702117398203177630,350924061353539424318362089001740212896,61332593776098611556987215246620428444371812983018939664918311222834622422314253353236832856546702923557511469730,5159888844695209639769773316772,1287202231928277182200142455520274339261030427176409769,2814859607345034342104000622520375800076970,850780496270947030184113091622970377538553910440664842034571483820,29856974723798420806612965607774894,29856974723799896546138862640339631,4437085405367838472092169280177,29856974723800044570458016686971570,343619555180926900069804938295100512947,354253297730329453048529564755265067700,3941850151993125098955074542263,69296079661579811510850580656494678657949603207700377066244532022705903596174498336388837751666632461217737841343,354247131343001714000621606652441074369,94768634562,271177440786321753299694849295800605379,4565831178013690097371721865927,26773998929515800940641452321512136,271180036964486970131641859677476362953,126048834611683216906320659913351408854655303683342885308002953691044909661548424132469876883269458688,354250944336951443714418017990562978561,126048834611683216723884191274817131130432695007781557884546255589637106196411484938503023620308179738,126048834611683216906320649961474645906044297876375933201996717381619537859202119528227075262983019294,2510043709840364542216899950389750804781862,6214689005966875925921353368376462070275400458728755908186639197805360,3416561413198733652235502067025328678093287509772591230690697655752271731515759430,11304384581130145669317721457467174316171504675272842648425,69296079661579811243668846542943760202976247716128251715549875497532315887008496460464960522627669592389154085772,126048868002777936963296529128716357154845878997081843378896781713320171465261187029839032024203107247,107066489577455947733575308234805715739897082639289666769099721,27987855908919181846547261257194019847433619165714682515482880150976028806760672369615,11304231916320856940659608360660447932796538105084132826069,15386820631308986475813313522049378222898070927473065876633103609859179349040186943979408440007644,6214636328727086144539418895456391758269296952136209233146948576451572,1191631698642009846993392314251607909573181994955891392756577359921378802920170476976816403192455316642815]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 203511951193699131062356921546132214283415763191749071428779855228076775181805651865647129480528954595676249876422213736467605393761670408796292199994468931247647779097132852665660064779477678431144441691910478536420271998193793642610486350613526072238597555629421497418262277917281124128506136100653595205101147694573527369032941226766356491535246316602932378461677322293059863638122497843074979899818333970087756226959536213133333127049129820053185403669490261306689930104735774902923273545117335567547875599956315210779107639999220223381554306131090536469944801184910445951312430725624919979607722387963309804374793709565055304949077372295860417610860113485644981622367746119740495294519306618656671075197900583851425645281788924983343022257426234676060145034869812747843624578782256995812621728985309404529678486810496210711265806825724048626340434524481944662408207458036197068335622022565923014651205994757589527269738499896841345828465389776308061444620287965952954797154598033508060072323299527345229020260684448347992784351693524895007227249338786603766035194614842156014430377306926025218605172246150908059307495202169335088975495744228289100425924708224546537347608740999652684433126323663128003803985748325957502844016621164346565188797017054775213402004692982727486516048364234256783733936363003190202460133450176354238410961927547126948223950511834258827759374207636332349809281977258631341441747764128913418822440019048871953376632486908418036189635883074076474485483208431615281599890456339076481122768049946243522414009838120502590791694301450111191472146635202401182617557092631159610361299469073705016119519899674535063209427696635477961828942546879504391313053681422711756056607340204834085906569300887225913907747429896979677686662301363697353196170025460446270264386098463757964030608846928839760952531856453155951487427331862206790408791338633881884911898423856131102280462206278778696263932091459673067645721407927323734843968595301884844763196611768261160432040968371803145298740678819635090438180449626041395463816781967584631184098451779227727241341412466360601450743633298690914183754247537133824659947286289597907577540764839012485345789706725297471938468837264546606217068023532460272222564662610088511874352032410257872339072872563475676487742702367505036582518433448865528693646948721056676119161650600583656534106681757130177701931009143127033314993498243309392769187311736549690173490589708001151893146678159872219108681737621293010795679350196346519025903685657661582449281441158485991926372699116890612030657351263755336703725643047770921418393707199125286780865186760671994446653690157389818906331438020883089322083906172457961880748243246961930593173410584192089170683478352026345747667116864799816283189051131475893871440967465105350069591545199561552412439508135988707476633997779073201557594303131278601871936333356421079095731640667960181028824600339281766842372124103703452548899092131097668956768893149505364010543525640643989606095997409128085182751590802912801183603719407890473578659068614085316400573190599933896429477)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [26611551472501989533882590584609858,334986145461866095072833575474259827780,25962722369331634455210688206871621,63583037897035274680561250465257263905984865672313,334986145461851585602031137876040490148,126048834611683216906320649961474645906044297876378928184673146983906498441070372991180703200396287216,10142324025361441522929803233074419,102284041460,126048834611683216906320649961474726789176915380984983260303888370005561525071634547159089030759554505,126048834611683216906320649961474645906041485612198837796181924934828161634664704405638624299402239483,38332820853850018399375898160194097153800644491468974788948191430789585266984440900839132613286417072392845237757,2351396536292164452455340036159975819379197394509153208721289030188267969226233943015376535277165371721692842405859385052143181471231]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31456349171520545374866573777707396913585505490422276669162030825570752081599608709521335857149197370674654698444350034673156509860978201438437742586494656435543187439367428391101047902592270657423123282319626581449019104552979215454958336449219998471871700743263828451846712613036318653256266548054034757602888572225714190356801185621817496402574569459215982823607273122053595951746711463313992891304933859128052041288687802711877006255132198492464539159235726330592336397653066388144623828427838116139363024248356602280672897821682976104901345167618078607209779211975555357524664778108651598265961443179937582813200764665444141582196628597650045839758893914634737283288204412237615079725536918645304175564482851049706857123609049209947209360314585729152880459484122341910758984300363508314531531453566027674771023698934464876486192458596399647531691343782020234619913147374670452337463866705911241528911290133162455962079663919650766808653071692939991164318909939359012006201290755119064574491124260766856082420841868928144022807199356116842576006531006725835599639033326359362922787272239917135834039180794203011682141570073825250635924587810221037734747918417192019230720336738069022494722011919521424416640679159447926247071041680986806316971443790890322375024815657357054514280449676447427220927820085392421577756998796407427123547792163292910029128058446465206508656136899091957478748362700253464921417954437070721343054268069134815257992045801471146604741355289370576386154838182943542604713200718056773845853208141274629796318694070930756866681266658834911879026425129109597777628951467732272694821895154938106198092807973068289606933779492813586740753849269176431682463589738366237606810174828364096344711425951249938159838887495631060659095780645620849908109074348047228839721515958396124247699956002318530359264281244102605368008172888776460407568314515252006183106973782419352417503171988830826676800066694546168451577360903436856331456503652861546094258224898201367114506211897855197261772595732359342497351319918107273930423131037087100553072742835755492262674142110012161943685656014171678610094240335563156007605544534378378094556267940764705508092747974495247006965336615099916256684686017960372354507588378557629210285493091821391015348634349286254941323987046713037590387952729222992998928764126649778908638313134886311033435961886222076200359929845297266512454930337924282276589059292936755385365304257667409977364045552192204999058925467157478897057166052831185947934741797786241430888743010091147700110133077850306358355626323720972665017229500149957863676533369374678793543472253952834262550784412534126819108305988791260198539405849153774794941881119483070035690148976530960824808529333017771028626161021742085041500049746450200036426108111568)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [43243523518530599723453031593025046,30912175009865967177052306467855895,33103358707245695955364507380620825,1922051727291380289608230757603231918038569,18056804426210124019483545691812887339943738206023512193166437932799332616096470473356636227477038,666178500078648013380806262832157698326982429835166608039521351331410714360221817463493651128845445257398015387344432,3644646608061215570974169538098,38332820853850838618397698753405385094506590503673885180217952939006481087551866383846070499213323372260040482355,38332820853850838618397704721648516893400887698477304700855687275632357593720863435625099195665591114778305207860,38332820853850838618397701240385862024894392610801567673109806572439302012286841352377260943549112027044676476469,38332820853850838618397704721587764026356566535592028865009208973643166724326372469609388906148991317223860706871,446097317110909466358947393,676029001627746636464818863702148303502057390924178469209198785546659755139281698716865745654804889940532996455112259,289791906470760073696248072816679329348,5498034083021036387711646173150931098560307150227948972522327887475690475288498539336937905001992663161289344517541043782,34400878286054996354726196572102216,690804753951394563435259957059408424308127684986952599917102790391608884531620022473924280086505803635208054009601616,44715231907040337174098,14185327923603474495175136810365356778812440900528475138794094724305465745251899286691823638126167,1353055303008051119527581020855715185626376378377838171,6794604338826525101395545405312948998102090002070530742274964510219873,571203542558091852273659990765776883245997092754539845404913766793239626396654113912460434837656679063142,18824324433768419273541641257098855,45600675622578395651691,446104105512724192085253741,16714508108865358656111707921325679,850780496270947030184693009000118460968403774504092543313112047224,204715715834722140449933565816050687609,26611551468874179039356176816119418,1554937142465034934378443807351534617989263672564074593079959933413635069675080585761406482864525785894377630698830614293198892341099630329699968,289791500822561956476607513468725763713,22068687843956943137421666868928131,27098418441924980053435779555827335,5620457525548188950950143414262557164762898056,47371563053654512606858,3773350051625434138254670110348,311059554472671179879322269065293733518,350926332983410195683655685715863608976,81323718504470182563112758513979564435158170052068495756283920344421801868782909304851065734300882162134397591185,114098478742,33103031856012343595293778450751127,4437085405367838472087873822363,14767376979867085314798589668499101,33103031852386599208192030580416159,3773490297352181487535102893729,29938936276057447151195979118976674,36348613544294532688310568200707747,287035709996602106764258538849055959921313593246126771544941026954741346590878760699714718934504436128686703383160233602968559268,34401432907372293261343948778249894,343615416985061271416071563395457949351,17201523623840541539299230637104816,212686621748657982367621637866387250866,1285033838635283183003101181569273394372275,223313615651038524151454895573164691246587413939682192930306443026210096706264101797600951,36348613619248819002176310619414201,4679299420635688115395207883701902342642037759344540721397200852128534659177485905096843680583051115973680826,180786690877116401986188172019386982076,127616029919377287749315835185279180477,2703769857682865580741826780863,16458891953818143569227199245740157480716050113,16713943590071195630857140886216386,25111423198109535113332885581654124277511383157483258131881673,3268295909090913988742438035146,330047521977629370054975179,34400759436557670040780546606636749,3169277632975053034082530238158,2009142084206316353665429595411869469875919,3644649027684030463883810873040,10073617124970952174920573479235153855547573168706753193947095337476973567416021189783894089242714299246419665,3288099322646693184499247095506,29856974723800044570442618154557139,16458891953818143886143477998843836195359792852,14318020414761881342623731065165554527955427029,676029001627746633730788828445253311356858445949179674466152124434220591285856673217063242560032924449298117419966166,1486422505706640579242003248976725815697111,169496772654139063991693975364025589464,141578684861917544822378289598755249881,1219691643706588112381437673259745670078170,2069082299643335183399969785582756052770523,9266307852980881365955956386239280042477306930376063672682699076793163214756852693347543767760782938005937884,134472423808343525672186717381100619281996276276958,4277165383049877088729419393078326581736111540289622121228889032523950138552036563687569063812842900324481668468038541023,203420686194647058465239605647291857642569167907788284232687883950483716825762766776278752,82523071487762040250324135378219323654479814479639706977333479477998406159874227224535272012221159480765483949793,14604483842678171126063670352781028,348930787247542048227791371861170953957,426761587546799704031469287,26692918825629793562404495581159146,980554908393378670689491459822,21294430418506025786934206514259845263562551551954648928952047,3496198979155406643385023733491,11374643307681167020338084883143624603819319033,154207648707907483289269317788803276539,341258444614200913996833975057638725687079334980984572,140913745681813451726148126357649235712,8762912169371864912962428359253762,15578158362828677809764843578236675,44217762622761249341396332803432196,1069699889406013868998261841671,138253991962742876746082888319190015753,343612495882255743783493773517729799947,20689969393986467130371974276325133,3054544020875793925599562040115575592853263,26936278010966315509361283783073552,18823977806930198898093036393471762,364888988044835015278616128166884974355,121319354994709242418313499966502631743266939313940,22392612131991309025996220290670357,523346227616718024595456152408857791069148511146843048834870863821494058594485728086439345738885938856349703396761370,1053711998972627876073664464152440909164230584576646939,5278710532890371555178615775004,38332820853850565212057103363895352515584558849313434069646147701015261837356133113232853647985591620099033374494,15578673360393458889242213577301793,36429148956981105958248067685850915,38332820853848651367672917730652548836355644719504672293294591997842259660365829725301476515721273013042604515108,271177440786321753299694869087009906469,2572472061417549915460655081020218086427971897319878723182112800852435720878986801699329406115759630319531572922161405735,25962752021862662169265993107382059,36348603708474949819454132448698156,30831689114788491990253233103576877,4040897443360881755720910544687,285804709201811064316636008327815831344,671103750853197322461988564803403476137482987861501697659373393514886442761533839237749867366602072164695414570852145,2351396536292164458611903944700586390914683650015290566357924199309083215368488267767617665748825297151495277268313571963727637487419,25962722369331634527283676212895561,334986226650931676194563805780498980682,233962301535226727747097546726480322379,8511596062154764355209123932385321802608468093037869213658874542864625777793762903002503857676193,289791906777763158809924318839562706851,5122598870948824552263256196400397639399438817967044063767555192725414,36348613611995264138558119378984874,82523071487762040216949337941348004761421552088838335715950011299347431970208377183447563822390599101721207742379,2595524823203816464681792728220079766900055634112284392166716918006515590220694531643934184650892727365164959540231433957643632353198,5538029581334500412321984059980921676942259974048892060232867409687346196723710136448422944871247135008896755377788526512,30830530399282434243902862874025906,278644593320595867425281739901218278747926050733860478624069801983688388485044,32373003811553373743090384714702773,4680641926500956573780294381963751630152661799262906533800438471071716274833151533064698868472051978273744324117210963905,82372764762464514756852997234706242639486060636074280299142048447944532529053670701389577194574079907743859318723,3763492480381030438511077400518,149835186243698471401739014958583846014697516872022911232394036081623851157455612491795916240965443527,233962301564951795799818077683256172489,314022468434719190563349415593863185477893250180339230667058070080274300588908125324709154793233296148919200998596554,233962301564917944548541147577282633675,3248480404210452950499029426125,281815158975264327168581900465689862094,334986226650931677818183599426451021775,4437086614293820216304707608530,233962301564951795799691952692352557011,314022468434759510344411725401221368988726203851077901580338089948527608298490883045032936333065267837878847383117780,180786690857339584946068513693184008149,233962301535207383605547890398465105878,1287211732447025380456542379216689491182803934688583640,18290428008263973641301127287330454886350587860495034716505207398777755207603829991217888705486809,297767842768886324823052407042049744859,13070103765463135331502226614322835946057890073998031691741,25962603507745049944881226211434471,287048352732355339794367994966551685154157234987521866826422584180189292515611920715960704797914747171791224072887961600850501608,2572472061417549899781895073094392859544782807784320695281799369739366405517577264265222056952369243134083174375444553705,36348613611995264102502930590769130,289791906777793382988576456890967007211,13551206772314454314460495796724489288998025432333242242385161850640387335380944857247868573032428,289791906708468739755433353964437282801,40891804034950016671849786357063667,4519459423361561677178187837444408954580285763798091847246504776599173953916485770098223462567482608590165874660654292983,220665883688493256400344882080453664760,200727545634010967032489831789606674426,121319354978374359577964099074269142554329829449724,180786691055414826935007816193742938110,281816538654496022417107622021683224575]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 31852537132598006544988279127686392109527313562236888370732486711430404980602433752148078973489985705467374053992589234367153183378065593339044346533642940127480049537025427640507568255377078737796135988361755983616536903823887404014714993291072957580681721454536015175804999831841606064921679199752595733322964196996460067948376129465874417302749523915048983486145831559843485767811876266448254637878394231754601136894538722973570713571612488461086807119424028853188583083032553922523602348593881241838371259261506281985065307074598139499901948334750179923339094246483741519989443702052318795517026809208500028158594208664425778352930783015702378108959968869347309220076712298321939118211135548262238745123192330980447827404842608299204104859668248577732720795564098672610353910564561019653866912621705383350583733815240771288828817186585945091812606174027879589615309840917206438473309159452779638545904010205803025174498029927391118972595643794994916472569993906387943757263553802697609649752444252310030484175164528353011318246868789359289981714399850288400661263807482762476396323414935126731157741973641197949445124157478978724422928788462806375852048950698082304539200053685763288229956131979474264042236082097166369796738096704463123768117258572681492098688754690262599720430191433526061776096764296953043243018744671675414425681863760180153550374546043885363462843947875107762552471905621357689503467590921373428053990983261245745668111481456512896671171146579662258369811692422152903359512319372839043795993646407445237441159322735157052684896835928359332332920593758755708748149285519015284692810878998845664685377288485239406088086248050216892210514485303608725590490211607877497615425214510164131249648051118358126630957235130310828268276135218536549743164256961478054365274472718329387915988472068859977865026522999031066163651385166816926080196070877323484525407566319313110686686758311299152206112671799854083879739923746053724359420372671958936670108230737885011432982766787372991142311506353074235906652959215112871220693838048692255917289658376779077773544688252483332321267688310899710005509643575635844005203410352294194400738868304291607946068956744392843711824777558297547505983355564479989876482301144935519694989650061312655345228031948950846884071992894068014827991372685391457065897608944767798851618495420500674842463844611710786564933817811421064741412475187912859078719763304737994277533813389893029898527045631315583175140761836817328631237193687021584294209744125782749011614000217361376755249166826613921226378408789118542376084006764104437646974129278103226218551639657878859441147565924864736216887825185996280044230606206328037920910244388678792663111567144127136446065571619547865664319501755282848834722308898526320130769290306288359940371692930884048625263366552004442525321130415530338926018552953224700657940052490561348903671287983675516058167949623804558904545257691281627500998051063912622537915204721851227221920331928714824903855448223488217742370832963650776305027899832455708244073737948749448263976448800307987060290704322329237968434795040990651320418989622832380037649954532122240269906564893300996543963839924187281763023432858118743466678566370381730941856426091306070619692749559153906077763913059494270286749775522453930786161990069886230505886650304434646189627236731217709422327492333706057244085136947597865654077113071386665803458300899310277312118539298297430678093720652201933711835147058646146230964795742319812875960176298103035550950242354595016198953701198930592384153853384982416484014983289634249967447699894303700188555340750769172746077444)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [38332820853849198080188974487374724575517519271617335378411113464802213801809105235069469133682510088334693474304,334986226650931676047007867593627017218,22068687892321207279888501615796228,334986145461851585454096897308658245637,341203379817681924655775461092708856708962774332478164041557262414575698109024226065366346798750979992565654626713939000359493640,297767842768886324823052404841415876617,36348613544294089822331009730650123,12677728045820416276937107407928364989252838242271516499982,26936258217225494326579274665304080,343615579333458902830439810956124037137,1633829685685196925566947718448064847329188830493713084239639117164263992421510792102063218707,85080734054259977307366579462151872535,1922029796976808777469407530100312333361180,265862394705648344612942549387177664542,30830530399281401442425111318011937,680979654312267665261624357784074447074187507878996715903805096896876360592191705517300528951982304569257859288768546,252563705030939839641123597313348870179,2314078288610383233451264711432899564838949,90988825629423440748023746096770632027795907944488,29856974723799896870402433857527849,10055269136043031586529906463858133938796738367204776875650617601471870152684047031350269748035081761624006698,10985832063390853475886201423884777994707982682161387348012,13560215024860265596188939523917749492646130808865761534001,7798466497908801206874685308796517688503374283554529463062861846073582812793940573652671369878712117366988852,180786690887019920381739585985157636149,3268310416200443119517873315895,26936278010965872715445920715907128,271180037251692686023308927341597302841,45369081632996479548359142152100180551368901685933296718526833411095467294768873045852229052002992961779527471151548156977210,30181414054132545665014438540484667,30831689114788491792050864470270012,204715715280074227375363577874783805501,353595011656118440685056017081438380094,204715716399240931513455381263373738048,289791906470745565996116862691509182531,5278725039999900685954051055684,26936278010965872715395334322430021,2221528797427796945896215346076442461741127,26611551483382321892399853842047051,265859879706664532434231938141869580365,26936109651122743585088175274860622,993848156205877428237341806108847068824440280237318227,29858074029062777567179831458046172,29856945013239396743133605307785437,233962301535226727746971428355734249697,29856945013238511299404872841339106,233962301564951798161055375507745415396,271180036964453118732862966391112769766,233962301564951798161055375509894242536,25962752060549764136460023461880041,522114914923080699307690316629673324133453032651335406686823453683276288946758102420257183968321447181132647136076010,163707095806951560260609619291902027224344964636909,32373003811553373743090387130622190,3169277632975053031883506983152,25962603507745049926866827702444320,233962301535207383162880075824964313441,3169263123504034410500541161826,8511596062154764355209123821714727567708553899035275615758097522436617054500099157612502200721782,29856945013238510939116907483537783,271180036964486971459933571157525799288,2003666992550641086477705107862196843880826,289791906470754029510015992413751484795,4446917597287732660918953353596,60127369418430766422283818121388336657345773431485039923671618879435625154244687190209368260391555428623398838655,74125583746306014296586458856075011195848450563143961476702609,134831242885678234066250264449675252565867868823958,122767958524508698837340260226188772721949934694183146476375614669037608315157153849976194431121990050,454392716773027686794453717951906065510939532342844012301087105654507290574737555623162507440552179970247455143993767,696973396706201218338368154097691173233065,2009122807885328992732187135475976660689329,20027555616769598372562069882227368344085373367,333831620459083498723346977964066371721023693955559784296185242634492634800573,1829385139413307589848718504558404625416588727159210254032925011386883852929451310880821191102,5376877839217897913441875614902598081575543902856988274577179696261685365872254874087740886121722275889403127720270995909,1005715116232775262369889686857227633953329566076459388118838202158150333594837097742888765658366061158858,2444801213502734706731230295679453736903117,4529478592955140046262996439127383369862217153399035994577017644893489261319856775523692217418922604545509583642467344865,1625061617364806479139546138038096571417167178533123239672170549900117337592378680746514658036369392227969798753306604894622185675288241875558903,1368962444986372875772955827500359236885418404645753179422135611359402291476515648130378731341026019781382131853047115531982078915714491319689727]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3710092490003611648019450851736263451992326797156587958790542315751831249106453634032326440384238216210815819162349810085146437935657144004262305506439683568614604599547736094686920318591172792772521161003330532513887067365223982727687192002094805585006789423677923003296066527020843287558930660952942589637593751205878990822832055391163278506271067370988544123050308173515028902421249765730834170915056704628584635601445657080429180239607752067193618399999563437048027168963215748978035993977900207900096443931499615166786371670094332448334922300363303759206103676287983045448974774480152034319510953410857910794637331934106685857998044272341431259883461772155011412867114528779951570697481803717277158910387320705321631512110889992157353808470100723820999485152013376131239947819861280938486220359314850095644192460268274025970356746334397113012636566254779518607342884585069351387903675008498652099646106954191538196585165857053446422500231018655889193502551679383205059953742892580156516493331015053406754761131452170497468346825511037519625461497591393055622275007210227734342295492777078323941118591135023436534586447119933373435090341626815111643902157894773761509679321503272021485290577862111821899718923242618770711356702992413508193032903458996018957570814759926814509706640912383325682272510549429326972035591545569449938873702341706482742917807454701786621883281279161413544299507315980724342982965597106703296773616069483119470744326559255733723883422364397210107911625797564782760441196822806064434443964599155977726068297872485267881813701348058171388694231984192005082733511699876714930002536288041377935280056025860355302683188827772118054975704458146432560365052345814732176587657061393373397660354721234924317189734463866836882596157321882394575416372530063068897387140639628583377799595627250456215257678747800623544119792347196895064628649655651352593022987442132653060297384578512699634534569593785958106757809656397784695709430771456893444653226137420684033800939598276281401875187244550636717784426822370286803803508207619507476988868281820436078218877744083955045512654863698501994037744132499651029196194429626103091075470794418411492187197590596104682063311798803390142331946729269865906310540012510964407641405302607338800520554147603103143630827660042293611346451555708159677333259510424196315735806727766946987478817327888453356681341830526141631569350846937168063612584006119879121475995716453475866183861994517688446766546594337194064359366647894938670529655772117178429663017637962817210741781652692230538998916128213401239814828825103936852711553202806599585930336211292166136560546092973330804548489961649773408758986604354423364905376646129535628476116555319922694020563521157581086946355940253311881739411606949834335127210080824067366677467757599481502635724227542474370926280487319373908392348097105392528881416364871449629292149200029269604895224136172103479656716902852961749120024072906062899759334045484791057727095223918725963511515228637692046360639064635062932462214867804191517757913000504965377211004859047769018240624062)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2955969862095674178162055137432784362642800465060566606122817485827676098790024844356874227163025994523403227739078684738486781714967,552897732264013886192283316700450552411253947881329199177560131994919263190087192463793615301118896792252092453593633,40891863459698679865002054337176098,1595389806252153703421801825166832420255186735115379240,502436608213799825874839389523468322830245407662396619373167412402247963237021617943277207968950453418344023024837164,26611551472500956390102677898502708,571203542558067396898829087365954875810790688004532342540488002241756630973258064054712930470645519721013,199442100303368765327996547662117290921765518701409502493164172135338440849662499772015158,8511596062154764355209123821714727567708553899035275615758097522436696316513274475129633387946551,1069691426925276478632840241721,40888108580347524619413193072307829121617623618071975962996684725694268366075028559944493622043086556373582979642,60127369418430766422283830554833512152452260123172246506242635540684548955324970696931254742180537045891449725499,7339766774710786916782694159525575213922327631404828404354901415899220608660728097642814787753222209544495676,4991224191936953688893212044959451797072463820565426753295493740929476116911801141081475509741345872369787453,40888108580347524619413193072307829121617623618071975962996684725694268360633171416900264007516247741300090184254,3763492480380742175149576856127,609280296867303917101222173456964330697322243721365570470641325797055189727914241955897965893093528019520,6770979117945249181903209059713871263130598252160012905315862680293728268756465550220262002305356648128029249,334955385490206921682232877648345736164291572679245627088868841272887446454886635957313012855432279434052365122118210,492563410275784838531349143979268144930263969519951901242831332563299598263555291414433409581851452945464942420664899,492563410275784838531349143979268144930259446170461905774980229604914840216311350608516916593542318719742788296090180,334955385490206921682232877648345736164291572679245627088868841272887446454886635957313012849386322098348318122943045,334955385490206921682232877648345736164291572679245627088868841272887446454886635957313012855432279434056764242371142,492563410275784838531349038050413253896976575950806341706470105655829795623280442844677699666113651127298404657504839,40888108580347524619413193072307829121617623618071975962996684725694268349741475191177889893337154516376147305032,60127369418430766422283831052156733737232977113415351136943226598261327750843609814694351846539407842516708467273,40888108580347524619413193072307829121617623618071975962996684725694268366075028722253297724234422071582640939594,492563410275784838531349143991701590090934069529311753640399235554957047068849494410859401245851015402484460073099851,40888108580347524619413193072307829121617623618071975962996684725694268360630510932647920723427236162447060607564,60127369418430766422283830554833497327446334958033102990122386497805176953495892374230374953379910829983332934221,40888108580347524619413193072307829121617623618071975962996684725694268349741475191177889893337154516376147305038,4991224191936953688893212044959451797072463820565426753295493740929476114251073470102716136596237575969153615,40888108580347524619413193072307829121617623618071975962996684725694268327946788114852074265733832935763112731217,334955385490206921682232877648345736164291572679245627088868841272887446410285145560251766572360843014869625010758226,3307908781126934531351048036947,1388506263144673708536330715349041385054804,40888108580347524619413193072307829121617623618071975962996684725694268349741475191177889893337154531771994448469,40888108580347524619413193072307829121617623618071975962996684725694268349741475191177889893337154516375878869590,334955385490206921682232877648345736164291572679245627088868841272887446454886635957313012855432279434052364853682775,40888108580347524619413193072307829121617623618071975962996684725694268349741475191177889893337154516377757917785,523346227616718025415942144069938788376152615834362883849131238010426895849503454416398860781534029624196090877289050,7339766774710786916782692641771037189617403983335576162557570663993606586211509666773604523973578543532712539,28559851261624356414445013590614620,28559851261624356414445015739441757,454392716773027686794453717951906065510939532342844012301087105654507290574737570909527897409602254413149774926684766,285804709201811064169026026941120455264,38332820853852479290089321948391280394131616681039781501636241012953740237379905286715930891132825474935803716193,33103031852387927499872723498967650,38332820853847557441815114208235252133531890891154691243537362068153686868449766591159091148916537619092730913382,204452714711857728598320936795920843446819447327351642597619314306914335718175570588506574041812435875508114966622274029837460072,41657524977319447509379147341180510025884494832233,128626952999588363778523494159233509417262179033706,1341043953006007098719740008198173119256661470361363052,492563410275784838531349038049915930727267556058835083489950407883585958658767801839020048238941918870343138974737006,7798466497908801206878664380369848567568315212568268455178659785518696159181592415331661976494725780310434415,202062949908675726800168962988468840943232236397168,35040001425340154973859959682388299746529676817259523717069555979858209789469903449241066587698258498304190239859341594305137,21294430418506025786934206514259845258726553107556761010807410,34014232583082358616608751840467900200392389016911309017167114818950374003,671146738650028855921698300907576801065180859351623191883970826440293331120051028176088810956521216708646207072871033,374358559249918786893809495066575354923693989530002922332641617802098939792423463080908772723026608814883264245963890356897555077,1921986594145951935965295767297415696196234,2009098880077712182611919666799948358328973,218668147472155055475162881373266616977,1486422505706709907511571975740275187360404,334955385490206921682232922467614217461220930338721925645136710838286345418689152877895078315949176977637153022517910,2562185094743162564909417223176322243988925445101456433866945720569317395442734098642456287485480419091005182681182311166906390913695,14986323062073815798310779610922238379715032902466194793677101127559565813573131551476356692943530,233962301564951795799655930492403622571,689573441257757239241052730014225876560811390303908063060836880288557158453682058428315569534774790964018505943458478,334986145461866095073103765063622992559,6770979117945249181903209059713871263130598252160012905315862680293728270750307365634270154656384043668578998,2308641084900911383697794528023898035069623,3560994518424211023366669909211826246520010036900751679218589359860538883804226252303089933086909392002150011027914334977,80121723401813177964715296252110571884744523508205835142391617540444215623620970161086405253833813011902429766409,8239071324428453242827383392557489637561782697002370202402960846044035918997118262418923795184951654709568307,122771729892916280669381967076025721823016679583656149963044047782056913862768384291928315491818513230,8238963816680828708227763433946535399859284989907881098134267108690729832091182666954124878194871308357051256,122767958524508699019761896620798213858011731441333103080544025257588978023233324685404100946707981283,1005715116232775262369889457117578967924837041686325326087517846975820777665419121788824512173484258993145,2444801215206665121216706537192919761986555,25123853552893314763053552585790929938324415544496251886507918848365547562339336079879972672643991103996355659928878512850388892581471231]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13304734085191448381643938893451241467576089164975693721362030529492337759006404496813622227956470745187667497821010520685384210973074781303500590637451749392190973045144612072820459221513281355542066759795669181596858677590472865436365528474529940486551525343632616668572104387002152517687718636271966798133530070332311767810346480203526201710805156641382671270879397180479201098271101633893245452436031711412419222310242189826968686573570108947751611705721036117615491610734381651988458118597032612636460974918590437821356468130628586910841701719590484066096572358303211929113334719592980439973736036047432101498718818776222619571670033850970847117101698572261993867645775789208049574176624480333059407348480465485365157126848976459979865016825395460477960776568444668418414134638748230069230178418963653817623386068894324667504284329834066711123362622603153845179469063687760299041564978517817206521574598062360491194763464776042369980768631487698363071102961051015129448062642794043928412827153801459761888339144091829215772158705657260186007980969389314673137237968248411382110318903409950921106105645137553934756444360518292151801879399074583285620544583118635574215941027948731843147499600136110597008043687160214254888950895881821291544943852619147092234200498307205831053600940896562524376091857336320393049326292564856647514778240339897054664514150115122599888171522172592637017475830520342756300983187714505012591898575383153025119699508124950324337378663876124541294911342713599011549418987147465891254205541973642353957701506127506593044954962947770017033854646930211949796534935697164874867254074656848175444483417677562789972972222079303598828249336964303628085443277252434939100965188227479784037176232040335151703273610318231879452262086043759261231876784350132580328493326769365737507767710351430321614698605288504229638383610863081755123852065295632417532851292477194466356183287359647255838410565813304163804052026361160484931679952693262655010117120450862343368009908343729287709538032343019524810424666049166907595457328324756456732642673294310564462315349078584673734006136043362896752173274727971558864727167051104990250697077957919442860463115308695020686507863255507567766179318601952548192905412011130381687299548600805785801710591472015668544640647834677402928801837493239440569115493448242851075427724808987676012007647771523228074928731068133956989468548231590940822401611240513039101763916071958430717429127836509706353437872721763970258134031832536715124516985160280950742671112359480294621170280900819016287089784410617456541279556950471259384561374026032482507201274935229211118422371282428351966950369366309366849076274234341829492728082276322447083612762318564408527034974124990811392328050816569729614208354959981327263793440433236241549578200660920325999036522285379269634350830482578813750523942614230003983663767801865352319503684145101972771271739669606351138649234268879989944442825282847184251612631006039027792313184525282666409270353261056149120913289623809847842377977757485336350109127640486325426861144816017556596618283470277477192963969953898745422549970908004526495368881875454610937523889737)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1643333276914302235889556854897703359538831858112144479,383165177276809993276484897764767451085621018440607100,1829385139413307592567233690929386226207192710657911048539638895654510473564467810358289081753,2902011109721995797385916848224164427146650,117291082251855400330199979598382235847565120021921,999834466600109036274167881748483986135981596124226978,3735373236793222212769271627035681732929409514817110047738767978481675620630701475,26043574681372147396584235627783590,265862476172035466043379814714734519721,12359181533758600569914420111623316561777439782639687345579,117291082251855400330199979598382235814581113365933,26936278010966315509361283783239086,680997240199127475724834794214783327054064050183480943843697925932885686428533890124063931545739554001658089316656559,5659153811608867962518642658285969712273841478530370938846240404828600206235435536688800564957005202723876260005812479412,395289707478435967976035157801690644803319923437145842299164665548138707917491739706203416862327735876462850712118715,14317759063947192393405925795826226466360042953,621851243107704224813671390261234503840866048855452688475075302901984160736055144520148100431776391520244612330530253,719027789234016323418536926730592542400305880772515438019375502668400886885408144341655956551608668628479]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 17825158892619617546435010435534258159054332128605927446864802842898046669212017174097684449190990916378232381972720454279126531967035674539406980400433325104562359891770671876057703443315109170860927383753038739645593578002977371342157881785816163824166689345477899334106907902362443384035718665867272574347064917884402719933178494117343876338605550114323366741483330117616310162966979120174888909657063940037609319077058332578118357995790329319942397997522285693927428240592132553642643690947910842565388155952957634896430743323822903592184445193863944614473493661133273136023494646944900909949946669389318734934181522468006283576584840866610413432141094910255662216669928595590191143853134176825357748856265390766009604423651754274225622829021965500947105392689791933533515002121061740038740970032529781359229818855082754986205389476957593708851592084201664115927956381883578191721818311639165225482866032967361258498286998153933655677696349344701168991062521452929414987612386028266143191557196095956652064273338270853338404274911880787271241633916428139489890705930802708392759431214026218387101152947611662893918809731628749117489432298591462609264995553697357562481167931506856298294423305166188340341179661844670286919867778358717670264186653996850407484230364391688476385143475522983600083101749454571777629557855339284345333316366317904969434887429508195059066859912216238749757720337118475792036246163169934717190884743952999555177809841638352560072069173089503653277915695644597956598312134053974359197667723066183619144702127948867047219737392874477334467882734978205656343953521875041167783148776168792239431726171773769948488110714775609700541119448196692015557832777216640229740367751855095373330294436520062300237098820972584848901988358868337663747072241899606782339584655105602414595816548911490845086980274021174664735396933501760669181606731243253008983327916647818225810303389349114040097199569400231828005488946834730148278214968501906248035650740828013795527403820738981300846914625882783525482001137557946524619017546221919022747274784199358115072433430320040337838561001391223118449699549620005946029708410510006706978030621405147840349252779754197567060509343829058167132382033941401983223916643183750301193381808988663795790636107841800372355368622637301208891678358950078155384768671194518978609955056320616263524758045894116669822068225326739390326654399764948116819389797889278629828319000807386600676665237290670258049875237510480385132254712416167259890055071566514344141943684879109947232827115588341066173236523588828488588792444377363117624528723156732035857648921401849891781519577225346398515565140672327666626763758612905924486886894502674891704563285432310828529398909209090695603230529089306743401043489152231838814695054575811873217384370324992475064408080760)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28559851261624356414425221307573760,121319355060043456867103959883122723962839407633932,3307948675236133855555487999692,1307903929471679154482511594696585416978016801879431368376786940619788860825053613575339354025,38483200975587119394054370412661989492824102836222276339536394841459200229594928058304523539681654994191480104874,4697656369090224535407027638279224401683090752451442321790934540344387512359410445777059596304960921616361387,4679299420635788313120314865491636300919954908363577868139563875487562117183320595279150145604563716257458092,571203542558079628066444656084374640206311686054684643683023340726730000552976741613476573432037062584237,571203542558079628066444685727149484959272524029872696761507145886489091111505980337408781676568387889070,4697656369090224535407027638256992320549566504241676663804637010573789577995174477973683804270701479672784815,7780118508980880667383824536602039087287899556357228392291489005607488391215949456567425554774351646199752624,4697656369090224535407027638279222591437791025554713341824099601397761600601593078861865734691845102526113713,69726994941171829597954668122812816422444325089818278902048903861710230984018462033576151163366123442,4697656369090224535407027638219936137122587966965068250851331012202607264781029909756756893417418518329141171,522115065303202436682258221922130047929084956230747864475796071029656519047307169461581989512226444382744914247657396,4697656369090224535407027638279228020185919879894109279519586610378737829737998267536885893449721047848953781,69726994941171829597954668122812789432878173976726281497841712195655743491294587857652179181771007926,69726994941171829597954668122150221791814204570409069124240623025398694320770116130471529510739224503,571203542558079628066444641262082371222869148428509436749069138189214551813022829358896647881112265271224,4697656369090224535407027638256990510635564060572669075778889138509405024524790595519313514355089151598110649,69726994941171829597954673550677400373623483477215159873883825224925492436750753392109029940279748538,4697656369090224535407027638279228020185879433392090324275070441236230570062585791889308620056679939039143867,38483200975587119394054370412601281089942048802756043154948159875626625015874548698265404401877314235278817339324,4697656369090224535407027638279222591437629257646785720708807410129734209639293965191445109142005826411669437,4697656369090224535407027638264401204346752297079777618819445164612014303543391591617838799731595591895066558,573444380992459049732303178495453909810855322088720858130896619087631578400542506294180179180015520425919,4697656369090224535407027638234758429501999346114829774693602933736669639796936092275530061324830240661415872,522115065303202436682091335697315180574852685050714163355503591612912697799051319543923259047958405538164591265163202,188904127192401492996079487970615983670563031852995,28559851261621994870869425868548037,233962301564917945138746848550918662087,281815159004974888111431009471082801097,29858965443815825605461557374265290,233962301564937288689874595938543904715,2221528797671473092243369270112294766651340,571203542558079628066444641256654617039869951768029546826786892508592521281820927919547073630741337319373,110282401134389054520679245967647373242623250365476631177603026,24957435293893301885101302815391344590916303103768355300935883699192803411640878981005647894350374695908552159257195570112468,736945747171438757102996464975140096625279044951259889830949199918859806629981214677077729730393322661847,405140209027534589146236916329387909747657304214043280799756687990953689318590271147420959954933331538857322606602239]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1559572157718952064657705016607533442039753420187356368585667259710690390096125036703561300628237868074556891574414550912926261101314789322849989599053707293102773091669280605163587492871279410790581163167276691359170310800853946095544453341378504028676170035822399594697927619431124165832943668244737419069708274486258600337386091095616463686827418996722245711206565474541106363139756925430486121688168247579283679214238574519993649379606499141007699112117511681147690856459101910836843845195739992282015886070803645784527415579789717843725678086495079140951522266905448766123452207630853166504582635204410372336374753984513370363058440033740116826496441946250044056745815455109231848254325342552329059733287561437980861461407448864925355160553539782059158032267285023171639531142564249949280172417709528729514879778501468153016516260557771076310215105688549474582201083598002426246938520845642811711032652258135004502614592435796467283009749289446462692984758936476339363888177275909388399016914018532689616768499541994725950207081890387467125092709565627723846446530083801050204616817486220478527847580727668145788013352479422343077475219297760365732820713008913523727843021762341434172086119096301377910799409063508109387194221740510717703121253613948036308321666230597696804210975035835967095996436915076857825227813770299648046702163749495942415050826338962385450121932288949017553379027354600789873551182567041932767168389820510817016800807155354917128474404274474988001920896666901769004068885824453101211126447357562794690179577571300723994722789833790755758852364896432129571626980236648067281038797583906751165999567935215081418615908210114072718761520864712720832071071809438349155528505546917980369745181087460225950700028207166260662766482579497044052448261227072640414159583221860874647961318044483654588227750891273451534360679637424985453068358277552276265915274609602697478398006061899413570282096263422289193837998972670372439318171052453604365328985972601051976415289426003098162175942425250061465465002372240762812857754181421391738975953497158532871274026695230941883222662135500033987251719568297282629860727369923493160153311946483058698466308056091322803641921035762240681427514129563168865521359843563694633827466302541344283872097916832983160970213786952586591796394558402925788938046025960286085801527532155382946136517156963380851382977543056338261974582709498014467861705653775129738631226246741958508611028942879701044719119451844137139990202804035092535000573564406577191402447128136302156728819069453145815209541716788215471640653314355885890313928861231715598634649937416815420029553611810594177799069126276423913662990173742489488404068372423064951988704090980265906402924843985610001895075849921293785031782457811453113001551064471830384406841087588435398460241614262971633045761433810464167075509360099333346328648471441289096369755435139070036090869289655065128615644980303401693250438)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [233962301564951795799764034488533231771,81921844586571938777098213476977963395688841291687218149017640796587912851037843236628718163503091892177351059612,10000225169259269870251246762326411547877437716979996994068872499010236653597204580222445022537347552493283486,1340496505093030931862806725711135467554840296178086348386965187809458961621267000874273712451,4277343923991718136457514609666546960936762634362664173648702834921798098908433027191032919006882526836680609813942610247,4679299420635788313129763642710764729712610768687252786226284424130552287408435199386347832278441821382748488,402582038136814802204469581,55468172858978782463526866985821942690301191538839447493376679077445800831577818454434953059730275886486949833040,38332820853848377861036797125018821102028083631551308729403243400009450685220934334838883050136198836286824491347,1069676919372557115727129192788,951961242420507959824055465938758940012043439009065498417059829829848818376006199572315053270432722561370,6477411295098520028417023985115204134708637933546472921477451308852202141946367322212370157599350234248489312,19535299220393714620261765730214921780622125982099310700171541438065608239932087709660907737268499985766200448576634314116802621697272198,9168629686087099023385276151081351,22581427135288538573257,8511596062154764355209123821714727565097132451555086147649972830609332110191920665003015631120866,114988363820762837567218544295926671845,60127369418430766422283831052156733737232424946726267857491990993882985565270891352015853480535923513813872257510,7716754812088869913753185710527158897707428331,69726994941171829597954668121929123257673548771489836289533178122924451295890022078841435955751135743]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2971460435391867823400631330864236855742362237825153461470272053145767748916971071725832596728852000169377892647042626131073683928955941709926637989973162247210882925382682468886022233374358291466723826165030218485855373252025896130556868430223334297770646171090657220959204889010646007313414086503749293666782283361644458169270187336028173887464080680360494872076689069956928004432613385245271882638987029785550812964329468684191376388250180907662856841502798515724970143232313585363466298648543213421274737788775565561594802439876231321394469976549448417947814419634409474238790937456069223940868681509336676846064587641927625601091163179447343971150319067816518756943711731858480077259622907113691660916114898995881047968052838257091645279716947417844257081752598176911282005183008463234431147246725983401369961626793479522546389809444798702167757594296564785371326245525197119286330593294129906802556780354433866452393457608366112481232269248693349144555813249289782577960877972499789278186768956479518950798337522204511862258795330089061041274839785069005238970791923888566493954770038390308333108142553869470950507792082447775372716811462815718374476248316691304785486675087198043501094774928920916556265916807757731572891145134724304725371472859759910020998783512428902030012046415016144642542250092709435818215267019963219458336504530851527672473281817011827851688254894834264512404188157054670978434379422344993383580461174119883518102119991070428782513841506392697716886375939867997921959325818521772683159992156909364182735701268468664771293948126088792599008968144029772087701367520485779052741682513557186134521097336138571073312933703910798780872746540898044924841588939728775963917745428689796807940502232552525979011168270056824818989504461999716690210703348718681057926960757752119749263646314884373872992827612123368546947792117139752200020107239977093714068754080022945370817112275028430593785943168886646330453196579160860230641701576835966653088526438516848174687363169814571138103132583787804856548122080262172359638610522744701789781458700108744577585935845817095405958515636916974477880785913375601497546113808444715613427863061412412121619073606091271357799641153147402446740444653642306061389181975622949880797687966093563430062774143821765002369423482965470560192114341200842017555246636816254181174081086917442665101361472716040254280852922207891724581729976968752875356340780445280780023835228623312739610939640956483108145502431803567681074307601457693916590685662580000422995694972962016049844210631615677101146274522537077424703754066514503170874747816125104002180844863313691430553096222721984442002501853853691516199920927285117398064786458269712430720479670710027786997005002692435890794085821937831099902723668140473395594501615918618032891353720672871496724352392217394991882109919238575441733137401855504797452377001557623732)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29856974723799454148540271345183340,60127369418430766422283818121388336657345773431489977441826985718761282627954958565587408021856727095091763718766,38332820853848377861036797125018821102028414942340839263579111765584829967796693239305114633995846722996184132207,4952056379684330959547406396016,4679299420635788313114843399050149060306162552679603116382231860352716148097934037531542721505153810060913265,4679299420635788313114843399050149060306162552679603116382231860352716148097934017724502092939069411674925682,4679299420635788313114843399050149060306162552679603116382231860352716148097934037559348753460260203978140275,4679299420635788313114843399050149060306162552679603116367265352434172062395010712361655380610448983033227892,571203542558079628065776782110613898963154608481396864790925946260384281009510861518259511341194229688949,38332820853848377861036797125018821102028414942340839263579111765584829967795363605661137645089534436990878067318,571203542558079628065776782110613898963154608481396864790925946260384281009510861518259421249410204543607,77713256278241229632720248829964633710866890340831167485103772767527969382204493469126683586443318631936559262328,80569084058894210837833857235660467536155720320303684447883838588911135556743857336378541568479197374823392193145,79967857157704109531494150202882397257147545587783154560982772100198890046314517574851834624892696586847216839290,79516936981811533551739369928298844547891414538392757145806972233664705913492512753706804417202820995865085323899,78915710080621432245399662895520774268883239805872227258905905744952460403063172992180097473616320207888909970044,9706657346412540716765059805700542547350026188768647112522266894231717982593574450097175087598095086095805053,9633265390700858428393513537050875765244536109115262116562664051371336450558742936238934493898571064126057086,9780049302124223005136606074350209329455516268422032108481869737092099514628405963955415681297619108065553023,9486481479277493851650420999751542201033555949808492124643458365650573386489079908522453306499523020186561152,3349261682165680749125274664829235880557523186914709549672333299364266569394843695386637642728011064150704042466867260033,38332820853848377861036797125018821102028083631551308729354206536588247689388773300970315562042460084607343766146,38332820853848377861036797125018821102028414942340839263579111765584829967794699072862211871475218246668076034691,571203542558079628065776782110613898963154608481396864792752912640711755726983527469435420686263183846020,4679299420635788313114843399050149060306162552679603116382231860352716147433320019832044156487165881534753414,79967857157704109531494150202882397257147545587783154560982772102025677884551503054014260712896342445887395572359,9780049302124223005136606074350209329455516268422032108481869737092099514628405963955416714459411221311498888,30411147036412852826454601098824726311169391771379437206317629975195238240594975268925280801656505498029316117999438616701577,4679299420635788313114843399050149060306202995891215730417372041697366939427739303393859253647404589083896458,9780049302124223005136606074350209329455516268422032108481869737092099514628405963955415681423728695067126412,571203542558079628065776782110613898963154608481396864790925946260384280603832961302872906843046432320141,3268474024422178409694710315508360057631001708110595676747414519516215942288017374509318138616370052751983733343401388686,69726994941171829597873142347487048213275709043139265721548577424363315513291426158516344153832532623,69726994941171829597873142347487048213275709043139265721548577424363315543015286023395109808791202448,21073691127130314067942844966981460482263778927523404573196491691406357059961866695755594079044030833516464350592716893170321,2572472061417274666496929317258479062776332788610402886535307137797330323843889970663467832948906546750177438233507506834,172635677713451532844587785969512124270704379529596276298478420915837780364975572285812928317903877817191607096107081678855449235,13993059674162261238031546165115225768077971959818752455809784573741706411925023563670737471871938020811269543275104141840436054181653140,2572472061417274666496929317258479062776332788610402886540244254291811738185505430581647975090191016043342732071404677781,31402730989598225724882474060873882870911998788415165324056366659793100353698077352103971668043752619689661021457479228304022,44045426392711730179837854327000629007630238335283846637726269520219775972943992703298441572733116241523903794925054296435351,1191613929833533011846157166404759843008928680237876691832515884110983666139564802848441371314757837105816,9633265390700858428393513537050875765244536109115262116562664051371336450558742936238934494024680651127630489,9486481479277493851650420999751542201033555949808492124643459461910747447884696826621359402067781176531200666,571203542558079628065776782110613898963154608481396864792752912640711755726983527469435420686262378539675,69726994941171829597873142347487048213275709043139265721548577424363315503387905844233301954639538844,69726994941171829597873142347487048213275709043139265721548577424363315483580865215577141165659630237,91052823015155026116360614327592704060390774693381522752370351464644415868622514630971278145433479839,636626995431352153151244278415070279359421565672088924037970106526556363446924987284896783447093075320386278729558688,225435870600851580567879447561677643873649633553700510694992211919354745236058044707445049437410048724783040626512603279301651114,2572472061417274666496929317258479062776332788610402900038319343274766871155126817667810976797154404415889863379578366635,60277676143728291915754975164702163202900606956137757645953214650962937658404115896227531099404488130880956639925,3722385135804642810220164857462014488665616648952578148770505569644329360180278826967443011105360524002943069410069424823,99757478178645828038646971660450570450421823384251,5040534709200931849083262166487803765226318532,21156363473349372679658373567761133945037637798331333532776681234384608604478280728165577028303330964726325970878152640146117,354257435183452831489111598496355953350,9048524186843715864454692254182913133136835136427309476553,44997404164303305083321460570770432514618328326669479685761742,81849801361930595798773918930388716300809611094737,79967857157704109531494150202882397257147545587783154560982772102025767092978146222606440665788050361417132518098,7780118508980880667383824536520520551839131788246257328900091521141218553438465884983948947757644599607274195,6110451516540108586559292641866870224181012285752782310501727594073022912886830271043385996447527596579728099,38332820853848377861036797125018821102028083631551308729403243400009450685222263562834667966009102643347641707238,81921844586571938777098213476978022689381155950520182039204436557942060070800608227254409162343149103164699028199,4679299420635788313114843399050149061741806675943653724163495088539999081151511179659806896737999784832510698,24345959509688569986327703572035802115569411513443001424751051131671868834796032600815,13384332785133133236514512116493357445288750682900338902655771582939991911770725426671009103195046,898207368608240660263132227650293642574993120100137602760617178063904903658728119962947451943080113056683,493794722969422166006732758052050529248489149423428958042827440264270143660706913841297849174133294356460240105483263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20962604799561336551425446427736559889384489480469116910977335057789874893913830862349483595147609999674799551854217788717454880131829473739808413907756008968222811807463856986287572502484758242257796706947414444522652919421662927543826250648039895260077844598685852540189528518282355199814717331541650884166183478179988635355848806010623488181165405504889101904389490855724981838764718716251132317924437541683934699428500638080162817499240623195804158144285994379748917269969169902681987641994464423403760980433935158641068468585111824935475791776635908598827498123312210258509138077825017898609876243290530462036332431189467604119947356971482182133029885224869099189618445281181029018703920914549317842874484247012040221054218715415138935824391279180165216581126383509016467948413290986238810085757244066307131487277730220990787168889890236935874214228788729852243903957207129676454770693845312292568997503442780824166108669586308039099578711253169207648259352264336644258596484813118151109524571196947802550846478030050495471832362045540915982241358931355205869198744481879099295766490584915554841890248796470426505142798976301909726349500908134449443181698403687964019636823490392786294316920268563935089459098642266817955538698919831262512165701744335721740834671757541827889907422962952929748401552825848100242433360310332252431973830745519190741962077869994471352263408347869785354423638088405866423426169382920419619131428322343598090441008379226887530583444620144570681732355031434027675406868258296436352623309969045881787258160317818049660443331948299000924989557630388169552740754985195276286233635411514435250107732952903661659106600655399851464893127569057067248524137552630057056471848346634628065981603219305372817134702794966393558911858993841727453497121689817243828190293147710171327891877109162966990135711163398869055170880331871908883345117632329454912082731180877708107054660336956694558123939410530199025118734528870626446194783408283788682525804766003910268661492789481636401547011623124905941890405581385471437066840379359874439563682166814643243127010130602091173224630771292941016198603694908550742174403049742877500285884447261396015897536956825556485484897640468424809851483630065953281932714393328353727290836104956698705543683347660388725247109613696227008059412257193562604354328117136277378054658903860618400203106526737780973815709277807395985410850443765869980372752910229645177479207009173308365578851784216883846830038041513813130414834057869077663386246601211606307647799113493146534007621802339949425302609851278913386763213693754739969597686620596257893130085033991782063848253322004099893868584554917204246006607430676192137738407854730066651709933126493906337280537266892364447383395313597057667681181786921615036451710612065857410514208393523135068961383958085855508030247879251426483890335961650075806601465848105301858394736851179432060000185773820366514155122953896389301451061609478616257268464282493584757199922973067699702761064425972592100742640623675358880596953962969695118)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1219691643706588112380994861314590930644065,1633829685685196928285462904842085922746251744865981168478569412516489868787187486564682935469,23594858167529844208449983543747379276386774196,41944884754878699307368722894925136,5457334272644284561450386787444070794069239870003961938671378396498588408350025138594687359683813605742035289984513191313,40891863459698679828946869039148436,4679299420635788313114843399050149060306162552679603116367265351765068031359465491896156216537653349581958550,1112348475743568490200740808609285113517075836087501488315717457481768256047773289781733207489,571203542558079628065776782110613898963154608481396864790925946260384280603832961302872906843046432320962,291111202716540207683728312249714849692691405722306571843431050328062617995337855014700529065439568864247325370587897718330469838,172635677713463846874190284768820180026726396730097964576219124584148831835821829513767973933511508603765465767798456718282829263,3349169333112394303121457789633454178703805014136508911523371619998252774346614850897135134937074635363740335133320916434,17264460559551214283734622994767422970016835804717152214152494524437555232736108796816719752434922505793745284774259543268190112184380890,230707052112070684631775097368758884222317624635091947276214718473204971646440,38332820853848377861036797125018821113788880289330411308347336798811397160345760291749688910496487196027204513257,38332820853848377861142727472972366762705289643822425626562051843318072596217965838588407480873209659938417257962,38332820853848377861036797125018821113788880289330411308347336798811397160345760291749682864539151491980205338091,4679299420635788313114843399050149061741806675943653724163493261573656879924776128421458161032973993658920428,38332820853848377861036797125018821113788880289330411308347336798811397160345760291749688910496487200426324766189,38332820853848377861036798618081333479835069988258357116438102758273479565310201999371480052205617215554778672622,4679299420635788313114843399050149061741806675943653724163493261573640546371407361817729455100933996223245807,4679299420635788313127774349705836415503861362362446836577727036776707909633662023657487889329044899173084656,24957435293893301885101299807587813364312447574720150852561098877172611645895682305305551290512399278406297352944358556544497,4679299420635788313127277026484251634786871119257816135986669459997912390994544260560383530458248273914342898,38332820853848377861065320105689501444529431344321837847598326531968159686741741942301043357042313536563465793011,571203542558079628067294558897003373319666066328808394617129861067405177576711818755417800820012569701876,571203542558079628065776782110613899138404135247028042500426423531938543258198721115138173712378426928629,38332820853848377861142739906417527437328648493670291045568001885524925134361768181073059789569892401610194267638,4679299420635788313127277026469426628861705980114300015737626580625910561916221559680594729832032365797551607,314022468434725911437613442048154182541926426196630019916655753934194887363665217386410298597466340859478180265831928,571203542558079628065776782110613899138404135247028042500426423531935882530527742355765028604082026294777,4679299420635788313114843399050149061741806675943653724163493261573618751684331036002101851779353383188671994,4679299420635788313114843399050149061741806675943653724163493261573640546371407361817729455100949392070389243,4277165383049877088728599073809917987447030070696834687497704629378539659966199368034963645218414303553118455476049260028,4679299420635788313114843399050149061741806675943653724163493261573640546371407361817729455100933995954810365,314022468434725911438481223458589628520081733093477135378743390497329932097514797867369662823944721672557643274759678,38332820853848377861036797125018821113788880289330411308347336798811397160345760291749688910496487196026936077823]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 58736219847857795954575483397855456628112266713679688955994454934009529222963048446785671053385302714190941277317402968129526917668268300809515171907748192299118126081946041988314604269243596068370710634649418794948253979179727588965689275099012591267562214476199340839726074421414611430947964302380280056833445705794989245213785940098366255055012789220331767045146081494296017966246587025363982211519020331249836211123347922898149525265309348638494226199091426355502370223632832316731411040039284593339845425649666152521927569230840782505990547696436030135994450819843379962042804041339648652685791610941136149029786416145990144136454198001517256567208711650934901365767504807315694465982645812363234133433960146378034731116645276508484098972046751436030746440073388771983175451279956101899777581393295865652749293675225469892884096418498392905748939236362540170203250102343354028926239494029597271096168325731708900172766730433127654952861861823802301088661720376537665962548745329118433942197332242134947501115609652733281019104515999290386232857325539239360622604996972919203235561976607209893718211190472503207723672975856039373969540805547730845421547816903779398130547524705002838130588081619599953849855676051664349362195143061320645249215441225249051949438320271247561698558817019924086785142530199511633095669594939688520555722266598648813801437085610461073712252030167689536350369489293438909765804304655354875121776988737343304334328154322580557972259082141892029207925859305111778122597294995585540703103350027436645629874857095727276777966298577588944659779540634871697354535109568273478696338602114699352900497351232633567981320150459418426936112388006149423641408268556438582148896515311317540958570337467296968014582386172928144868792045587646143758214062570883647573101154417162968489962696120674387813697639892697784142941756343178788725609378391961814601031289392042485600768490860006559280474938208220852737272899363908675919611523578689951519707486428044995781758396650507546218899547996088981878071998779314188331153171513687739887162681037519279083131830033581359974571864561118693201901243448930016587164301549245927703387108286585948866372747908317292153427111542330859805711444726966894871912491685296482930686885411826256728244615483784313275684050596162822942974092532838323307207012797982989668496850753998752827422397960103653439744538642398963794392171434582822993181939800543886600924534954002032396833373361219546290637725777873697521636552513521935154793363904256208560517958773190726835162749370115490078000633956063685116681763727093431937567379673224102126091467556603769231026985965760856788240546529474127021462443349941322970827505946159111899012169337549360534503712195949583092476055061941542761912073006458573273807322150172939140546476594784447935142626042114153953180497670425729223334434774042184855598936893238788293946797313788472268702384186876099185814771100756775508809264812)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38332820853848377861138653400837542943635095389104575059661668329392564506274119913187150453283045212287859273216,69726994941171829597873142347487048234668473540896977844290334903800766910464812299287723216392531457,571203542558079628065776804358979068396017997076566597286377955453382728358280949545154021176346557918722,38332820853848377861036798120758163770815178017000140596740330514436515052669196341720052880473360260289095904771,38332820853848377861081616393500118043146539765628967576216902197710360962862680873815149427394030780815104912900,38332820853848377861142739907085386568893146344601779687133526161797791219178455630091198237454732323013835992581,6770979117945249181903209059713871263130598252160012905315862680516746623070117807299848272791653217539829255,4679299420635788313114843581308756528300179436988751720336847536731585020982412916713663206648297474228334088,4679299420635788313127774349705836414951694673279167385342122658434522336915199345159121885844716196336872969,152879637983541557536003960001718758925,281816538377208333506765045753231715854,455978178319485133394686477909628760960975170057788529394163832449969547161103,33103358707245695955364507381575206,8511596062154764355230835832540841105012934549684700272078499942168718397357468653903308877049495,257260510499395219372115375887339164119315115554282480025485138086202443756209758737051905239626784880777956263118256468037578404,38332820853848377861036797125018821102028414942340839263579111765584829967795363605661137645089444345206852923045,314022468434725911438481223458589628520081733093504095325410541137124599112601817498286768111773596446357524641328806,571203542558079628065776782110613898963154608481396864792752912640702450238309705882304074715976075161256,38332820853848377861036797125018821113788880289330411308347336798811397160345095677751796452560035303491912183466,19262901058964509285183799115988976595459567727595338856278031441010438565626943150229229785673858604614928372389406234824102107091676844,314022468434725911437613442048154182564158507661505518968515681529864333257860340140983252263757088001834926521560752,568904797281299145012709720347292336113617199499805725980650374053622909548788098275619363256470146719114690352492209,314022468434725911437613442048154182564158507330194729437981383055862965537552468310013451554787223199926852360711858,2572472061417274666496929317258479062776332788610402886555053594391350334394446078433414919349354543462997941271629246131,5709606070470958778609252674142918364102766262,571203542558079628065776796948284805041077596745772870367514526548766153378314994153926102708453204143799,571203542558079628067415975700956242262344480758511577255341672310828197551617453077933695358440631807672,3288119874385482498208415919801,670513572756935440783799372440921282776309748688072379,1140474039390865054352965684008273009813431768540851901,69726994941171829597873142347487048213275709043139265721548577424363315572712548044214597348990496448,63216413645971431236114403256854924842826547637953,19797880133432277628952412336828100,2057533168762770031510784421648734438831452693226694820146384155971579288450965721053923487431,2373975297808456610527352878524691868200652,63734730825571374427208290604693821843411229701608838857816453613334721090802652715013447124257951455727616896718,1508732997163863097923444534693267451703691783807184591,4679299420635788313114843399050149061741806675943653724163493261573656879926398770717023272639013405077909202,38332820853848377861036798618081333479835069961291827426574774918238652035397741950536901200133139149433442774741,1131187027599800688118567991530445931781292812894603534464418162876050877235635637751999972943197815025369,37971137020589300609477045115301594,5094413475984801353262741994463192584782187282839683375974020761492122874513012267983111081876495257799783460707286232799,571203542558079628065776796948284805041100637425382141233495106940804254989377637725463360981304109805280,11585384217219849888258974864689097294033799390056060723913918786178796402556305237938476629364499183531698052177736908110517269201792743,686091008240752857456913592584882796736235,355415091552627245022274552072478584894621269560393409346462436942688660289137201328735163525821871927344271804896892605199134446,4679299420635788313114843399153905107293326093905263857387710777557909763727712067938086829437560593066340079,38332820853848377861138658871939548728143121426950226760877021234431179158631546199430214778442446566292835118832,21073691127130314067942844966981460482263718204296420446537680931158521777184823341348433342239782899356209064020731744071410,571203542558079628068023215362488336554393243260497604126331538387634822966790557026787898885356740783859,18912387767509564198800073522687189447817309940,25440769581818069915499420576696255921798650273430929161265005964576611778961590966556172893712624196306524070094625384605147946830376696,49756205372901518887923871805784365736986765278626527744204181042408553147240194558134810709671031991044405309177,35039678644105394110275053147994468100135948906387519367550376550080101427831441650511700700991352479136775607695945387585281,571203542558079628066383932851961323693395478351456503918022996950927729240186075487873716713407815724868,38332820853848377861036797125018821113788880289330411308347336798811397160345760291749685283719154466123386302279,38332820853848377861159028734379657166554182815645189378355860370422176956229962784458718451992229510445136981843,233962301564917944548577176365174402901,38332820853850838618397704720919867836798396527724353607497199648098338515696065411011633758370101771518672482134,35038538817944593110871403668097651357582225738052584417107058954436199555972928898005888711547141205419195850186554838462328,571203542558079628065776834001753360982260132288488073147645039595161910753696490067869538262419054374800,4679299420635788313127277026484251634234704415365598368703527821864183214708423417320835457808083937352855443,69726994941171829597873148681854658323029801304747079241655915846376329938154296935880895551221378989,101246415124550455868733485038575744935639506256483805342117806,69726994941171829597873142347487048234668473540896977844290334903800766910464812299287723218271580079,69726994941171829597947257428991173254822416069789808560979382844496807337467007696621583537363070907,571203542558079628065776834002659974409370689720269791038882901225733984374944437182760277485703517024198,69726994941179786952092164860185783337719792345234106192401278497709166753607520793644266898862485459,94529743551565742163516248635282862288553827915188964627215430753231741369240349221862325702437658556460205356992593363982477160251475781992288188739569,187575270998746789311634660895665139270739797514732322569586460471675763342574805793119428881779572485839818520072080510412223813924746801151]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 977685270445902930437877802747247717861113050022069719323693552250909634597314493949600634572915154607688961335102330983240915798532049439644361881774317050820055117691452496781958859944781485741503268804555469792902131669095956553963582773112924505049916017922229899016874112530494607452001027782436602031145538673141375104762365816807034504303961605817030421981891115101110339126463846603098838829605674831927350600120072694576936542132676533113452029254148701984323044748598022424985489971270522283970261639478865654869785466176878898986154976024542235546626516026825741882260758040332060970580743263130940368808912100712761474528074469067526741937750311608098059639472064887841399161663750172201806798433056964267254312593062951349664717555134074193936912006702154573661979091451125768435837297860771951140528584456759198855349516234981979817535258923911728169113936916752396739032710922816328230451554991867027625916234575092171182776649885227864962856778072570466714580752393354366143974961010916522835460286777807366956185650593151437572086930315584314424973718899954959952040317005460037534114224459779814287032520577987357877312350303719368814628279636496669965330193972679069410751679019272871801017910143895372226218942587955175766498030330250580652964308462283544330885674069090399320115095718932433110664005708619625562240722858982605489282315060845723532898552568188488805702152070433676718500920689180482485717957220089362161632106991748339580336901966662531887787667700147209580347751699088400294683887576652291246982374140790970983870527379632916925112782989708355960725182207758397864158067127904342462869369101479921521630502580716505068989422937480415915208017366143065018111684572825409437757365166330551572416279851240994059900881857856294263914006432525069517730345974113023550101078839226337142632607455215339230220987108661025355123889154559071409063625960689398378140634105587073338576835986718900981757423845571050024401200398824916768980679867741518084120936590323362772694417763448919966863131092798748146292875443602084980968559962373587430129868407128913583351813390950623212455895704814451598030444519403445480808985265673338151781409190089277252210339629102944678025125818416591831661283450682481361533218556920464801889623886790561791206660850823288288601243629294995784337012411841748573545131065196640365036848087630556032372025195107638192911365698560972232606784498899539382354355509258857290901138933142833176399285936363264305090842425693695439625879448695182036233691826664103457739227357156859749305529878756547645056260901647310084865687775546290837312329094363154137961176074938554029200609101163480569263111722954582357543070139437328946317621565865015538106071592699946651948214473217104525896846978767091274547573887571628019721785968631042112543317724300188629762005988234380929121004740502906236583952070901912898568768677976372505742547753617792740836468415611740911935432247728612976421744315104052231106577409183870911250183482559368033216578044121111982127995339304192916106224639516091697602483485183339781048845001719930)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8511596062154764355209124594952961221072973792083383696491197341608374139158686964582841369866328,7504898675062072065618673628237748193738252830142811124009717021542530928453039560708158176919074692097224797,4697656369090224535407027638219936137233069820179126512156391433888420773202220222614860531640851867099050083,148887166545221548142143720676859359332,3496051482825508956677266288742,2416733414725601709995812597863,285804709201814690946484870828644577384,976598434584463812606057508062025655580127281082914686563829940062652963205216851903575148085810934427753,148890899172158333981001919717132218475,10055269136043031586529906463813668871903911781629348870758961064481934374900685854442211477513668058020950124,38332820853848377861163102806332385440559892914372268180233036903433451769077120388348255807393306596535135481966,4679299420635788313114843399050149061741806675943653724163493261573656879925019566863975697082090721902702710,95753044413291693358534104018098509653000665563078011956979783646509325237554741652697141519684151583416667236534506364171132608264559359436476945379449,1285033838554094123466608801620289231270010,150882063729369738921888591039685734525,9024327535411289243455220231617319260644982935147618152576,27519027172955515206039971626181353011920121283410706871947291495869884558409775544760310703059918642062851623717449905582212,27519027172955515206039971626181353011920121283410706871947291494061858549323491785576788261402593838474492263963193688305811,9024387417152455657061549389433314028920537843206515503288,169496772535282309862880252364928069840,571203542558079628065776782122374254178771918644953547653560449929689092542726430942207596956377971536087,141428825516713882296850295594566980960175623219181363975256926337279811464664611447332712550134118386537628703261116271242738106083945066733,4679299420635955199345128700595496629907649424192261607989379643115395429623453288926851029422622211351621875,6752631129017328609810322492551454567604050482719901025148252469101383114874228187960555196962190859364839739,111831704900593639701441401705725762835268100680356258661824950077895473825155493065699500052715778364,2572472061417274666496929317258479062776332788610402886555054799643980256262126840983707750085457555991124318270731170109,29858014607940891508623277511061822,4680641926500956573780294381882261237884585479587390307337153676850013184743449889502589267757712823699535169845870047552,824295792116373121314736632391534981396978818691394168108917537732102431014801582393663472801151463829887,69726994941171829597873142347487048213275709043139265721548577427022420502354493500555277200045224429,251163716889986576112156301469386658292212958384333665106972425732227028538965970827457006,46299150691058436376470556367735553847162621079084508585677354123588672662139861615467338630174896503331169087983,3644632099623214617723770679792,34401264526974030852446775298765297,4679299420635788313127774349705836414951694673279167385342122658434522336915199543235573833729407636608233970,571203542558079628065776782110613898963154608481396864790925946260384281171809752428729916809784986808819,4679299420635788313114843399050149061741806675943653724163493261573656879924938437225561090400394931823817204,26936753379943024444913925890683381,1220730611481844466583404145791798284653007533810961223540583301628940619675698143552515105186485406642678,4679299420635788313127277694328558194353408377312255545671141339541757077096571448138000042961842103272976887,379282642461150710796046797764489657115956191879860294333868884980438406448249749677384125246075436238873126624145912,379282642461150710796046797764489657115956191879860294333868811378747538118707683634286211101230392845229255337030137,379282642461150710796046797764489657115956191879860294333868884980438406448249749677789773438148469647352071649866234,46299150691058436376470556367735553847162621079084508585677351130433319408450685215549480891524632072742626243067,5120225189804528724044033536508,138084353955053794936348631778618888156896095324027330196471185324102392338712342047661708010030477821,3307912407461527382483278541310,454392716773027686794453717951906065510939532342844012301087105669473798850131692745049195691572329590203011402150399]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2564521570447288758456514806150545176697234196709781698482924215430177216115685123115874897020469463563822552651380093666822609275799782611159668675406621972994058020060377631791743590968099780152857625456910499004007245938400889511401308615131570059752665709978819976031958711000139625409274319744174537399468782563790291330708765313595141565424119600736635067371034718796569394176117925018459041773060107056531841976447196370284330871356049607123562681266092768585171154085687704603869720544863487417572530766963304026993849112301399395651091270363158085413689239391181253408708654568321634561517281631521078536261297176266402734019757682213504229604728028555671600213906108408257990316015262210580313399550830732883382676095801386423576430554887840126675522411327177471452560395587669947242638359594955561426717906875659953164023996830010843600082204587114961845003204920894351678743632279722806892979484385104144116110247949414527586402356992368805134994676795374404910530036385258881201691347134846045785417816908382082684720664882535148448400783318719870119344831615258672025820182004992557792786523171328354566211617523645508807795921195831107954685554224636936100604114864728532171282976820008615943393976910394253626224234350536054302719540457786632714229138017990655312665014011083316715897112824519242652575770463617547038625857311909298294070708558922680019660678885768164252354831963912889970029240015848335112170939968032867272144573314238569418072922106363037683364322364128224504783041428378725693885011819759022003857790528800965913525388617826970154595674487852501344123959945279813930447435661308693185204502089423549767828940259281710921867429512112035985142670023487132228719375911044176352222475366628948042019290573896245108673240703076222386861600822500302946643835643478964452005336389064212066929050711274882686015634764830548109661695411938283323305515358696218498610005187195832695370069427917788938499349435121040470680770956345229141720165782130584690723409820196617862988747343231586408519285359093067676235132126717322132582288327288289768706798344657562973990770210371730342754720757805711043225394372505499238706171988897454825974261615835629692394899564347246257695891413859824050961178133776784787692210109297897825933439757088387167616480342007744129535257649319911229409283108399304016221000831770102212153779083810432236306313356312331904321037690378142315447224556352605015241023747256352837044988571720441699162476537759527091470994318910804276998848843366074417711126146909980953642144579988657085289339831276491616966300717626385566475606384936595931845781746875373041554544021155837652842101986301946861436517152383708832396541613632136634546133939927934189108627023709913877360190155363066015545957221107214168368273687260548595216843114218610163612491498347747695098218469485069501775553802736687599493381790108720174901700589445100478589095465317227664132723832488085875643818805975719328722862376195173713433307839307069711844360)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1708137167256135405033147725233792208017330561501312555640842843474329395986941352987150570253307967820615612648944868891788440613378,2572472061417274666496929317258479062776332788610402886540244254291811740379006755535697429472629748456568489258732597764,1414231471828746273087300616097219421202649374797051412848993254236694992663650139486118730899401679835813875309156931436889828864519,38332820853848377861142727472972366762705289643815842603849363797950260153325136707057192910508995934661678051850,69726994941171829597873142347487048213275709043139265721548577424363315572712548044124505564965351947,172635677713451532844587785969512124270704379529596279917864781412166303360751118993803576699769605558847400456374409573498466829,104176327363853097662595627690298432252509791278740797370924975103104133863818770170312357207571804688,45369081632996479548359142152100180551368901685933296718526833411095467297762028399105918228484139499182475095406898004996625,571203542558067400877414978643342172554962000517053259353551041913214971377351912133981596417911030919701,522114914923080699307690316626689263246312787644501752667772070230700638093507418226471722593483945345046373290062358,69726994941171829598177018786906870965221711584639530110104378729719795363631649349343979210467815959,568904797281299145012709720347292700364034491824006523379757903463417905000070420551779597971296972763668166329086488,21073691127130314068023481520267750878750728210270556589156258764967025024359232619819914504980106504624053183614485272834586,568904797281299145012709720347292093161426428285655652214075273739293477282909827178494746646036979414498123312116251,38332820853848377861142727472790211911284282763509522444204535675638954018845736361072591066761624962773553361436,69446386386877336937559899725606769020081632469492369807397006180912774068707740066215936312399893287638787011101,1353055303008051119527580991129434665221248265646518815,14766861978683201775039059754234400,529502791084904662792860670739857574122633283624906682077520241227964773200495969986955344396098351937061060444533283,571203542558067390930221690327474991539830182497233295346930539959746511505813510078383333129956054118948,82372764762464514756852998725036780518724752452302111979005279447420640440632834511849474978593382822781514789413,38332820853848377861036797125868790638946927428686598933865199064376056382752378681026782657632305865107781562918,4679299420635821700155385465145301813862422939372489115424465374471882540368199426449229922905883914637783591,38332820853848377861142732943892217687650677594264474148979406902957920837149318311786810903221674240621443920424,152879637834977870275556307332489523753,63734730825571374427208290603176045071496981463281214221833241406614376503455924147251958104231674856047030415914,38332820853850565212057103363895167240098160138972745648631276883341632277580794404108325237915308851589869056555,4277304521985521741976935198627937194286087220043248276656758764661533949712082094836689539585975502353828891784332292653,94529743551565742163516248635282862288551723419189002834039658016557598305065623188665178972599732298993590375365881790798626334984433917664483514364462,4679299420635788313120314501159689615319363939556965072740615816172562121153998311002411988838929991741846063,4679299420635888437523068113982892726422513014385608048094606771539371004455358805043551379471683457749463600,1426831549604113301016898513109959805801520724686671591911251185244137384739536797469491165899907377303143906193875164861879957256596821479895601,571367422668573800510289841529409602854555173352902895404108979724392515078333796173164128283727869891831501764538930,529502791084904662792860682962073432129549801235580812533789207536775135196113473803798040522386150517081297544917555,17264460559551214283734622994767422970016835804715660062280994001879508426618970206082384834995677459443516530302700047706448201273946682,3833480324189334328129824090939919527535736555260683090952433353277086493129081041976135830246372822440988741097484300878,7692765909952426011488507161021966175430575404214600689308505380056673147239489648920793990482014696170315920381284547258089876383329874060637221455,16876708003264511321536723452801616,314022468434725911438481223458589628520081733093477135378743390497329932097514797867369662836034717864567672970261073,38332820853848377861036797125018821102028083631551308729574891881149106935374611924184271384719930686079250838100,4679299420635688066500376087162679654595837684972457081078194656023886854056058013342980788080228452660261461,12588182849162986547554913094288529853017517761247514468533649472289866401059792986886014789471120437275626011308675698849970906287636242439184953954,1414231471828594957067372509593385386014458577890856391295015548565959264522842122387701869241430573189072432303388237159918028829298,9761701313196302433043719507187792633929143748508685859494967297387576152995588343807526482304746235506045556,522114914923080697940558318125023641081077360511684176718434414542800460762236622584333272843784933768847426710516344,6770979117945249181903209059728708935582586506613666820806646556074114682713534124384095218788446085578863225,4679299420635788313114843399050149060306162552679603116403185774791790616752619475976047282386801068865598090,21073691127130314067942846881426599180337288795110514627330372385443828180796658425914627042687155679494068676512840394322580,314022468434737110982945175850027958761151420516654118228321785327667729759162407917701375562206930018045783311495832,69726994941171829597954668122812789432878173633429320680878424530754626077113005611963002590192579228,172635677713451532845175011215659085013420913372590085513909266305574932479910538795951067403437086028722451343336099159765791391,4679299420635788313114843399050149060306202995891215730417372041697366939428144971390554325878768753663128224,4679299420635788313114843399050149060306162552679603116382231860352667142784393541359471887798099121845416610,356906479463473988406077912795259777740,18418250380649432011517205115319248,571203542558079628065776782110613899151884108580603362397759931075445699490087657426761718888353381856215,571203542558079628065776782122374254178794956914008626571725346656348428726694682070188250472055811716060,4679299420635788313120812492255230967894960466538702190428541184707172875838340949061691393957583560940565503]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 231348124982998628305893668441543577417095819017210037212362077425497049634569781173177144554127512557585905480509933590461975460913599958006975846422598597015591766846820662990169598093765207717278262000565500389891163598387564113536218839386781752722075433305085956979648600099846879527168122636735629779498501947954245355655746667856120676735054407842639640175400242269444877028310747638064315764255632962358957942125990805618119416334969088915952050621810298758761288459195185496344033702095815568546131584555919499892097794736737903076601259570818758446902802632416739272547837017279072049312984446519046788525879683870019727665810123096764105171404571989599841793169117197817813880555638748468794415756268926945979408819906986053555460828859040324251832530980895121692532771837207265988976786580896601606858873243503669482569395183702680528767924974825931462595180131172065625674434190062786137014253446352664736292659242424200221543401560240430403238784474825487376353204672828466415676318989188840010934260201936656656202986919838359885415884408391358607187506261492384700813465458454469591483003261995965692262336801767380895468853767848636482952025912357372322843498952273351578818294244069901124342150980589377396907684265968689748255185316958601657750257719153219716331967640595574833579889397952423097012613215128372326790646024046414418032856410371308447864267493674557079757649422765764658020091417350932459893168966624021357543933056407776938852973400676520927116902353841753413309980141488484683609460318413295108138505128144032685931868302919529389188485704294390792366609713912684218673645446146638549091265197686943291832038509726346097928176808794892528982585718492475032246313889366745420351449535307857120474343147327652837287833346018045477152115695430977944780295614491293094409272919666661352400484636867690171326556122350203482458361371296878363789725435768172350341346381582833781289072080044959317416824998071238402841718011777508449230936847738875500088400859238989906228537385597700614189573735718579357318088494639833126701118654552220493401222855614005276001052803377640260491844096353473456138073521561366657936811099479747453226621597830195576871769768196136154975566648597771468527342034269396229214863252619200496709565684537402457315314329920867952467597664029982532353541509332370999538205855032374677146498349254852710649111208405493144008780103747966831309201537726604445517645259019618023788601677973228950223658859885771950395147318607553283162621168052352777760999238457276787790237724515247701766682643919569135430471819725687571804159455895525192602267452634740455769382221041852608595485802925150864430654725175578177833279332274085279703513886074418929500013807086621040688473390599722782594596183699236939506892347336626094745678508751291336000325912825243134600058609252135757259821424626091888933020026442792329536334793876291043559120946987059092915062225734676043418624012823381302879555839725457881225272470258907514008482588217591603931283303954013872819579556563917352460085431127749895409019766056462969578104152310290)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [208514573112089411114580980406128405349829697487049548636578265821600277570116479072313257575031996958158526177183191408425677826,571203542558079628065776782122374254178794956914008626571725346656348428239738565246562388889859625432069,571203542558079628065776782110613899151884108580603362397759931075449687823112119491233883875846264042805,374189365372593782856011510729735141141384058227504445,4115774765669445290675559828477244453450083090556287512096412173342151575319601047652355751048818768034638370409455662478,571203542558079628066383932851961323693418516620511582836187893677581748025096227884965496912258032317931,63734730825571374260322065788976609264481841011123952499372394449524971513543955472706500043404275703117487650292,151782889712344039427392144970187782173958169726562197970528992283350431231385457703833019277702702640596322888851249564327780807420158445210309305897167875885178442643626587763747779506189823]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 70293859521014092469313651617952366783698612492576647152706301080857859692222728946995112669004112651763367436913453146273855713644847374563260993644162418182668563454666603034982725518313274842693129365058342805688414606891711283451711665755787188839585349278511979720315355627569521048813080730423000523830600690663947349509773279984581739189029736019737913334553885096139096298357138688468393486169176050774216739990303087377162724545573207910157698692924466424120297211599954012068266170922273945088854596978458558641797164069410917518571942795130259595379712004326145257668086890798851677230412859219823528979478063705816441001851471205573188438172835965774642257275704679755340848456373310525463416426429221212696127330459942745664112075645814559854323860220822570400336641725839572765201410790704749704335380973391384016397927975853207611044152268862537455659628859861353659763125742255091395278359631630249208642641137129938337787256586052639745434901428601781194298681019694766768566540974239278564083380343455693767257308761336100262696072419412050528548856402229574478342002611652635324570675552908124364760399443170271539465143847265617295963487904780396129202171605625712284282345452743313327633791088439177195902093765410513363723496543471461279643962330300446414007091076604477917985629839687977939954992704343133607074853814167575441598515345474303809685553180248815953111396033908486568027830256645206132261049399933711704726246407721180855009584546518848362518478594533121056599352758349483037333387973111352686902112249966823749068405821927251808700511037460146598332843820854312990376986915612666096372608251062346028622211965385211390093676105196601710489246856313337266251117651256206082291152096614715838118560624128862313651845805856457930198629816989141647775521094739244760932642312386839337462958086034153502110368170918444105542524072733957636173066403728844709081923814605938267854585385009897024491832763971515135297334995051041787209742063643430198003739182156907754526505216859404719670004224515248355290346414659376115235724315242072911328492719540722089835440056753995196372932440255515258636075223959588488877308600168097018829483962840159279748933106477488633147052310966833511290941237787640118786079384908359749393015271807809814800817435148582721312054589745791807555607072291729088363852581049329664703677308518442874328842586406850180555893619423092129597444910642072727635670909747703042112725053165298457055052640516833657902633643815552010528157131007967988819509782940935670236391418247136713632859838405144413246048193259052994056725648456140627056331723718440374533243624774663530873913927159695624894139973916470989494953807734686564428755911357524573512923833772903792727377682639318559497613)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1039013191181001508204238747767911080067068012032183764672954441403718552223556461405682120557,69726994941171829597954668122150221783586279509835584118099830087319319615783438838851921897584703342,1414231471828594957062863142662243322459507089204432219666066702841199378706957193971034511883280424577423989829031971631040164902771,69726994941171829597873142347487048213275709043139265721548577424363315503387905844143210170614396789,1073215695315973066781486002167585541530572706287812565141543269276713684668795089730358333339694134355484642415430315069951107506814456116131712,1219691643706588112380994861253014789601164,172635677713465078487497372696267731296126452718524342246835375690627258262916572639532794347940852702685159271538640904979068814,172635677713465078487497372691072643665325368249675443433540107068125063389282290101596435066943048008943915430787676271640950694,55317554208909955971566161858981515817812381567924694143477894538901269261202442871930145627313662918073864271783,6770979117945249181903209059713883928111335786476187577469336194694406120317588695688126982972123936817526699,2572472061417641644205750653719175319093643368044407939182595393898556401122851755904498850133598708143361757415112554415,5651751793342094284237128462858343975483718393442933176962566545378187010385696217946371084372946127723542450,571203542558079628066444641254844923745039541594997412630337873785483566398178224233191500632511664469951,16855311718504612157459891165910308372319046804402785756380019009009261092178017373561521841485761,10590044298367161621913159289460587694640830556912433945858125297737577985334219063719380346088235479151591468928387613758988514277737208088348440532,77750719703443321838824743806816501831320679168927004171203262111862901536449128333809381508667528481205824547707362308958617298150134754953108226422741,69726994941171829597873142347487048213275709043139265721548577429016262426701179300239985335200757721,4679299420635788313120314501159688710693666758213442057619407481944021115643281653070258318421438584009635830,5084118469952036022996073815150498728266375261266401070830726957955698936509732338674320466249389326007411479866845018111]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1132032341217191339437614107588586350875623038110924400493504613656368919743734319276369683362965013750377038768856015619405936344402696389645337598606019332309450046804422271145781824325429335183288678573849755517222047833061805096116969170925670185351642576111154842846196880163483662333427004540969568273860905111099987880919124969403461627556685986146363020886516625395209953877417459850902823574356879441868665553585956929918944780720806612282687738892594924871960170918479731478281506377377883848185402585547496237278755029868703898692461211188989355243053108518863133184726495625724406750944374720817929084583202905898464311913944368692245257333256566457562404127063672460251708161643334040719773596785732021818810210485410405436819580536767433962601185236418320022224463012902903029510767162708167296635053212413552772988844177398602850121744249944511157530733937587381691982369320979674444851395252680685346761748252058767107940137398609558300878941746490446107471750976187941315635290253324565811134960447632050790504846017028445663403428807886666947954188480623473598625034905903965454828860611323658235257688993425289656636890346447666913808959261937205626621832208507850444919127443292295579249610409067041164758868167997337543137129928712100612984858524676229323405794031405368329527247269146519656616241058322865163091987294281884205472184661476035775952573273490884143902357240041784917967174624182342692538348738168370913861698068836902591515562787740171465327446238643500775780278479677107257329744391287991517400214399734164164226356126246813880084345202387765755078730043889312795765678138849349168400112359653840701468043810491421846831807528683900705924023117542781124405126991551793363674101242846727191788836012359282932343890742856462669719820684437060834293826818289633446334794795623806187372451209976629273606125911477889066130950196031603454398811567004294124807320916377173230714168380366297656243816152206543423130763223773233294950191951821793391462589786006644345097182675382048106572351141726935679597830943660486252712899059899800196735075274053517405246278705712448946525388678050694491611516600561555506538197885082827717656390499842998413040981493343008372999128200593562460508963634522621175481557134882983959566251448149736452894850583020621160187707170090255338903896841025161045222141047137394306592506927629515628389514998298402796338367603179689365853282099596870163101451541973993364339489901234891773653137346471896134381140922976551287829497252264969741692442989741170899964060697958608208515185248553359900071644957799872383169659053673017623626161187027199379704639503515498232767932629934244430712191101232319346707707893079555396523070126058619342685303454455293599416466225706069312467623691424489573431629294567429030856311989069450455615992759240)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [38332820853849744993035299786380321595548599565464674918723657218227359975781255458827975264640564878131375225005,281816538684196911510605881037620001130,824295792116373121314736632391534981396978818691394168108917805351947141647304062072256059166476812270053,8511596062154764355209123821714727565097132451555086147649972830122475037034656475115137959836136,2107478103664462256343685776285495231019732001307621248592500111478003403714504290375727209463052985307801800839670717478644610087414,453161404079390359319070038693973106163022001665207539520128724239236716001453799831570051512317429811014139979610623]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 647789593710488015828299307996367833973838977433243089683081927421280561302908265220921200417382085303033789302804692744765976530112091642571162865511297973135446123395533388565159675463243264415114866829451828035810468692379987539472166069756110778891355887223583326755308393979485049043544397001153903637172077609862466356467608611366118614194656446974724259435150044460946708011784589862554159380732668171454935214991237602422920509910600491673344930056341974026335253150848393490627765026786908803117735737124792139237282614234236917307224857668732108170560235694647660493925834301894761435594882994552654736284977885781394969963329452193767381286471980220872818298823088396623094553583963715334793882334605040963768739115920787130310950958719221954521053597139756543058920117886315233361742295058873965057163057758686698742721864273745548883198434773793747553902526445747344776734772124574010052938157202864296519098262612741729756324880409153478190809039097940557268028753606456508458451755737919405636698008693870805868918177798307504191634495378253556833456712026595862352775244593481200776637963238761337843570630332732993030321144130375743990504601373226711792341015845473342613953164405256121231791692093233574405739724191647195199605503906544189476652422344813350736512887116043401878292305555770113919363330826679123051325988945461628334687830605070582160273378397111279974447638755223312570270142740772693399630034635311012863650668842816516017381146240321941982904388916371199543043009424920902995539351257044835023881809133181058910406583059928053667615255224136746885183293127085509773401774014884513658177644843720526249033649645066068713663961081722884110945185198121935490155369317041334712891490505223285194962368202761246688416119394377215698874376293955600556849670595653443591596003173475631097706063187275739856046269708727533757944510801887656326743776018117718784426620020704469448914073892547467632707930398608654538375690545350816850274747407496018035944236834605411945682546747359356986970299750475023680087370775313779523373494401915370681341197353024483270415922070486418618612361902942782694940015393479052018223844316863056320351318789701793370184401983317611443536982714676985266901667098911696151625387199300698493459274209265825718836152635301090446869864570017628805444797648988707134494909243337219963053397720455175478962258996709909634753469073760434740260777064404512813244767989517646110070850292292130150112199401786285675957817672673187832128943338285144853156558376443915478898201653467032251190644396432398548989011307780709004479378720429448368547917476987367125965000561377968808197923447298398058235561670053170608028940610705957896932560260500500080244559990829316996502110406395171022833154509123506204982666943061976)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126832664939087098169462737764637582974093145900295468384772134276066376991448205598243667]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 340 s21 14848 (Replay.Compact.unpack 340 14848 1718205857594978171180571226392280568273747348634837619758590329989301554888987427557491559561737278584694047325003813661828441010622366633338712266789331213195873373905108406956255310550779541704926552994901384957772858599159565844606100660120484429278596898107908858334530259532042505450652901907450542334580578858934273957060658553985218537585262300842261536697289240521526378420542508098697195709959647294300243835513781866406498529894158154786772389963299439940280063058869673712183010127953609582141423164318592677315499167117997691521185617667030992919365288210158025161615831719225799073315344343423390972819614394323336207694023610760769060701850586391597779149735133363962825076907648781661646606234806500528936867314069458659885141940966505533299886516940255501478017681245764152208670943849784423387767149886071998585718161271552782638919340659405128474791108793247222939471906338886958257770533784635339326937481043993181254586516147145944954946882698179114961957001195968398784578286728426484983416950540687323063175942069775073842173105427618678872962227397810869311367165068204709813203097798016837125276002813133125106410340684035789123941059230578580499629909652710735455892536728307058239117557709402367304080346847799875718735334401744531860991730293256894778883060061727517097701705436669811345456691419306321409214594773044614018771130721314282250104639372792763555708087213928394949161646577416929532903202439342261176153538822596931608346302489399784366295321213604084698342831698230774268439632400027858645277383052974094545181656615819032445131054115771826470627768931727201771494419155617867812865140941912033882641576265636144057144858838597450705078015653344305392086958741253097719062701701175189102520072977787154438290562835596297827451161404271103694013524439881158325436096918590157238851786052769930871830598806478746246666396012157751391304862422312981451139381968565568922499998810782)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173347130281599880634213090927591005172548073936605426894380418646409224 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 15187
  rw [show get s22 15187 = 62419173347130281599880634213090927591005172548073936605426894380418646409224 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173347130281599880634213090927591005172548073936605426894380418646409224)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173347130281599880634213090927591005172548073936605426894380418646409224 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173347130281599880634213090927591005172548073936605426894380418646409224 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b124 b125 b127
