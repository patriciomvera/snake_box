import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 18143619719177))) (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 25839664226311) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 4260111) (leaf 4292879)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79716807745551) (leaf 79720028971021)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4342037) (leaf 30238650343447))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 31339772583959) (leaf 48934106112023))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346057)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85218258296859) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 52229017165851)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 4210983) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 58827026571307)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4243755)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 61026049810471)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 96214716899343)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 98414008655923) (leaf 757673105447744466510940487698)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 99509359501333) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374837) (leaf 30239992635415)) (.fork (leaf 100609005248535) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 4210999))))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 34638576115739)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610796814962434359326) (leaf 4358463)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4309317)))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205625974773244248070))))) (.fork (.fork (.fork (leaf 4260167) (leaf 57730333745221)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 53331750395977)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4342099) (leaf 841863304062557166928214392852)) (.fork (leaf 4227413) (.fork (leaf 4325717) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348821)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348809) (leaf 53332287348761)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 70926889394269)) (.fork (leaf 53332690034775) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 866625127531762202371785605150)) (.fork (leaf 70927023611999) (.fork (leaf 4325727) (leaf 4342111))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801751228515)))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243913)) (.fork (leaf 62129454243881) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4358505) (leaf 4391273)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067)))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4260207)) (.fork (leaf 4358511) (.fork (leaf 62129856913489) (leaf 62129856716849))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 64329148555315))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 63228563054643) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)))) (.fork (.fork (leaf 4325749) (leaf 65428660084791)) (.fork (leaf 926053502972490749277473914934) (.fork (leaf 926053502972490749277473914966) (leaf 4211063)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325751) (leaf 4358519)) (.fork (leaf 4301323) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875))))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023743073) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4538757)))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4473223) (.fork (leaf 4538759) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 128106594902153)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 88520417992721)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 134704470073493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (leaf 4522391))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4571547) (leaf 103914654638235)) (.fork (leaf 121506840682651) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033818471898054197563752480)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 4538785)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 101717107876007) (leaf 4407719)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 4555175) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 96218744414351)) (.fork (leaf 105015105872015) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 4489647) (leaf 4506031))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 106114751766697) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 133602945179827)) (.fork (leaf 134702322573365) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4407735) (.fork (leaf 4522423) (leaf 4555191))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303955857593) (leaf 138001528610971)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551833775) (.fork (leaf 141304358510783) (leaf 106115691389089)))) (.fork (.fork (leaf 141300197744801) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207314800843) (leaf 1134023806189555049689116655690)) (.fork (leaf 4506059) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4489679)) (.fork (leaf 114912858284177) (.fork (leaf 1148880900271092483464258256976) (leaf 1148880900271092483464258715728))))) (.fork (.fork (.fork (leaf 4506065) (leaf 120410953392339)) (.fork (leaf 134704470319301) (.fork (leaf 117112149942357) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4522457)) (.fork (leaf 4538841) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136904835670185) (leaf 138004481728715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 4530727)) (.fork (leaf 135806129692899) (.fork (leaf 134706483716307) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 4588021) (leaf 140204444672243)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 141304358969591) (leaf 136905775554745)))) (.fork (.fork (leaf 141303956283609) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204310388927)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 141304358969537) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1335331) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 4 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 16 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1925227) (leaf 1957999)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 137998441078801) (leaf 138000454344751)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617461096501) (leaf 138000856997941)) (.fork (leaf 138000991215671) (.fork (leaf 118211794886741) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 1597451) (leaf 13422362635)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 42 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 0 16 1 (by decide)),⟨(jointC h 4 1 16 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 32 1 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (leaf 136349106503696)) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11678146606)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096)))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1597475)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13825064995)) (.fork (leaf 14362001443) (leaf 16643981347))) (.fork (.fork (leaf 16644333688) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 105565330604086)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 136351656640566)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 136352327729216)) (.fork (leaf 13423370312) (.fork (leaf 16644595832) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 136352864600136) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 136353267253326) (leaf 117661971955796)) (.fork (leaf 136353669906516) (.fork (leaf 136353804124246) (leaf 2236427)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3121291) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (leaf 4136971))) (.fork (.fork (leaf 4137099) (leaf 18858770448)) (.fork (leaf 19932512272) (.fork (leaf 20335165456) (leaf 20737818640))))) (.fork (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22348431376) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25569656848) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 33891155984)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 37 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34293809168) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2465939) (leaf 2531475)))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2891923) (leaf 3022995))))) (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2695203))))) (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168)))) (.fork (.fork (leaf 19932708904) (leaf 20872233000)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008))))) (.fork (.fork (.fork (leaf 23690805288) (leaf 24764547112)) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 28925296680)))) (.fork (.fork (leaf 30133256232) (leaf 31072780328)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 18859016238)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 59 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 26 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩,⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 20872282158) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25569902638))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 31609700398) (leaf 33891401774)) (.fork (leaf 34294054958) (.fork (leaf 18322194484) (leaf 18859065396)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩,⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 42 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 62 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 20872331316) (.fork (leaf 21543419956) (leaf 22080290868)))) (.fork (.fork (leaf 23019814964) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31072878644)))) (.fork (.fork (leaf 31609749556) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 18322210870) (leaf 19932823606)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 26 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 42 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 62 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 30133370934))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20872429632)))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 23019913280) (leaf 23691001920)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 28925493312)))) (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 31072976960))))) (.fork (.fork (.fork (leaf 31609847872) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3121347) (.fork (leaf 3285187) (leaf 3481795))))) (.fork (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 4137155) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20201406536)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 1 61 0 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 22348890184)))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672))))) (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 33891614792) (leaf 18322407502)))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 23691116622)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 30133567566)))) (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 22080553044) (leaf 23691165780))))) (.fork (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 33891713108)))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 24764923990)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 33891729494)))) (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20872888440) (.fork (leaf 21543977080) (leaf 22080847992))))) (.fork (.fork (.fork (leaf 22349283448) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 25570508920) (leaf 26912686200)))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 31073435768)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 26 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 37 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 18143619719177))) (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 25839664226311) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 4260111) (leaf 4292879)))))) (.fork (.fork (.fork (.fork (leaf 79716807745551) (leaf 79720028971021)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4342037) (leaf 30238650343447))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 31339772583959) (leaf 48934106112023))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346057)) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))))) (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85218258296859) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 52229017165851)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 4210983) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 58827026571307))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4243755)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 61026049810471)))))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 96214716899343)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 98414008655923) (leaf 757673105447744466510940487698)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 99509359501333) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))))) (.fork (.fork (.fork (.fork (leaf 4374837) (leaf 30239992635415)) (.fork (leaf 100609005248535) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 4210999))))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 34638576115739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610796814962434359326) (leaf 4358463)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4309317)))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 807196751205625974773244248070))))) (.fork (.fork (.fork (leaf 4260167) (leaf 57730333745221)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 53331750395977)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4342099) (leaf 841863304062557166928214392852)) (.fork (leaf 4227413) (.fork (leaf 4325717) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348821)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348809) (leaf 53332287348761)))))) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 70926889394269)) (.fork (leaf 53332690034775) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 866625127531762202371785605150)) (.fork (leaf 70927023611999) (.fork (leaf 4325727) (leaf 4342111))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801751228515)))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243913)) (.fork (leaf 62129454243881) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4358505) (leaf 4391273)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067)))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613)))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (leaf 906244044492244896076461097006) (leaf 4260207)) (.fork (leaf 4358511) (.fork (leaf 62129856913489) (leaf 62129856716849))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 64329148555315))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 63228563054643) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)))) (.fork (.fork (leaf 4325749) (leaf 65428660084791)) (.fork (leaf 926053502972490749277473914934) (.fork (leaf 926053502972490749277473914966) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4325751) (leaf 4358519)) (.fork (leaf 4301323) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875))))) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023743073) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4538757)))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4473223) (.fork (leaf 4538759) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 128106594902153)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 88520417992721)))))) (.fork (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 134704470073493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (leaf 4522391))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4571547) (leaf 103914654638235)) (.fork (leaf 121506840682651) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033818471898054197563752480)))))) (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 4538785)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 101717107876007) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 4555175) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))))) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 96218744414351)) (.fork (leaf 105015105872015) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 4489647) (leaf 4506031))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 106114751766697) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 133602945179827)) (.fork (leaf 134702322573365) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 4407735) (.fork (leaf 4522423) (leaf 4555191))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303955857593) (leaf 138001528610971)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551833775) (.fork (leaf 141304358510783) (leaf 106115691389089)))) (.fork (.fork (leaf 141300197744801) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977)))))) (.fork (.fork (.fork (.fork (leaf 129207314800843) (leaf 1134023806189555049689116655690)) (.fork (leaf 4506059) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4489679)) (.fork (leaf 114912858284177) (.fork (leaf 1148880900271092483464258256976) (leaf 1148880900271092483464258715728))))) (.fork (.fork (.fork (leaf 4506065) (leaf 120410953392339)) (.fork (leaf 134704470319301) (.fork (leaf 117112149942357) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4522457)) (.fork (leaf 4538841) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136904835670185) (leaf 138004481728715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 4530727)) (.fork (leaf 135806129692899) (.fork (leaf 134706483716307) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 4588021) (leaf 140204444672243)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310421687)) (.fork (leaf 140204310192311) (.fork (leaf 141304358969591) (leaf 136905775554745)))) (.fork (.fork (leaf 141303956283609) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204310388927)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 141304358969537) (.fork (leaf 1089541) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1335331) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1925227) (leaf 1957999)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 137998441078801) (leaf 138000454344751)))))) (.fork (.fork (.fork (.fork (leaf 100617461096501) (leaf 138000856997941)) (.fork (leaf 138000991215671) (.fork (leaf 118211794886741) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 1597451) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (leaf 136349106503696)) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096)))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1597475)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13825064995)) (.fork (leaf 14362001443) (leaf 16643981347))) (.fork (.fork (leaf 16644333688) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 105565330604086)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 136351656640566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 136352327729216)) (.fork (leaf 13423370312) (.fork (leaf 16644595832) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 136352864600136) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 136353267253326) (leaf 117661971955796)) (.fork (leaf 136353669906516) (.fork (leaf 136353804124246) (leaf 2236427)))))) (.fork (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3121291) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3580043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (leaf 4136971))) (.fork (.fork (leaf 4137099) (leaf 18858770448)) (.fork (leaf 19932512272) (.fork (leaf 20335165456) (leaf 20737818640))))) (.fork (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22348431376) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25569656848) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 33891155984)))))) (.fork (.fork (.fork (.fork (leaf 34293809168) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2465939) (leaf 2531475)))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2891923) (leaf 3022995))))) (.fork (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 4137107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2695203))))) (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067)))))) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168)))) (.fork (.fork (leaf 19932708904) (leaf 20872233000)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008))))) (.fork (.fork (.fork (leaf 23690805288) (leaf 24764547112)) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 28925296680)))) (.fork (.fork (leaf 30133256232) (leaf 31072780328)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 18859016238))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 20872282158) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25569902638))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 31609700398) (leaf 33891401774)) (.fork (leaf 34294054958) (.fork (leaf 18322194484) (leaf 18859065396)))))) (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 20872331316) (.fork (leaf 21543419956) (leaf 22080290868)))) (.fork (.fork (leaf 23019814964) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31072878644)))) (.fork (.fork (leaf 31609749556) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 18322210870) (leaf 19932823606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 30133370934))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20872429632)))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 23019913280) (leaf 23691001920)))))) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 28925493312)))) (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 31072976960))))) (.fork (.fork (.fork (leaf 31609847872) (leaf 33891549248)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3121347) (.fork (leaf 3285187) (leaf 3481795))))) (.fork (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 4137155) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20201406536)))))) (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 22348890184)))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672))))) (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (.fork (leaf 33891614792) (leaf 18322407502)))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 23691116622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 30133567566)))) (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 22080553044) (leaf 23691165780))))) (.fork (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 33891713108)))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 24764923990)))))) (.fork (.fork (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 33891729494)))) (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20872888440) (.fork (leaf 21543977080) (leaf 22080847992))))) (.fork (.fork (.fork (leaf 22349283448) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 25570508920) (leaf 26912686200)))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 31073435768))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,244597423605445758851319034609527066626,1862084285640941804983915515910,244597423575720689470342858365197520903,2416681423240792168138723168311,312389269533495926504506357522828562504,15659842670925289361162544214577226,291121621571191648023484479724003725387,186104251986542214890497141950568992851,186104251986539797038821883895200616532,43974660955555465882030788471492728,204715715923834479875035254791665913979,252573765106094788093570493781053444222,180786690887054981592196098807461843107,22717804197570936019325552790081707,2795589178279578608743152335584827031729545696354209435823,43567507215594198805125342282715313,42512821916204311943080085215842482,225985959915699185630443369616426799283,3763488851832612090560235606203,2341300876828104719811335405163223560130748,32886730854116157514563312765433374896712696565952,252573765135816229811517976824885186757,244597423605431251298329449129104019654,2177945403340812686520137377560824216293575,22717804196366732980586534314741963,281815159094122286975633414628268478681,334986226591506927531424742891830644954,3437788159927086434575313462555602925589388786316353444901896816726311,36348613619248819020206102291976491,43567269502090665129625028923593006,1039012195988078934950179925969026112936329031582755468521305735510566109124133022199617524128,252573765581478272060221599536183153058,8511596062155553394010586049489179151253968597717762048963237312109430524143169186267095684452800,186104251986542214742670987781759832514,1889944027835299236051828046804392401461999103808556699766105016325246565820961228,196739373710084838569004015051107209677,233962301535226727747133575536386150863,180786691055414826934773596026428461520,180786691055414826935007800800579949010,11927294927238540269061495019966934,281811994949073091083036218040371122647,34400878286054996355003299541553626,139864740315,145237709276,110339658206,281815159004971260743622292214492959200,24989711405599679413259709092336098,147387617763,42269670743487100654289191162679781,244597423605445758851427121000583959014,2308629782568823610469485178274284269998567,2951377208353343733151826252264,149531234793,129667011050,139865002475,149533528556,129667797486,146311647727,146312696304,281811264772426257750606996552715342322,142013272563,25963385923326578785330459764068853,285803329829589708031888176537700602359,1287211731688800043706501192404475069912759643485245945,3288099320137791868688260272634,3288099321908733349556975440379,3268289863133344097525284803068,26854801702185222375792807223038462,232140322929415510847558143]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 27318896379431686183158365745075591122400773726449696781266409976345519533337436849203481684924310784170471555817821512003179579172636799868730180144674278376096181831881504472025548649944216710969509334416505932207430514223265937657558853280063193456280840137332791521651103202983835850589805402350880357728456764567687760623939107608478281594124147789754277584667822436507296229195289435665168245881926249662315555896086524740068190029857286549659240589059608268735589929943788138690369471414578211537858100814709356400557492276947755799429566201700926742650263665325804550204701915175681678670182589983552212209440909488957066393122496744737709814286633237867718010242898876961458692416846953904245729273527601235000008579526853588893133003653438699664951252820421005023949490528266820082413005663992210304029622321314704076363649271858454040501507544734627478402889492020275965818047150128461039333310401055573603790849167520850524343336844339598103679257969539321895677024803202211027897596115227151689175905557980917820712042488513362933834693542812069563222048424758293912956526160549612164635296380608776801811625790877463998529865686726711581379891282016184726502850240056798916733831937860534442935518123563101539411426868792669542834133448401483772587770611245142347160168729637530099888988813344376465949405079695687137432650933500130833892284777441926829738180122909457660936446136974005632449562283704795935779398574905190237875095339580036714268038812421627893031978538865233383238558661858272444874640054297895092926359607573952067489503114175211665183784151770795536653488653638602149574686041774342498123623284702926870383107806760963637891191089348921349754951243990946985997123915779013709218930429649950387296848252098863249594091534011028819447083454506068221995064789042874290600301159039224479042260438606705546517352727141339679275250287817329814913828870529730766807212669737768801054045217749712887518325587812894695552210987170133548733754303103784630058604409610629559753447449817241355084979899433849685073987051941098085046601117701524429529716250602530487415547580156595624668582385978852653348830244218820735998428540907136258127862751643944461061973452387964035313529860015447718659589643708584902292854897250745279217723607163281225534697523386843885480463722302613319887393315329357433737695786008769111475951474023227978357674258825727204167803378267948457490301430306180942362813947362213021273646973093616311203919341113308396640367429625874176694455606009502234214979576353021655722546912161260274530516137589521184684709341181794946981999955294435667935619122091055478657122175256705124466336074199794911067557022906104414638125008676563942699611386073647783775175016971232095636745640959029864153275786086481055970977281025710606249679156599526067326706986900088147613819290012574479363173010666361471799264223173532651522946495401329635172552145775289773975668386894373369259142976982420756786171279673541941810671203616692115253766244726413947105058354845164180414157252899396400585958)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [28337441763843861025280,212692057929625910616795628322530791938,233962301564951795799709967101868380676,3169281252668872079474821173772,196739374274607258476056057037340283411,25962752094399687139706233443357207,212692057335377215059369014069516309018,24015492156778941549673108508283420,3624840776063483376198047175265,225985960004859882678661500509356692066,24015492156778941693797094019338851,265862476112590165051119559366939251301,1644360053834124851057981014944967000494694,196739374185455023761037313553412002410,24016036828635119678110564402598509,334986226650931676194581820187061523090,281815159004983351034998308820271501971,34401264525765547754731697400451750,26936109646286007343011323707789992,220668399459944399538034935507264639659,186104252075671479867369263687937561260,43162096766047774152942870219264685,2308641084901010426155525582032168899842734,244597423605431251298635693903765213960,220668398865760987745790957904384791502,43242750948432238402841872903017424,180786690857339584946068513693184037841,66265298808847388578794,285803329997958015855437189731939980268,4199373111202938668743448073197,7449854708278009963935896029885151469382265122247086429371861706185267800341441605413427161586125817071637486,7449854708278009963919981686320038296833292890306388162488647109359752673383346758152846057681724749054579695,7523246663989692252309432380800857984745492554837835374671132144555397191845175916953263043160441209487463408,7082894929719598522068218221938264600856284785392523740156488841734579855846896780187460814630168817398027249,204715715329584574506237204186199102451,265862476172014914599720371986606068724,244597423575720690355786573903255999477,297767842154862020708585894520412967927,244597423575720689470342787995647120376,25962722349988821341376621411570683,1414231471250302126568359887894363933478003391298019748403628837707261319493623579212784889694520421641194731018614000743292206158845,138792768510,244597423605431250412885733591045542911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11423509050543616671625186620415737966967727920920436731415325985790810176230613549981346904542212950114410794620791542251432192770939376843439010370841031533184302500462186964205643571503406645372421552186691285621324254034713163965544076068597417670409068099536107119359307013243154615929839764933028235894795737986203597554307974700465722226134090860274880090025242412188082989186534864066326749614209296180256627925197522239863666619325444955521775506293017302192799707786722326935259906439388801156868608976528462940912519829925982848395652255512281129491563483698338856820338529442397568436694445042321914926172373440174139176050967416007850809187247193799896951289271811129990045731844045812408344574820028096895745424829030137053298182732713313395833444858918400466892590984074536704804850531888006769577187979612611172857570453527310046540564563956748286816664692431170158035282451466773058024267870579020393900411952780402388097935197872645105836543087100997573951004736781602622977819620602597472781034787870630599654248908834319343048114557808728376764098538764959638141273231026614623728835395671335910420635972430922289743815277926451657065958558485424517328529862206496462420903515694846882074733601673232020190430973524628017299998214740464442498902909349088089312050979721447850248912213169496142639468907976007517549034297136412884288654896221601043509875828758596456788641879975584745269586902471635272460518564657328004131338307251926602447165850825470069973513671558892041821861577263337219780160156745160750296831596813765140211846645457738749934752515224661037965278703033809238395458982907489043851534714503892440407708324550916617676724859689592580706888803364985339340439555244924910863308765718472286837835100067389086781055372650495458136932574748286091035723972846441182850639852306679434957514978714851267684662846664226063861064167320328727548550246109592075980043110102571337576421916220506797939193264576913525072139994614880886499541795036616470234574786261217061614477764438695238211381372409019000908222024184125321152622320907051638222075700281654187681751611292027261576237419805504955844427474955122669738743659482969162115556907078452827305373767680486953038139635526162505500604925277999720245958993248951786905051048138980723033681623261576280446776682524893348049111281393348241472934746835984521675797005557797897239116250933604388695523467175747582330211267701447872564378058443093373180550660425301855663091312504647544278638093741238766460143773609809365816078656864864563760545522259110448185355625705154886459465080450436093147385542864574611130362979913435119925830897285356982387793267022932277395502756267236867231670361498174532405690862076340459422498489134446778854966318197408208476533460945846388518689085498686048378596144807536748916700003663497243596178795670121974000561385369775980500252946498679341368981548205736499295514977424497554870286339859807971271818107435217460736335051338325896634497694199348464739048108646438419358939085165297297688131820168282064203345563184)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [244597423605431250413191978365706736640,2911758290802637286683556647937,289791500535351403257753963260164871172,21073691118513079383497832535123287628247181853351323602767050017307939946805442595087926223686378029517510366464853653165062,285803329829589708179498160130666992647,244597423575720689470342842972034733065,180786691213871151963536491380830639119,40891863459700451058728490971698193,34887794776707811614253449079100437,3961659608259324773984574608410,285803329997958016003047179914728379419,42594189297145527381072347183256605,35374632025900666463176820036080671,244597423605431251298329449129104020516,10220401036394016349951821206711519535865985690574732317429510374015890350335943997627246195284820756604752934,44542568424457712653901311507502120,41945152189828673927506035142104108,909406092319093013173825889443364049906407823523729023741289930341766683762615571063579841025600091427887,30830530399281991810323858977592374,4199313873395037688543783949369,10073617124970651773208728669412185971655005531267962325510304688295127286266280969910765007885772712665257019,291121621541477460303176515840265360445,244597423605431250412831681599424074814,2674044785497858175912212894783,676029001627726473839623415891965035950437049098544658358889003047240078064345600822682097879874680487831423049372743,265862475865002157194043504385235358793,10000225169258969484849118947727111880805782743139578988307728091093273898020739509668883080519376950966457423,4199373112531194322840518399059,42837340469862738669863241236419674,43486615319706200879726026239841374,10055269136042731201127778649214361967384900302879617735277430223238560047046863145062563525794019967443768419,10128661091754413489499324917864028749490390382533002731237033066098941579081694658920804119493543989413516388,45434994447018386152554990564086886,138791064679,138791326824,138790802537,138791982186,138793423979,41944676733798531495709248820712556,41944914447302065171209562179834989,139867362414,139865527408,139865789553,42269195287456958222492404841288818,42269433000960491897992718200411251,5159862238438462143571863868532,145238496373,145237447798,145239020663,145240331384,145236661369,145236923514,145237972091,9926833213547287196465636132112852407444025371961192333591099002574364222196617942194283820486724668725761148,9926833213547287196477572679077445098700292663486193992348125248232892365985907995810642486819852928996709501,10000225169258969484837182400762519189549515451614577329550701845434745754231449456052524414186248690695509119,44218049870799285927118155486925952,140937827458,140938351747,140939400324,140940448901,42593713841115384949275560861865094,142011307143,142012093576,142013011081,142013207690,142014452875,42918232394773811676058716882441356,42918707850803954107855503203832973,143087670414,143085311119,143086883984,143085048977,143085180050,143086752915,143086949524,143087015061,143087211670,143087604887,43242988661935772078342186262140056,144159052953,144159970458,144158790811,144159577245,144160363678,147384931487,147385390240,147386438817,147384997026,147386045603,148458673317,148457952422,148458738855,148459787432,148458935465,148460049578,10147009080682334061580274938061852753760495610921347321469907531155508818301112483769005601585296734635005099,149531694252,149532218541,149534053550,150607008945,150606222514,10293792992105698638323367475361186317971475770228117313389113216876271882370775511485486788984344778574501043,10293792992105698638335304022325779009227743061753118972146139462534800026160065565101845455317473038845449396,42269848960903835281478738002482357,42594367514562262008261894023058614,43567923175537542188611362084787383,43162037289307330768059620097660088,42513000181990477314493308056507577,8762595218031459531729811590747322,42269611266746657269405941041075387,132931562292566370073920231939003258044,44217594224227918884573400583509181,45191149885203199064922868645237950,44542132587345121000604190248211647,45191169694661974454170502289364160,34401264526974030852492955592594625,25963197756440607443559670334100674,909406092319093013175768558335589778977327285430552542647932337180818823283867383473318745310805299926211,26936753373896771997326899487872196,30830976061325863755319075576124613,2931508511770125558515583161542,2931578632419250345192301827271,26936753365434291260024493385880776,29858083932583091976360202806531273,37159692081219339868212979138925770,3169281252668908119266956416203,3169281252668872081673844430028,4437086614293784211702045217997,4437010451524426632295009490126,4437086614293820249297304687823,30830500677841897104213320446416080,3763492480381300689683561190609,4516285764802221305012859180243,4516285765982939033117443495124,4516285765982939033116906624213,3941850147122770305940413682902,4674732419752592854441660257495,3466384448673483194015612343512,3704068939906147500674024936665,2733473164185317259833700914394,4952064842608042356492755145947,2931567749578026538715247285468,2931509719957967308410813945053,3248480404358026903089242707166,3248480404358026903088705836255,216680227991626146631373964474400740576,3347527697054273456135469602017,3684254645279851767947855533282,5051104882929962842485103203555,3565412399737351657696087250148,4516285765982812925730270483685,4516285765982939033117445461222,3704068939906147500674023888104,3288099321908733349558586053865,4199315081582879438439014733034,4199373110022220940639400629483,4199373111202938668743985861868,4120135273887592216790255015150,4595523601084369933857033032943,4437086614293820240499064182000,4437086614293820249297305212145,4437086614293820249295157204210,4595523601084369933857034867956,2931567749577900431328611144950,2931567749578026538715785073911,2931567749578026538715784156408,2931567748397308810611199841529,3248480404358026903089244673274,4496476307207549781085215986939,4496476307207441694694159095036,34400878289681773813847194585011455,24014927634359034497631122274653440,25962603507745050016945417319617793,281816538684205374286563181400411247874,24015492156778941549673108507727107,26936159182022499016046890506032388,36348613544294680262278551577203973,34400789156790314666822143133881606,36348603640773628055414814773613831,4437085405367964597072870511880,265862394982951749853871815225852302601,4199373111055364716153771660554,2931530272877618485211369182475,24015403004544226530929624579446028,24015492193046716318264766279849229,34401264525766285732600836907078926,28559851261624356414445016544875791,36348613619248818930118715507741968,40891863459698679883016460899718417,2572472060064459054540293166612693516137523563335247543087335562416772107527151149831785125731165755069877715353498391826,157130338340917974085266258838436898182709917422867,26936753373896771997313703469290773,354244615838900883189965544579389297943,2341300877963929563555027906908830953805080,265862394982955378107340423002442962201,34401264525766285750615235419706651,314022468269600731415682262698011009156222100746736367588400076299716103990453058087733946875717118051400500386043167,2003742094175692808218062955834783149036832,36347989618887365047954577283880226,3288206918668078472369946367269,26936753373896771997313699174061351,81320617685379376713475020142393030522971384842531743562210807703930770200015765302180808972161541806047570793769,366249468353115023082128180283674592743525288657275840976714264033810208624238463277200262148050510706679622752651786529403933997,307072357441409075894304606987517105455,36997412993724048735567014506140977,149835186243693995492240747863272672348704018692153585228081455050745089192623067313603579575844050227,30830530399283615249872336041448757,3479275619725248328983523385117586881175983415,2003742097826675095729135023214598039180600,163707363415856724000925370810305104239307542402363,19983776343617473274592404213491803012799567167,1341079759840499971006083916684386130050996685400184128,36348613544294680244246560344675649,36348613544294975356125141701793091,25962752094399687247816819930993988,2341268975356205881830385713793776831862085,82523071487759579326154434207949119199799044731567064856896082396893980893405187320898645178982419726459715294534,21073691116048950800520832069875272875904023024765030822513066320389361700686043844414794710148562300656177233928558863291722,36348613619248818930129712503493965,110356576607101797108096338201424233487612941473102,84326752191329883245173555306283330036823568929128654517599281863030717424693206605478766009741922090388241356112,2880193821469335973430541766318724724397393,25962752094399687139712835882325330,1807694919825183778149272961109041494791509,265862394982955378107502585576793052502,55660805509654696436816868863805648613869297501200990381335310990289409370,30830530399283615249887734573471067,2572472060064514138823849986765058689973678073585520355598310524143660885336933289623708749244361063616333275624405833054,2572472060064569182789266316248185658742916396453052271920366423774849720161413254183098275607377677321826494315923346783,2572472060064532486816332523574019359314871899141883636227565343351478657504581810730660813635209012912014012507756795233,26936159168723281982628836965651812,334986226650931676194563843172215821670,1287211731689061386546065902521368541196404962178274664,82372764762462053999659143498704683102881005122447344053293794537893125573119495532261868755455838217369328653673,26936109645077081523396694264649066,8141604095638547892120304075643675190909192072249525736816,84326752191329883245145026358583849014568109292598779401753979332609926718000716949287813363978435077650136536434,5620408538847735341439116704470729969573631348,5620457541502819598447302273178389679642318197,2068999877609126981555367684919829447742838,29858083936209868948762554017289592,28559851265248772599960081387230587,8422298121457800284860874171759276065537746030591801575176266969595070959271861961716710315979610478616876412,26286993318060046824709804441834877,204715715834672574343773432228915320190,204715715923870747649659740058528388481,4516285765982921018718397142404,3288099320875715681430851163525,43486476661956663344217073532376454,34401432944849288871359028661458312,34238985495089327422093531833013641,83124298388949680632465612293027708456551759827557719627951846355185435697142037426234399476805433501697785828747,233962301564951795799709984695933474188,233962301564951795799655930503409702285,34401264526974030852426960467105166,334986226650931676194581820187061523856,24014927625896553688260121381279124,265862476172013705378482625205320029589,212690516020761455292179093841878455702,751327671079381300143742187551609514912241527158019479,36348613619248819002193903611188633,244597423605431250855607527588131935643,34401264547527393225536329593558428,36997412994932236667391094057833886,180786690887019922300633359198328100256,36997412994933269703086823031707041,24014927634359181999515117696554403,36348613619248819020208301852235172,36348613619248819020188510105638309,2003742097988934372558052716160285760001446,5268825141150053860269454464423,41378651200962255605622576806565288,41378651200962255191273814338540969,40891873363221060705815666282468779,334986226650931676047007904981048890797,24015403004543931401038843735184814,676029001627726473839857125031519609495451519447636404928819024442754003976198633561715434311413763082367346980001199,36348603708474949747400941826479536,334986226591506925169971285479365809585,204326360589842510739273454702553683816215928206018200383978716555221908206720149136039380360938489408846231878009690457089890365154068108724,41378651200962255605637966211028405,676029001627726473840057373816136769804978307726018192330810158846110841423439742870966312897053318212529252802336182,36997412993724048735567014504175032,45191318289781158529746954191279546,297767842154857183824535649307485181371,2439425823195878592472441344927449115694527,36348613619257083251618719209002433,2931567749430542671314674816450,297767842768954025997386648549674227139,334986226591506925170187438473491518916,36348613619257083251634114519373254,36348613611995263976402144514282952,30830530399283615249898732911465929,30830530399283615051696364278158794,40891873363218994166038851971880395,334985658634503496390561780943600489932,21073691116048048794999070906147090994556724556208291051331373745293974019938530533023163269300312152634319410034355246044622,85178064500997042872472319033092063620190626613237173457098193,159521477289350709563507209665319048659,22150768283195457215260247317845461,1306799943495942995746915723315762636002775,233962301535226727747097546739365713368,245260739499398512666779906751748642266,446096283949101959950210525,353583896776798888393265819896591226335,52093929536524157818339,9927160217373637706243753327088326518078113203194576426559582950724705338670839487954362315144184707619591652,28559851247114885305742838762870247,137187071464,2814898825899734948486219871193763530479081,244597423605431251003613933501154858474,28559851264039846780347651235780076,289791500574969112473386972039515608559,446104400660633770826765808,29938074632308680851132003371259380,24014917722375353907459193165092342,269408099157023010857464874322448136472502234062624248,312389269503781738784198393634795230714,285803329829580036330057194135986017788,36347989618887069809970807240136190,993845963730354090201404722357371198965458054798218751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 48284825687212043542999734755407072515130942945184089803033630436474947019819837977622872419815014776507740293198252020944701096900269982990402178755481279721857100235571298394131369442810672236634199984830159823605492990474003162688717439095406595189825365973276921261481248836484027439808330453449130542565235740238242936959282171919127429296703505600907882752213634450147552352044077233035035665103308017137191640318680523561227802092426181903279450654191601315272361032787201373019110074460776405462202667455554607485410837988528143962377712439472768018431296124602683706655293897321414749676487930648649682802975626571231243690177432587600570033614673443088726205155353563782623821686104540892882301476485710336707431909924706141908729243902259852936074162671347084808531339270012830115164791285512826386963032125994607165648146795381019859300093522119520966408218927056161100924879607184721911393786711097974709380417084445707953225575922663120168930795517128767542525496461592899830592879828670328444208693288014306451986035743284898503164317301792501147192225901338156398815523413721838385984271804444056350877945127878051331679101839505009712549748973615454735611315409119319312942034007481965779519416158003001021767492326451791940340402063049704252412511597127387200391844113986138697417500094962094992535169620551266929229155419484749391975035334201292980386004615054091313583880618072772770246392379185454017959297202283551653795668999739564683738317072585253743403290750450038864480358164975503174089635301158594963566602644342935289778024964251605652710868298693451832267299513095047716309880082534552627799344717495639262701454708431135735248113438933534084376644496721784173353588424785904132304513761263709779629712034906686716766206485050325542365879074314327620169054328232864778504861350229182464744451452781137643191207940606116505154462823890473086641753152385829097869228505629315063797899385039220403214837035699905278475830531773489217225950895703952021372023237502179398010696882280237823536286151241069645186990258132797792330264760022865541953194532111211025057039816209873662208004925854350059840406886745392085261445978312326305602381625549501094360048578761413344362653185847814074089017182595098541750207971290962344184865860755835256892599868985412887982118532609525801270484296602196129490736181297409994652237432055094599142719167105806971074221936893917906521578129389146138641079608807206643559276684867051084701442569451268757207079791270431180729215251997585152192988425312830419980190355908804688349350860211468220142283017093992001905182288112319160412581809795572804035094636921124554079663911304523615603134427017479288381087365254720061485720275845108067709233380827253611911819088027174214897039108896863858145003491924157773936313797507456835210848527301027544719477398384248633020874762755653465595031154092677884407874687356350500866270980827656462058779320063627005247420755706563378231786399596038992528150961280645552326398600611467445346001949880009567934597881276555774030229551432918608955188355977430036468107460362117135629257714131375017632929133810532797935379109313755076805176203514059312346474360839803043671617319755723818900909729101763924704211194868618245458505460140758410810379211630752523283237468307966389865240807263174808905181342858753462128952608248992439401993279017340356997986983203987170497445462017684858568897944399737823232042390511229997999255360147194186173060417379686504830791323326655689788369825391143734509723792360522838484005604737401550574301686771226292379649814153572011511852828254636083729044402455460017110112295627275349058237344381613159318748521987157598671604666324950618064382949731792507291070780115560257740423554073285626671059111017584010565494340349650826300076292082169221849282299366655372517404817615700941398885881515479195952309324492443220925306625568067125429513239299142460689452507386011579741793350343297614184267105889085719225214484520541149577929885076864396328452457418565652453053993184037720296514516015750708212419098664839122448160422032265944331416868136891080272397306800421229143526793250370602924054716428281687766884317889708579729013824944548447534416552851585515436326956373585871710221473420651183476734826119144839288161327527350829691274704828588260005174442255318157885016638472)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [121319087369427989526499044688662689905019254314496,4437085413632196007489959269889,334986226591504509679803576414528869890,186104251986539796595883853344057595405,29858083936209869543314678160561684,265862394982954168886535065768265520661,334986226591506925170187458264700818966,206045106109543777319787973784808134170,22717804196362452921568692107744796,24015403000916416018380011912566301,180786690857339584946068513695331816990,22068687852419423748623281525495330,24016086405474498940258565040117293,1101598100833398757870815965617958307343295824754349614,3044563959822277381432376376314139365323396624910492508627440575706631055117917317019968658614100481059965730788231855151321819747890,30830530399283615249872344632399411,34401432907372293315395946845312573,24014917718748576448615305640973886,24014927625896258540359344638301762,244597423605445758851427173776336655939,200728924847881181770702995869718222404,269408099157033899893044085076450046244453651451057737,22717804197571231167230731606038091,3288119872614595078127415236176,24989711416483701102559725712348754,36348613611995264102518327780742740,4437086614293820233901189404249,354245183993957794326849152608494523995,180789044280397931634582743388680099421,186104251976621769467129513556234737247,24014897915335315691232747059418723,4437085413632196022885269640804,24014917721167018437698118224189029,1611636444846032052761212015524481206031978,36997412994933269685059215350306411,348267877318712142683245419468543039085,351586159847331051444157930458828609134,334986226650931677965451300632585311860,314022468269600731415682262698011009156222100746736367588400076299716103990453058087733946875717118051400500386043509,34401432944848993723449451261204086,4199393661761154389335370634872,354245183993957793293813470082250151546,186104252075673897719044521743305938555,138078713597985306398946061387249748870253659806493839664349377957737035738324853218854584694425622144,41468604950067456087688,233962301564917944991317048532981880458,220660610242190476886619678899851105932,10691527065739337668168565762784534715551985237901076338319,14385576708220513439733020028974410827913755736931557255313322873734821064684055077821919273260694,117846644393742446098292900077358521790203679112068217914884565502391111691132426152330493869204543131,25962752021862366931282220647487138,2931567749135250637747737106088,186104252075671479424431233136794539689,186104252075673897571218367574496777898,206045106109574001498440136028421133995,233962301564954213651421278132237014701,281815159004974888111431000675795244718,204715715834672573900997489475398571695,244597424051107799771622916636940867248,186104251976621769467129513556235032242,41378651200962697913131583367780019,334986226591490000061138881075369219764,233962301564951795799818071074105235126,334986226591490000208748862462601467575,34401264547528721481181629229078200,26449272401929003310474641363015353,36348613544294975410161736666748603,28559851261621995177147189905331902,314022468269587286931188130690026063981631294352447209849528266896578626407122943094700332730855194710678432049632959,334986226650931673685770576366206195392,41378651200961074599653096927499969,244597424645315391850912349342062253764,40891873363221060489669272447751878,24014927624687332720740317417150152,30831689114788491990253233103574734,233962301564917944991317063940371912402,2177923469780758495919401224712934495098582,157130338079581116289985518898565199675111931025112,25962603507745050016945417319388889,2896650335486922270927977336381814061733594,29858083932583091976322824780814043,265862394982954168886372903193915430620,30830530399281401352353118770599646,25962722349988821341376621411342047,3169277630613869768457377847009,172635677642859146309614244127729972250600914167686979113492279691538456857523508933984311361161240431720666925257693926258743010,34401264525766285696563237355788003,265862475835275876673440246468148991717,212690516020761455144461021662589785830,354244615838900884223001227105633670889,2341300879343272075559443289259857728181996,5620277838513471104152997434859958932336875245,334986226650931677965757481639330191086,307072357213619646037375237847322662639,334985658634503496242735626774791329520,34401264547527393171484336630306545,82973991663652155305978473209194098786727271845838917251684722807034319551270858306666155590431358206915440121590,180786691055414826935007816193742739191,42269383506330724898931301593290488,2814891514334511264904423498508034680887033,2814873565942712498890772699196012143679226,36997581374121425610610668426499836,26936109651121710621469832621758213,36997581370494795833821169830860551,2177924133907869592566920800272141586536200,343610791803286033674377261040223229706,186104251956814728838563429157848749835,37971087498152025915734948577941260,22068687892318255800852101250422541,359054658098656165780100881,10000225169258969484849119372819338111370862761891476080407303094580938518087405718029901221617431192270903059,54455112777958980425492,21905774882800077508576728058009366,32291636405231357677767748917237527,23853123972658047252902510973785880,36835133924361464179372770690438937,36835133924361464071286379633547034,3288105366537777359709937375004,4199373111055454801342875604765,29858083936209869489209903001540384,29858083932583092084409215837706017,4437086614293658086721343985443,24016086405474351366305971874010916,3169281252668745956693143197477,2931508511770089520916028692262,29858083932583092084461992395839271,36348613619248818930112118437975848,32453915507237153225034192329905961,5199430377267353556949168985898,5397655544949697129464526444331,5516497788721093635854842369836,5516500206867916803487610148653,5318272621038750063339484911407,36348603708474949819458535864702771,2931508511032147689380639905588,4199393669877974005338281744181,37484418629358319153686245968123702,34401432944849288853340232105465657,37484250253795169691344663130609466,244597423595527730689204753122020726587,2439425823195492343089745482477069460215612,2572472060064569189516703133529696893611156228504463521573131636494021983251141667994077532429911204255287763359743711037,35374988619123491063346348387079999,2572472060064459081420785022723033568671475165552769903726973128914259730421212591358994918432690626034416737247459120961,19983776343622017019636671540078572498660529987,163706025371154781616953599482190788302644208736068,44708187054823611216080100132284496184014919655181708558836335163417796944015168843741492126971042283452500653830522202593093,157130338340949876287351654427621723573700173141830,993848156205877428237179536917616913653569662451259207,45367538330290874708953957050151227476238613777293534409932940803643585203574655615463670774055068418460367666290619796526920,157130338340921962499440171194290743612240146372426,14585825492838098759957553313927806338657759285902493452495858024468154163975990129386571968911182,14185327923602928119508486744021015317169752187960621058130787723001487965392120026257266577610575,43829788191502278694736,27422946905149825990960749471700818,26773830569670458164952863059580756,8762981469831269181649889574098773,42269591506855611425834572349282134,38332820833690675181505822930259948693128080408081713117545321854974745359402161744335265832315415355340917675864,28559851247114885305709853414299482,5538237673780988767112040486387421138411739067330555076666822432015802325830607144764366914891721982426179522100419729243,45369243023613859815032017355263182691729675466753106215070377392806909369892374534735088538123592026262546375012392259131228,1269252069309309763796052773776183699364047160143353693,374362029834105052669504264682846838672287531831586057112041224293561640258072407515087784248482913158636194941720126217376601950,13069576964273974769410437655799813804353867107354575738720,3044563959822368183357009003170361432493471021734811320769877618923445448774718599612956375556919028997229567188388303483667155621729,137184647025,135574296434,219331625674938510949800492043285403507,233962301564937288689856594746522212213,388070205934956382462777208,26936159162678652884555691091957626,200727545039833596032168960623320176507,366249468353115023082128180285588770908281341122700068075175915357802798262961638593521624875189510229274986219768205298559457151,186104251986503528821133269484504782720,838184349303914515473806082220227423812028689044084609,34401264581377316174745946485430146,3495972896744041673226151106435,1269252068551100783196499670836183197638786271361996677,2703710616775713404783830341511,2003742097826675095729134933127210449934216,37159692092101738279995128829876106,4595523601084369933840924710795,4595523601084369933855957096332,314022468269596251652691393212033148746546493990737925832367685555626014397449200577903949991433439705258384045479821,13069576964274287034289060568319288050555597470766064572302,12176773166748799625150492976980727700895405969,34401264526974473574346326309705619,180786691213895330036846605238414874517,1481004571746467187767210688394810408146838,26936278024267008336379222115620759,4516285765540217175348414257049,1524566032273575561013901165051739356895130,1595471651057511637145781069908116348316134054427727771,2814859607020515796908202152946818590283676,46360826976799232713441962241871648419591991000136350395320853206207897987196741662074597612128827598473983584721801844987805,24015403004543193477223899436586911,343610791872621557239770770623390914464,60668532072385669860122312584503814840510898967031093661898657,877108569188086326858592598543887985618277684290802119848149227428,2341268975356205881830385299460412090521510,36997412991305459208547197675345831,81320617685379376713466871998487677757238888683305090828144243056434979022728875825164567820014864332096721229736,4516285765835365080527230212010,4437085405367838472092169279404,244597423605431251003613896115611932589,94768633774,2003742094175692808221605343241459750705071,134829235715175826989186813722765879493314447218613,334986226650931673685770582966497187766,9171381261204932511828412091348095080017296630266249025473,334986226650931677965757549813882951618,26611551472501989533882590584608707,334986226591489999765774803113902610372,25962722369331634455210688206870469,5885453406939128413520407014505542391648959612056645474246,334986145461851585159093107324897466312,29207858385902382419451273006028745,30912175020749988866352323087865803,334986226650931676194527776991533078476,1530005232583052626827539876662878144665551,2572472061417513210522999951896396929642253611641727437209960018787894049423875885481461613406906760374305838009833068497,43243523518530599723453031593023442,1921986594551649649267268345641602916653013,43244315818292581986897891318306774,30912175009865967177052306467854295,42269215117469833962630544577697752,186104251986525289929022537142123075545,110715528933511044834394358320855095165261975754718,44706482361500626073315029974812261462754194298922781890087541981229610032579574420996000875132501505237227196441603424229344,196739779833645886687998519554444138465,120541452258,446097317110909466358945764,368966821544823438729231606572378347302313424045759721639514461161003049161705645842024221623700308727131215744664749918723872742,16227710442316818661999646230484968,40288013329350044784617,186104251976636276576748716324217427946,552897732263993728489503498366591467111603604379086454180337804491458121548860835612177676817059729186339241148389357,281815159004983350592168292084633475054,170161873499202369722333742637078222832,5659072544369659131761298283081837833374088457683834466796108429050729796780448847590030445686218320089227094126359582712,34401264578959464535507890432219132,2297891170954439507351533885437,34401264525765547826800286557706238,46361069063957217483524482387343606041142120683210006083777039723065922952035368946126729331555984165877153866136072057100287]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 216905621198035435091720332202016362190649323205478115829574919301595228942947179924343208157981563933514440470375971130317227836043145895036903474043915966541266951422705069627475084193748597048690342171407482455665373568667635044994325157457981705281315321361525740073951079835258660669924283252715067023776670747845025787869846003154458017100074305600019436410492282957443001755633153680251614110647177817151062037923172605308141323219107201282952235818756751048301211314333597385169665260999931201851303856167833489418635260997034153185404665999430812827020745759660248112443270130672302015521868974140669636727669988549961085197610899136897274427616997275615012592336892337898541239799517450420438251888191578028497476918309613897407527536051226589676068807677827365827314861627303735946199595136619379262154448042675959427196157289475759810942237932868526379611559917868508673571970881049931216666423006472169402516641856892001907920494029354183900591699118353389674274654109613321053202459596779071736364300679707687449818092214023013865813350465630734870960988233805887400196457499821252296368356065647282371712396124278665429611819798547167226475897539276505949261115574596395224692737544800353174359967145738483547318000927126264247810137468762616526975349371603822648582646412025520608954006655029083566784102211703269657147985915568345453649274035498742248911769304778036338030330434709329951130593938712947921441087670593586541352852696661229364000885704764203813825811032891129905648637943257493794630456972039163930967838115413515841660766280981566757903049035123925756323231864800786948993188001322512630114935003484127931832014281025321169157377194375653960316786362191622288560472231139162743895538147308962724780351695609451214241700658546968802517994685139626117125729488182760073461126119759012438083391311969066595120229560464483342993941275862184199344075369738088409292033410847926648318835528595468078189723935054274529676261078129974309137371780159069521839424495261241133262294295308283126310670148430124913278142358915899442025317100329612062799743341697045188721967011013245510621849613524021986712416705562104792334135778161135560353183253931028453934939118954726274148462331361893739567073565978557097645081625134675055030299595432516440135438112449931018429175839041972887293247097191671410574368597963842537912048638996549323071619578154568330834310071028789785474196679592922255895150249423543533303531224952637270572989479764321257034360572383533229056869070739397889800027281306068356859137582586298229249339950343814024540226310634802027346744212610127060518313784029828396176326798671983841986689793043121398839713371066931001601682885647637044188822050599080067148073176658997005171358386040147451666077037349517682016115558209981034111925835865051198972637784363885676082930876463633318074424333065310491107365336670212925036475659507149758589830263748626141256387510764428581123312833041484601961596217888452555980125160660891621949725977690921090666933785555312198359225272979269616530049812278249954707542832163424265846586175448048507823132465899914264737315618829264109782486431184075126500496969241843394550043826893270955758373247152652077543048970569542764904331408496717771467673285364027333763752067926383525568908547343377612769583453144518525551374603805321220697007157170974286111864558641853020566693861227269677117192751299035594556998997170746745478112155111665825425856460492976539334797819284266740187522475822257135701065476020100448962464056191330106623949775177487504076725729265307292869843889643411365542732459627369479113182508329388189844185173375590696446618819245797639441705218103035698669264462594623916936842424629185113436142031173480688812960302056699173869515496011977330866245236858039558701100916651212875194212881534677451188006286085530641895160646624321672728599564487037957373764154688477081628712772285267882610948272391615018454546561001987937290482299142783455230312063551357095130065747667712025527169155079633085226004159044178515077664761164141552856923466433033081499860654118420)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [46359122283476247607388555535006415526524319975643482896319885747851181520959550347755201581826899157551920792780089191405572,299838397850439439918340104,67492398958007046934753845015453059950146924362681451926139109689596212742603659971865859889822130522946552305674,334986226591490000060922708293792307211,36348603708474949729382141777057806,17201266187924727652883608269264915,163707363415893943764100342857590378020980091426839,22717804193944601282339434295203865,45600675622578395650078,42269215117471162128203851665414175,10691527065739337668168565762784533509282550813081605511205,44708187054823611381229918441740731780927890459303148603574588753181176777537929781958458377877593773601004477368602850334760,2384862342304061599511407313988076168714286,289791500822561956476607513468725762095,232140616978426982589831216,350923493178663382704348382329758357554,307070978168239847861471785584301643829,47371563053654512605238,350926332983410195683655685715863607352,13732465152881297704364014811889153839608921599601142274105,523346227616697869080294279414500686634203654034573644717153442619113876294772915551244343744116293607007968093640771,34401264525765105032823350836500549,135573837894,388068877769407265973049416,20121952922279871530287079330158666,157799550364095836626872052242728485175520032875199144616756694626749337384354849672811820876891167599262545621363974670452069397953368922187,4199393665450719392253900003406,186104251986539797038605711113086736464,25963316598693233331240442138237012,115709614165,3773497558581160744200061098071,5437253912680417963442908174424,14986323062073269400406619883834597360145766383844365846860928325934820362559860232515877360212060,36348613619248819002176310619412575,36997412994933269685059221793052768,2341312180296284739086411122333524329666657,330042799611146500409759842,45191338096822082279769726995634275,42270255077785405874425325301438564,186104251986539796595883853344057890917,1306811905006323076987107808373175211169894,2703769857682865580741826779240,426754503997075399563647081,13167656678890239139108759512824135390689579517708918167667,15745153735371900048732533245992720180065704056,87700089654342960473470415625929112378066974283901,19262640425304667556991217314786207718974673187734370842326551846516477037619696102398281307280447369901856094742298494978067102999615614,16713943590071195630857140886214783,426767639664309891006306438,3000337306230703587954884509287237594484669547720410648220529553654039184755403125832881597139908322452904306734876765874038459439240,25111423198109535113332885581654124277511383157483258131880079,26773880087272767449926807406614675,373574903601266207319234708,2248356640289046589891889731733,446118420186129790085994646,2297891170954313393351990286487,3169277632975053034082530236568,186768216868048416360783676347496110233,29858083935002714665112741000681626,676029001627746635918039553228265782038284033784595817744156830601940027973087572711115342734542806374698721325717659,4516306319640423952865722374300,244597423605431251003487779927513929886,718439136589249073916065309387883592730574894490261663,5538029581334335291622270797474679147166649985962435954728162489747809397196338221044228218286920897105261890854113613984,1486422505706640579242003248976725815695521,1219691643706588112381437673259745670076579,45367538330290874708960682572957258966781712951197061067392912554939572834105083329017417766167326230280533974742554153949348,30831689114788491792050864470268069,621851393487825959727415441733174900864991930568873686379596501385947372458343015249582982371642699220560404767938726,136925250427825013682945985252609235111,110356576607101797107680383093341082296983585298600,366249468353115023082128187011111576939768403202045303025769675823453164670957233220985724723182711917083304567734725585724872873,44708187054823611381229918441740731780430627931296244015452672738218944172403306206374831039797168915845649321114982137567402,44708187054823611216080100132518160515740721254219477523663106467885152112783099392178193456381735050137491832677482243397803,1101598100833398757870815965617958307325277028198357164,2009110178921453277723011679075405555898542,234622372461494951896500310352523794607,13515079215516484965133611183680736567083767984,24578763327041956166441971717909844023742767322088134755460397790064080609767195612297750297743967003887186939775738593451206710055246001,102317425452138002376975518778592140233540389443762,204715715834671364975213941032007899315,218677477687625390891567740690240018613,37971087502988172222296006550788278,285804709508811731431063030512051755191,552923134173985605361060412072746115595862182500206437548372230824572232561970964907255613300871427831223972435957947,20690355645787014686121191260035262,1862167348761360615526361766260890915248319,8762912169371864912962428359252161,44217594235110612588481478073161922,282480259840127418054408643319870986444,67492398958007046934753845015999487450941388954573153680083868479605092844020573745553477384518260417138985638097,4610033531396852517213581119455614258881284677510217481975927543438418539439996692405080483140970340050542367117626415317,8032388858218151860399957738625239,36541956938209240966662420811063165305217582471384,233962301564951795799691959301502408921,128626952999588363535025632936630347485101756389595,26936278010966315509361283783071964,12971374537598099352688137584903616765240314767000404596960,63885037550866439096715609783070728864219152248103149101923201548605897227186833493586691672929426618252838148321,30830500677841897104213321788594402,220660366912704817580584099726724831460,993848156116658113890824191725589707715548269709990117,4745496987223230417133649021266538436152844566852170083282773814122726,67492398958007046934753845015999413340385001193586356877463982306525233241761862531754244567945925467821767235815,307072357213619646037375097091847067881,233962301564917944991317063940373485804,15578673360393458889242213577300206,314022468269587286931188199949249562925818126803017551776563351495317081810212946781784534379032002587256851376740593,24015393153007870083274670648596723,22068687872975442687037827812202742,30831689114788491990253233103575287,285804709201811064316636008327815829752,28396621403532583885443751618255097,35537307324328882912408855878768896,5051103673118555361937637218563,1306799941954361012744251547973658212735273,1393966067137389967092804943820415832987962,571203542257730897065634285184233246237381069614556073733834505961390766484663209069915090819808822925642,314022468434755028940882598279733407419647488152891330654090256582461935037320452354827010598600892945147875486177735,11374735900374206362995266634387424910862719451,2572472061417513197083710245148317290674511965988712983733675830318337503485499522932700560431279585378778178291750771177,252695161798752242433989098,9247959864052894032049960382830853119179145098202966829194846255268500149526510456369788624188162162747873791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 27383863785181864846749929695576356836177028425534722903617517937228314055993278416831052760036386709646294968895668299012006844939740904841487917169479561530128037811512903757995985363837036755714751215866710088275684751719167292869455711382113799246325427382598921204654176941259776786428070201231533429505237557024253395954740457001278801126619511247633025850799110677891632029633100256510662498408902881859297055572333534469404987061458781677145506970249469483787607126038485834620646483281308755827184649592629715869274685013645597212019389345742333892292135925653034542352870148437594749974571705769204871153640838608381166813781354818097281916520001222448897842075017090021373943949149783309704699735007457260582617337540038876471694189415194307010988660282329339049986936475628888972408174756880879091479515880277799630669450806917178892695365880249869763189443335474998142961342444823225886371136787975176826106613396548330876642938285516395466703478753251265685735974979421109958370381580334240355651493965841256377117589774305163611288077002480603106665365548835788977151579873147055287183914509914979075653035526950546645655862959241893008809898942438058946552826767833661179810168020979039210489477927220855465148394374520349141211125116133530647633845171762235225679414484652193260835966146330886703194907374710328712774107907728047765656183435770694322202110193064400895846450682766309874314191762423435175563244354413710903065670061263413522888689557166234991692100970745510477598340159788474562817815975864235260219989035349351448858713529495320449387503434631884815377539306086351390102935574951466130412336224355161586416739427344220630805951086094608146966291109714327100005763808820408532950877953414232478163993085481850677163536797737993127041849918256846385190919711420411446089718283507517939348629428453984811910281644647314561092063539329872904518184436577395447599879940859375326987242053087023146101236424615921925643115980987890409399047574399823369682987675203440067397460141268122145803981564977111221962118675521583802018382984340498178251352297764853473576043434739017974055817245925640376528963139634037392854749242645271946555653455139767394399221138823849829420670075661300155496474214431651930535028012109966124124753375807865988863430059695098103441776878710510687765898450609281846784542724927063552068338612967679681731086030082595024191521856833716386050298170805570755261597122416178088157346799808735688155965961291475306551794739773175757912466830722846388337287298860380993120823830186716070350340652731408060869858721820068499810601018041552926519676128399330159345848654339795695143306162265413936762509269760726094981723966183997820283196356367576290420382485358128896121116295267582712533185960588406239110389304637140654620542977944991599895534761698893208916246367331089515746106511117617669585113141768255396385365150456235619955590825872147516461681621026654709037494365486524090649255733763364293258589121179329848819977288962067438865413274102305564711136831613790853938463652458318312823365306037038111601583149435309485747713582240564943804421417773236414110517173721936037492791896177001108788485311251427217363308596172889388616744584352049366858190800187121873248638814003735387126563707889898270103223547049092246888078106799133952062797390188736682285708157789252903663340996827651243257071895513420484)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26936991098281375648866253807163974,25962722369331634527283676212894345,353584626953448140462850116347560532618,233962301535226727747097546726480321163,233962301535226727747025482535372626572,69726994904505182023793107245628114573645396030449278116516043083726620956744392497223041220696185635,546329209269126762632302446688593689638892361587204096438724303655,371662855681538368858798592755985151321423925353946596472551421106418999793717054228188052840167682231987562308701827357164542765,289791906777763158809924318839562705711,307072357372092896175060613997389093680,314022468269609690121144484484712938123279471575225327676247909705674173267465875838178125241963117517161147400297265,904041075565377927890970420377279473224282520822258485,25963316595062323801730646113295158,36348613611995264138558119378983736,2177945404801116462586411520497713007827770,2341268976410901087159471533793017685515067,5538029581334500441440580020045948810730649980769727532380546583865914782792686887201641558634389501488105766076402473788,30830530399282434243902862874024766,1607513326817116816081049305043037523398722384944012097,27423036036831769076487460338375491,11329111064177652887993936253612722994961413561391185599301,3763492480381030438511077399368,10055269136042731201130266540369224011361284577601290451664249033020157095918767240483350298265229451419818825,233962301564951795799818077683256171339,25962752060549764190503218990455629,28502225811452361162832354720013255841776448674639,4437086614293820216304707607378,40891863459700450500231559374445397,233962301564951795799691952692352555862,21073691118513079383497832261616700405459287801532468607366910992078441371822498130958253737904117096396115741320950893878103,233962301535207383605547890398465104728,44945903644966468406768773568964820125790593194841,157130338433474777887761520900474791404150870940507,22717804208456286324611615256255328,22068687848796336359231651895090017,186104252075673900227801761947293621090,921570136329438242433468261916099306944085352131808833627187747685,34400779250852296318503275804760934,8386743555976108187566702747909014020436760605295679052647,285804709508811731578673014105018145640,1119553376611930238258924976790311678721527968246209385,34014232647260450506971616765847073281657789413167633436292456676602256236,17623416903439059525565824733895573789242738047828868986659521002383474159855554430349294201576302,20353835774967205893994947514999040168260932537473763113346973455109888445352562378419050114386109375528829379288760633814878550182959995,169708076022955059921601909074063860447912174048413436284129260165790065690899647116320686619200584879380193334620341766339849624071776082816,265862394982954168886102676221156924289,2378717460973023234774528611437486695393006668360135580547,909406092319093013173825889451506012505172833381537280441391701286302896798580317130516704292272764722052,244597423595527729065585023263849225093,180786691055414826935007816193742936967,34401432941222658986463332766325640,5486522377953713192277177360387315661870832521,334986145461851585454241032296264899466,22068687892321207279888501615795084,343615579333458902830439810956124035981,109644454175806151381896016725667347305379646061396863521325008793527775379796181481538134196669750159,2814902813746090523622507485805807757532051,2941483367563356061683125033879,2941496665747119588027217124249,30830530399281401442425111318010778,108522206243236855642816376481875316316218940890018,374372524097609599218956645104093048530735840594215162702601663124258254489010797881941930028144757782861791574549040557958732710,59663460193854588733850305595947204779938576185503334638132150,898207368608203992120492272769094288991952020373117108958008671263109334557187879997746328223379842243512,314022468269605209810105944059269041432161354006290353841905329977174398228622141391102373282588216707314746375904200,5449923915134667605800816542745104972941525717914742398404052252901380646066935977937950575072715636977277916,43832941104910896471005,737245705507952974852202488531582293228810548553445291464861326307,113147777364775052109406738095246587076224429125877281474666336599470505767382136239771994060415697098710148852272367425296456133716634740636888219098111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3420992336142036795039753569322380807392888020927518552910600528933816904880579740424910172311396841030708911735302990947456625045721990652874075050707418808165334523926456158982249280471578052899608499341569102894373107310357704748966466874989932120118243990241451814143547186641650351718295478010252034468699771239149075205194091632050315842559895187020944534507881333108539186831825800970374429947347275606392052119505088626506380602867130457365902368314103731974631584885988819192355441426619837287285622532217972963397386908047620771400324925138769855123176435409326546893577020187372010041519435063848664789806102479809536565403177810275914156897025046917139506466136344073599361030658896338400106810476459658238041137252514829356997977895585740747529395580678554419250679833365657605684417673362503740970043322538918468639225578142662037682112341300319668315197623752361654133740570625020158659186909766738224592112791367694489882197608636519951012334011091105057416897691825889863290775116668662624669326783459078516577779403607305769453090159225137969243296667510530964261955904283995748014062265564507804835789479752474280434205361473195317090075916440455071724279284121017473029683072987449644235957928495827973720678230729248545502450369087346581229617006686756661301561074134375333933266464955695453381386937276108891634722934340469382024587628232942365372922112285522671314115577372161180467140338897197800519956387575122645287527686540611893807738673820012029081353176601488444133508273262861324361615872262769610250862652065712720469881562178830925689705318331140558950236701273169684636383324219728458880384761613394855051049854048905225968778226725443698127821092949709501046756761192289175007445212690137850778647948913958412501649515533449525776508127209478818417263391194034985937775017557466885841342159214087036550103393801762317895080706073237029593247291060768672719410818514729139086574783132792239162264207604604416484957797856692095328905510407733788991186962014315357149190420788861414968359496324492557393145823770320586842673753619129231823878238426520866096223713569979763811411947111537855277683495819364499736565454723690604718408286810657360300323532327907631395011941837219780592104200459753296735968032534277349254589700788411499448061359879559448357009240258755905773125339588944987610956655071998469552343567512374002576313530096682198732243543119998038636445718618865879815700827709452048898576600050766277310920397516089965199710415383697538383531777965325864527472197947236803095386739433576151720902570090954505984385223952819880317461360362802755063314357001900929963031570403202639325299728443875790644348479902161661719691311372123692567267966287864555756005189348912482918889686697897059275579958994621864954127539229102185986176756984558609142126243130935097263728011784206057738237302849257829344081324281420082052355373093187675195574442247564892989907795076604963122347395265215092948017834733002752534341236405971634870224104160636789426871608118613465729449212542005563585020584297829953209891462998063292321106061)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [252563705030939839641123597313348869276,93547479525077501550490223402885361119782365830380,30830530399283615249898735058951544,10985832063390853475886201423884777994707982682161387347332,1655299685651887890159782656728240904864029639753342346,33055370911572494553474536352319123409749232633964459933757861363508186827293682439945181696139564180524580402566945317166478,128626952999588363940782770988299100594499393822095,180786690887019920381739585985157635472,3268310416200443119517873315218,334986226650931676194527796782742379923,26936278010965872715445920715906452,5516518345920857878089835912600,204715715834672573900997509266607873433,30831689114788491792050864470269338,204715715280074227375363577874783804827,16714607192427304960334382330846622,353595011656118440685056017081438379423,345251025504492777238407757586039079657994674711570263036640033238942805116034361763214756038198667740542445526390506195987307938,22717804208451710991607597218667940,4679299418175131247729477982229892114485340696807748237772161965318451836068458132302979549154520754504703398,348267877170094058631378020885573541288,5278725039999900685954051055017,38332820833690675181399883630427276201863910988249072559444176430394102879597474078343372308757830665737735347626,4679299418175131247729477982229892114485340696807748237772161965318451836068458132302978220952903254550879659,38332820833690675181399883630427276201863910988249073563829550819888757397516666053945885143361884269637479275948,38332820833690675181399883630427276201863910988249072559444176430394102917710428726032529351898266414909654932909,4679299418175131247729477982229892114485340696807748115166525443163337195474975088295435128052500380950568366,4679299418175131247729477982229892114485340696807748115166525443163435198790328013353331289701517799960190383,69726994904505182023785680267660202301820228946324409770466766404560732793755621011034799407351569840,571203542257706451138852292752672377256511315528289564839663750386161523289834962567545323449892309409201,38332820833690675181399883630427276201863910988249072559444176430394861148492361251952251858849822928397593058738,38332820833690675181399883630427276201863910988249073563829550819888757441079455646652094221835724216979421240755,4679299418175131247729477982229892114485340696807748213252233311464230102335717033899886712662665373914602932,4679299418175131247729477982229892114485340696807748237772161965318451835404493230947423570461502084168654261,4679299418175131247729477982229892114485340696807748115166525443163337190157576257994597167267728867989757366,571203542257706451138852292752672377256511315528289579806172114907037577563945817187160864893946367679927,314022468269594011086027846700460246645669158815736402406966963040004511735205250705013368852692058220762654058847672,4679299418175131247729477982229892114485340696807748115166525443163337191487128802043732409747445679453740473,4679299418175131247729477982229892114485340696807748115166525443163326303116001329907777369851140651360558522,4679299418175131247729477982229892114485340696807748115166525443163337195474812789387599400808327029511527867,4679299418175131247729477982229892114485340696807748115166525443163342636669613534954023611832297375429402044,4679299418175131247729477982229892114485340696807748115166525443163337192151742799936190346199349209325477309,571203542257706451138852292752672377256511315528289579806172114907037577401686540357947501502371041746366,4679299418175131247729477982229892114485340696807748115166525443163342636004999537059147823741164587476688319,24957435293891949124573619892364376108252054847650444277957126636136873515386609976361996157322382124071861967164938295287232,4679299418175131247729477982229892114485340696807748237772161965318451835404006433305057532455403989133008321,4679299418175131247729477982229892114485340696807748237772161965318451836068701560835930075589003305057099202,24957435293891949124573619892364376108252054847650444278038011413455515517245858089029507359022034932984201346287710517697987,38332820833690675181399883630427276201863910988249073362962295287514972998329541643722624744577391418398726004164,4679299418175131247729477982229892114485340696807748237772161965318451834074859567158556266233292715441888709,100625282621472133052379068829796854850331073537566640823542920918955893988116298108913684632276409805,26936278010965872715395334322429390,8141586158628462313562397142892870903499510295450670439888,4199393669582826097960979570130,169495880129076463734144585420824387028,26936109651122743585088175274859989,95714557862035827613022261296996294102,11585384211127971270181000338733056275165510995772764861193602628971724377253757062327335653170939920025322519471872995494148507877613015,419653683556576863216780626774554083370690856442389882121904201206,56691366729747365853499521682557042251856903284866745367671791701182227338473607674425337018847835617888402684905251973535070810187167942683341708204215303407771135]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3922127324592414835166942068369533649150556052919541915202806137501145525266272861530663931529954413486981661630341619641401038923264138078890263864846977658319889136797845336988838359044131046731551514068334171188018687861999467291069139416521515259931351582856193319153464138689604974296819586403559231124065403417877058254854575536324090410747665302861285200105912020699891865444940807254132940385076213742812891318382845427592028754516806536972409524904209170462825089891244761959089374897288605673740210913604125968561687203543997743988385180479073410508693577317818519669849896296162411656296653772915993647659835985747101011678306362191703909576693785891176661781221765583082059893541650474941278141773960706674202424554500306807341593955254667904615971621960638648042804838573404411450814348121562258829610434005630025159063289111691613413815786108560079698050200016014819055614065725556434997060270974096793931125062469137369159804058944505412489082998779975090123396070631217254520901452370544842371410201173070906609996161615020470446085704345540402213183541848897160642420759892644107389229545399154300835670137665969731175325962978296863045787820962681682183184058300884246581871776294152484766704081315464420023838730829957316684239733785386752042455982668170601204193882918619792457244404287400243890362142075450021365646535226173238249895041722511144752618192444434863800500229396337491975925967502353605024912720492893576098040305026758814433546999701876103102274282208432427206216931678649836020797950851150829359443757234257266581150667058569844459432207666959055094716659154268286881880683048520584589736445662433462221065393763364340480918594591966728222677310580526794244256460184192896673188129925690594739348889966953501203282495590781315146954162192101606978817661913469157182546395898828676709562923739267057146395237734164483655711167848898569667099128929671511142250538123559051934719776415258050184591098117108486329217799800453454318126028657792626989334789474842857120564844076689160748043480223042967558286585845403952505132679128576367013854982763976466242480858810847775095323149813510394065135375989939809918004520668102187346402660359168177032597388508777000089237500028297711755477461549041375982868590342134570988681259365623127926779407297351851287958458728354174386617794027044678551680772743908151450040348375255608575837889907980842701740428598223076229486502774900458003429496985414670244832480889816671084244730696029024249916328034417796490750711583779223175828554259991223816035249679449711139887538407320827403678257046132682542791925980767423521321169911530759314757540731927148687578320170681960388966762367269309466178359525751322514221516872620458165495252176169741568881839590330230624921152465260701924748035203810172187908456619946824942805316222442606458429843801208144432021673176304655937024799768447749464065935164096013965967657860470102685353877755788526978061162762479075496329746283563767363572292925477140247066463083201108270491814345331125176396009638218496518674582213)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4679299420636222197724619482163052716140440404298103356672588581078816014349332743542191106871758580376247896,186104252075671479867153090905823682137,6253327187192516599738058422035111599930139523605093424737,1219667717602663983895577830773470387510883,36348603708474949729399737456828005,1219667717602663983895577830773470387510887,25962603507745049890820435007544937,233962301535226727746971428355734249066,22717893406639186013140604410338925,244597423575720689470342842971766300281,233962301564951798161055375507745414806,44045426392710377419310174137803540698907983324244254747515647017802438844241139603543792144481676587990705991280748312764056,4475560150937209215150179730842951107739937678519901042612070690954907,25962752060549764136460023461879452,334986226650931677965757479436548841117,19983776343622016633375197667468509182659305120,8141586158628819130934744450660123121291832237798641999682,206050380169896251046865063062107103053,28502225811452361162832354720013255848373518442363,69726994904505182023785680267660377551346994577502119270944010728922143692687141041901448401921351552,42144900574278903471485321970952036091062892216999617622113893094854219207825815449238110555764519829537832355467090194440065,29858083932583092084393822674919299,3169277632975053031883506982789,4679299420636222197724618875064191652669363270558719428461973638630099008457467956350883793562655831298777020,38332820853851932410646307612989789706295972154164990281076016558656894066149492036782007350214223485941521162205,173312929573678060991761396263270619336874395900139068926162235793979211998131275071880419601099397953751940787281068285134741503]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 187579699868361608855624234379203506993942137015984228347085360738085950024176443747964845241702269937435961880126052324080416053031014127406637856942968784777088691584622328407704890847618320111611550147428287296059368822086374147878446578446139350026077560125090913618587107011909583648360118667061165830276667927462728469483386724660625054700312270573195387724369683605271814514385741449232675435758397452702554271713213626752699027899353116744109504293995130814871423597076230644130449411441821843925933692068184684388794482398924475816323142302265619477078342784856739261922379703735372359122290400659672473668544669039131795093620510752323440124374647697846418024717410524781461539544002781355083148577376250224158623157042850935376826167263328988092216355466428173540247465943711173410420568862584510544788504373023515118238162652951529255730704445239847066570132742945520806773210343168344452874170660889884600195684572601778263494875549343827689044737185105045264340482017974499199801262886571591063155197145669977652303297466801170840090409640206667706129197025078470155336851545143195894866497067756621910948083569874088174970911996259154341937697028461014691851028672988617542269529339395173272909125971186732093191795029173897814838417342903094445531571659799738128065937236975990042857407880323165706443957979035490794366913453529295017022616686549147477352436724241772884929225800841111431628599563106567161441391125160078393174893302645537905654043780056210945741238890377918925359462235129671557318289955807913372676082678457068687527842476484430776508212005383764956499416251286067643736617404123066231324574778113727348801330033800773503982607674867256289885672155320813019497771273069122851966282982916907485650766347880293145186862585000315167232304551644908560417734581283315686033136802646592021200354776780871277789558061297342126945703721071183973011276616193773066446256117269515053337216986263934383035144399413741465957125258166409409140130794037119257018933872831948689590041366228643948186865098294310187984452517939848848103656045509649391375575896736587442386859846446521339399224549667057006339040436028333045984072522005634427410408739593577967741063337575690574366980777757910609901859091804793176704826286936940737295779699590063190431955911654174739958826746941115108920841372622079331119357332492358266947040124097400000239299383029269188077510782256993619007208512346456929496755367338403737700305730859060777042961574140136860036653478662482133237409808868271941900210407394974602709412564973201444276048302185990910082582471384025905039278992634525334704004840097562093924766451464681510140169231445373430610208005861346519057278860498943352143850926559116832449022639258917731457223812964055414822064038193422876618261045369984631197044283687933533087689926482179343674058805522360376103748741466046735376830189038880)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2744207168724432299850856713951413148590183,3169263123504034410500541161600,8511596057678855227512900423298385931560912424011489168816407559682878868734157200336039211802783,16414655234823635191283593362581036003948404897,25962603507745050016921226989838511,303082807254490927408365871686605709489,289791906470754029510015992413751484594,289791906470760074139114065559625015475,4475894228336155312252432039184714474482054268152245266467503365791924,980516218044207988565208047797,571203542257706451138852292752672377256511315528289564839663750386161523289834962566217121832391550279863,36429733279186757736288703329312958,454392716773007529091774081038411474062372053594069339290052600991517567570418353841990256823692346501486893244457200,66263317115045151187188,34400779250852296318503267751665909,2874765256281948949407918106289586020098295,552897732263993728489603716462555171158075838928353052571102914323379376333338350370481486849703910352847420388385025,4529338222706636605861765440795260499226903811590416657661815463901761543951906504261089997846712224580304400423856480543,5376877839217897893284172935379767553659266439230105216571952259473403115086287063817847752126995103775638158953320390998,34238985495089327422093532638323031,4446988934242293590981405942108,26611551472500956390102677898502494,13384332785132586838610353604207433274193737992076876269400647120068155568224379819998655795011937,8511596057678855227512900423298385931560912424011489168816407559926277726186574123324543904883042,109644454175806151381896029390758580199212692097559708129686711338503285656344680534707046692539179363,1069691426925276478632840241508,60127369418428305765218450163195342694605094681977160960455917160615663655216704174496185742701415788130401886565,40888108580345063962347807706891008876431163809871942636454386793200405694649344748687015837620641309004050571622,60127369418428305765218449667572037913580799301012095938889341171189005326840881850991398157747854986311102472551,60127369418428305765218450163195409395371955280557831590219555990242458364018429329364095086721725688492928901480,609280296867267250453648085994884504026638922242402175612067979472880311104696453404308203086614337003881,3763492480380742175149576855914,74375036238680084283892588622422424807939321562793234327645017025498084851647517612871164504184037739,29858083935000943489444691662250348,609280296867267250453648085994884504026638922242402175612067979472880311104973791870316542741761547673965,74375036238680084283892588622422424807939321562793234327645017025498084851647515546799784055042842990,5159836853800137316764074811759,100895451276674103866909178126223583862846500912373435119307485628218764966964129788644364717788340592,334955385490186763979553240734851144715724093930470954077834336609897723450567434176140762238572445965291803222581617,492563410275764680828669543738389006309727945801024136106320484559576037726094482098279831622622273252708825769812338,492563410275764680828669543738389006272671762263712038485957323422273828125883703597831814632014322757047563013169523,492563410275764680828669543738389006309727945801051102635005864484194873361058231958355488697988276359509382774497652,334955385490186763979553240734851144715724093930470954077834336609897723450567434176140762238572445965296202342834549,609280296867267250453648085994884504026638922242402175612067979472880311104726179681286707203391187165558,492563410275764680828669539676750256064149745131462739539848618333548843999723599623014614970539569122013390487789943,492563410275764680828669543753806148151576114061354992857652166599850182885160329339467242425414536236198909597294968,492563410275764680828669539676750256064157887314917412326158084262201411352544019228518671036737178892390353776779641,4991224191936653315716285120470093856986226051009758622614060887841835508569916863955145629782281711557648762,609280296867267250453648085994884504026638922242402175612067979472880311104696447359383830994305404739963,562748233813092348292673476496046055369648474022393137822424658500027340255318909123846845501966522603416604341543292,28559851265248772581945684221501821,492563410275764680828669543753806026705132098568466529707177959523726556520546447809463729925548509809638553245819262,4991224191936653315716285120470093856986226051009758622614060887841835508571945134641788513234600354784584063,492563410275764680828669539676750256064145221671531322550014919456310658648503741762543559855292979727450296977301888,334955385490186763979553240734851144715724093930470954077834336609897723450567434176140762238572445965291802954146177,4991224191936653315716285120470093856986226051009758622614060887841835508569916863955145629782281713168261506,40888108580345063962347807706891008876431163809871942636454386793200405694649344992204676845526365944961648664963,28559851261624356414445013590614404,45191318283739038639238790670098821,285804709201811064169026026941120455046,2572472060365366135680887727248132373713291967959733385743920215747451218404329195865938305342411251659505892301939515783,37023169332942814727968118996955296232642573756329072566197672306043195992206559462262881700296746671068563872447915318419848,3479275619725248328994404160306048305324990857,4460688102808745235149595802857950492928090506,33055370911572494553481259961080574894966727813027958204896738439020920011755287287998764039723182910161459286247522342904203,3479275611749555806009808925782865945187950988,371662855681538368858853674800070201800878265110330240927587714601094370913022543015136265143186263188249516355307529912306475405,5376638963953903493568136491431096276722165933135285003358843630102836772978654731311546402363123002059833912943915934094,1341043953006007098719740008198173119256661470361362831,20716317873895881338086170541267561089833029058644218296350620007430367828216393975683591613076908929280798368132190971949750936999666065,29858083932583091850206636682813843,669741501215052879916647627000404743659924,112496354532402129203304231190930091179697918961329848215576981,22343301125144459759883596302946772516972390781709303590605667472417311538864027967894,23238318483541280446175275881047904752504316314,42723314455129880221406343521737998619251173958315692308946349427253627261768516911855300104340519346250413536083236362494363,2902226445225170931660717053682197175837087,45039895208108329922992945573352499276258626506733761193004790933312285243172279702474911479158787197235858525355362203312545,67492398958009507858817595447031321647374595937664230942626413656763020325158999896673838809504017948162018877866,8238818232178594576157209876127186724641251189573253410471416334904437058237479160346513351194859019880735184,8238818232178594576157208722519301807796734689451212637992421697259259299964265933931275995388164648521015775,20028078284501796783158196755610343333957837282,7648137195811830448251460519122192526715116414050757163744370769207734049498419046564849308857725566296695835302984001687336530241411433351221543081972525539839]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 531501034098604321195450579407557553480151919322032658859668185162860788265706569221457561859613284994140943197950811860919548931330127223243118268709525125362542716962334723269812038477958544328043022912641872430556655881464693101070027478320399445165633482431218016015478587033953959391100506459612721486310491619970533100959564132672945373114636828146975367429930404996752031102130439042175325153366628390276615737407937042767287498447311391729574369403634728120170455897870737850872169989389598146575047317346174061250711032081327118784127383085771357132881993890040582293153227731315376753783017704512267190946822051254909405333444268132089815374953573414844618574405640867652851392225931276481595971698822641982192976125601022914959839805393584493265017176888194560410795709577443613370621367700233467629206325579866578327488363537357193186310626724624797839445035168976669315432252467077655753792602325945343095262489751759656516625024596240458139460214994749752369339232853601047409444236242392169378198944919525666433381994909108517917927013205920380009104554251625981269950267305200671009261250727437920780162256681490010208334527756508829793563717421047040637444366028202333442166879591552128129262596323758082770807929719544712110510469244872832271318100228309003259626213484638980035796775459542223215639414440590941964611342402954317855459278821754274067544528150203150301104792667396526299972994499707451169948668185214448950669593673228233653179525709738363624862406026895370682243502026585366291116619303897137392228485816327231535056395591826992741010374756101063666859608036389590896559192561405089311380738777377282781874487683777741523592132317491060429159949788352362823448209650828132339173573904331696563627533123075142058507833677416315865048179153199122805572223833601028510438156309377755507512981923979439834989782887019725288847239944549529892629134447149371617863094833814176880343097096216238575192304637724688197665017244194749179920862578762223493206900644344766936203734342351254633574948223191477197576772725368510069579925803551330204137036105475586060753629649060485990443677471196832043820895568692922032457628207719695506582009801032373635410457080629830371669875464825256935223602993452480718826806058103319325399603605822284887079259245740609023552318566213105781989448966679263136592908996652164587867355590684783160106247641067515993348496588740212623004478859909966293067302274589673042410868878158276372885693691833849258256635602665058113344562315685018482273227952844331354582756082748677070259721629827280525132939231846910388031706071642957296771734034006483006252621933494735392456442685018182422048970776822500619394912939961373165846632665996650942159951749840661652498503843464928288039165089080765882539155788452452561193361334089854520712310139554075070431315391104450436207536182978129237192734271323745604209949729034554488593948168235485581252689324067905302643188856899000814811789573974526999983897000956396858454369255831595209316825996052961233353807621579225038852815057004141073115291444638639385002193895697822042855732114571758248395381)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1921986594145951935965295767297415696196124,2009098880077712182611919666799948358328863,40891873363220765341768491141440032,3288119874385482509203531801123,1486422505625510940827396693403717146354267,80719390784189275507353398628438164860722739839357047643650041670386670760593103949831350850226318512425667764865,66264181898541711237764,1508722766652401781602205733273831968061642146607538932,67492398958007046934753836560897332580891953566392300515870661803900490090911889358731830414870876080824542929681,122767958524504223110634218491901484247993449709582517117148961085964132844869283656498082296501478163,233962301564951795799655930492403622690,81850871797710759822896945315560113454752911696684,8656052692076145239731948247483249339450774459603698688902,122767958524504223110634218491901484247993449709582517117148961085964132844835431077181681874984084378,122767958524504223110634218492785150424843378261587675176864761155010238629675301709477035466582762490,22717804208451268557986801947681789,90192046176697575214679487013896476012105922215159144971871230,42723314455129880221406343521737998619251173958315692308878946265760133611897646308853324622703044014377646057070678012699647]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16253142597806167254334701745336464453919958912056189859198216788978548805206105463431003874816977552474928399439008064163207167970292956380599742351541163234499628050338552103781169165269598672933535734731848003758629694409505384019081195039141759595967079807617095757713285699016334576965739367994941760877669133007173497513135094669989382661851077185218920206280511751148325685808825494356480159227185403103643025644098627616518440495919800631260686519426719446654777926631509654519814993133512173462510953942314546238502296068069022858801494527876147042937542961682099893240746593750643129429083957732076324790049882357490793086172441815989292661746725731917792961733587899626055342829967064600537076915151300470087388914627464747069331643967430934744148520058430119058987784990311902814274379823136148771667663276448910860345448220231799693029146632233109271259833791834172871940348897250481963349757653210301382884517868860185049095080571597335911418259275749714956284208287237689319787020802637246925633849473234532177911819611619574397015494807073586536682588316485320048798217172198443767040417814915907300120811143273542311080553930414748124106879252852610611245202202006120368795202943481239315137652660412741566635869181416886330458247281447774529345903604776043990706179393155763761086375426069760355632387547761583900997190617781362210681722487566883468568384266178041092111653897691323153232227982398239168760528837643492758915889384470265373184638467901958891585442916593477746416902501681398513861202875324118234282566678416996031496337568497632195371126333451885679465401312758488362387993608809706336516632700602246070639261938808543407520052183684638256318309087112975964767944822879391679897258723543242661224990192587603729500192844140047567974215391667580106257637133282342229522457869420966280381060157459495002091638209233978155503742911905482208681346103563903546126924716823942229731982807416021335631935747803677844012258133644429523917250401536378289868262222798687055350418848902274552298645730069008238412455207970085572538011811269956057215829312027245454616624283171502665306117565637607089155937264012917039589242066818793453542295730620104164068414368806245964409482675277145298715086723784627113540336695835609305862341528610882614927842261278278034393841161529034930170142516921010463160944646550850566618572098144693905642472483096365973457339579989394177461558549770682226696692283954855127035743202834260189311432687166725304901482839459482163307594848430315070186675520952070995742872036606428634361732858807342941869996658433616481162690232288610481609783945857427301404497391982438805800509968668046473388910315868307601335506734431274670709738799012896362034874684750052772423186037256108424301785665933604209345222630389191578289130964333789867122795482340406280504136982232)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [14986323062073269422684841124499692901366387904001772109026972788813981060160575082663779525305459,25962752094399687247799226938991734,157130338340949876287430885008577976994106300605559,67492398958007046934766078669077659968913591844664821624043347570350023299196651173849655670557689312193445733520,38332820833690675181399883630427276201863910988249072559444176430394504293011047629559919951686738336244842996881,122767958524504223110634200397399797518024905129285519098697169782736755371190765274321731195095852389,14986323062073269422684838915698217468453204859059412244161434210119890187266734015798070596445575,122767958524504223110634200397399797516378195221305559483565191692318781746706404085088088971339212265,36666525518529784023732779418750536509025208078391648421168934559823275498,175077936851823788133996497661420742601825756368209359995850948920252616941955818601948651,3089057997993385374958684942197519901729093368503120898056077258832127384062123823434560719611178515478013973235467853771041811834367]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 219322531224821196476958030578157866913548426394615277179415889715243762393778979466199395672598863900296675741797596708675233756662399484362984890983650919687891666497732741674424112477323310449255048866518072116090770823618530211566932070976878467541723749876677685746397419934989837678029340523406845539702145834957245147949465231497506458379534433111749138254531182122749828666423387275747122579297580627266488070127719879262723084345380770080571931594402160742863405842457006966794209271621756972318157927817214050937696361925050433273617245866918053128307623008876864219999418009404121591413264096260697836367934565583560443322896688272695434848357706784850978237797127818937813904260598503088437037282391293986054682599152526603066050144211699913026603498446110451727076394867084058624787435537114786304351608149301099911324400165999687310675021373387110590949344782396701142186488863369763353213672002911464929342780039348633261767464456720075365607418926347251512485767036019906162778995309124420003083398678969119179346515158026798502732043466610084804423903973867868712979455451365562174533734021932311082819044807049830573558608932559245269529412627889609308208108783136152841820169809383021576046150553860643123512944716719421666456214338952639008359003247228120441884729398790783223797312648562176122508320170617872972688429078815221756971369903550937073651694722396223165577187948573517769001699850005197354409052892162577122120761033443294237551661034728782448415436393705093905088212313995086325258352425446777078232723091876505883962177645525831129812074954103540766027441033418563848601095545346074925432436772889466550933686822336748255132208275298869678868427975414589527716635492525188350006951376610356169869986926777534918323960575934565444019650246722693617817057125058840258122836149728794007497949876295052904077661307392296424107758582977327187839074318724198044252832333698237772777648110904219005525256153464693184846721004257443225230844569523700527830538261061008640800274785620793932763127168227818643483907180032112974013315329384732684091351433135541085546099056053088417886868865586043667579436754006166291463624663172202153469550497403719472122812795438773631617548293148561975625331953478331325508429441143330745507429504403826309927288528015230129240548437988191534492607043819141232052485779418304910513661791293352441919153558634895128507959264433850163005535079611339227970706713604111279994501217180865459855448494717544158667813069271278112700052109531197687548460853151099994793776310563069488052678623934145206854306537097797918805097456098637402889026308706701449868953592601463742641897906641451275154031953972443629022512859021966202299554196696760632339309745967637363773960564757921900912225558079429858847274)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5885166042102290026089329069154952032547043850203472963251,30830530399283614961624373072930529,26936278010966315509361283783239399,29208918073456638319475421128959721,252573197228347327122024266126348166892,233962301564917944105729211209777719028,60277676143725831258677351669812271767131654001476479439837668689733840647475460683648115827153704430026914637559,35121170814042021425199273877372604271480303819463394930929714582817702853834434620723619293807123962227759773549977697101567,571203542257706451138852292752672377256511315528289579806172114907037577401686540357947501502368625829632,492563410275764680828669539676750256064145221671598717480169124092179199721313743167176137768141734257913465957099266,42269215117471162128214846781695747,28559851261624356414425221307574024,121319355060043456867103959883122723962839407634231,28559851261624356414445013590386542,70713366194363820112584252539513753218167800959436906479855487,1307903929471612458239110779218641752739768025715000158220695026422220960939263073249464002501,23773422006842843012329847644470115439185373127,41731730501944507414725148378777018247725912175949388928054691208900177336796267740585207703181673334416426285938820402751434,38483200975584658736988989524247070422390509870114529953977965504189062958508028380805664172718496083986767521739,4697656369089924162230101260298887600761633937366022724089190576357420733540054811941134884473804107454457804,38483200975584658736988989524368516878166799726389586254840739756618605426743552578342934727003151556404060465101,38483200975584658736988989524368516870929462689993024757326597659958623823064861504868296549468683627573280876494,4679299418175131247739426147008319375923256759929943739413729364166394591331039912528518304612339627340179407,4679299418175131247739426450572565867326988800617192309710226605350291030283643096419783182445653511544874960,4697656369089924162230101260247002793458935683761122627277949834336345011063669661546581006421731795018033105,4035080688893186660861747120118002251911510329324286257339770676471682973124096052285915672690719603455999046607253383122,522115065303202434221434270316426826379015567853805152551047290039518313873465474659856164875048492007384611123472339,35534340886376417371849114812628931660271970966158770484137282882289247570338167557054450883507969555563841276872862002685908,4697656369089924162230101260298884886884663757527694662023305436802472010862820578140316642262843888236603349,38483200975584658736988989524247063010792173106031250070866155703784153960713676055976398642307433367450895362006,4697656369089924162230101260247010031237683846517216223815870869503678318711614110403663280420062176120776663,38332820833690675181481382477676261058017791195281376220330610600574046284242410853202316580254103718476363442136,4679299420636222197724619482229750770780339671694753200699627576595302236603971183589638495112657523104131033,4679299420636222197724619482259393545625213937483189550740927682573630941016406535133641069194848250538076122,4679299420636222197724619482259400782962129014284684887003948340987343031369448642621917171086612115071543259,4697656369089924162230101260284058071707982965556814918173195100783681242457056016891925289359415670468618204,4697656369089924162230101260284066213560288587102440158364656047343132617580666948292283197207119175488743389,522115065303202434221601156541241632958138762365226007174082443579522376670354751857203390197608816908229150735706078,4697656369089924162230101260276655519959528292143980635923056115036955745801283695748484096713213122772576223,38483200975587119827938974717278705376117455353442618965986481557462374421980964661104855358733295943739257235424,571203542558132592495681089136659996294764106123782673769911563054345607423728393595062011654017929816033,4697656369089924162230101260232181406036559210746905541196837782131126453026467669349530435668718914424121314,4277166614963834361303246771597097178941056764879844018916593274606190289752525636442102256904403628428113635881546524643,571203542257706451140066653507351285194112930265799782255839066708402797250782422132438899181508360251364,35534340886376417537010132666816101728841574820670634160963460478314168081549750455309035449744326063818139128844233522391013,571203542558132592495681089138469026657974421042755613833149120684110873120000479209295050076192944269286,4697656369089924162230101260276648282622491895582483121780959455055352067110210221110306562245284291992987623,38483200975587119827938974717278772083216364534889336266011505482263357158324531163840694866433409167410031863784,4697656369089924162230101260298877648112050635922506562022537481003696763743729586493072909514569933324920809,24957435293893302123631886588482255070314838803753472932911478623569191821162607979642877960577003496759320734152021399152618,4277166614963834361303246604710872363527297269322866379509205251277067715429910727388586080919414907421081414145423812587,4679299420636222197724619482222345504823455754144307315428069834306265167953932756542453991886566419981248492,1595407344271823421087794068708629183072281105015089133,233962301564951795799511799911164979182,28559851261621994870869425868548080,38332820833690675181399883630427276201863910988249072559444176430394102917710428726032518471270615855287125518321,609280296867267250453648085994884504026638922242402175612067979472880311104716276160972424161191994173427,42270492671591704640658542677895156,34401264526974473646414918148335606,23952791690629828884938606042173315230310967295]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 62098930613951898385971727902692829211300953839463444393134563132724629952270948416645640423584055536940660979963387299148241512409933604268774546539437700752895510765479024421463137425959599312426568458592919259946880785053518931766023361631454399819007139750176560519213828352913231579672103318723661351748539103232499558030160958509441144067972888563219963929087876192081888595374763865664749301009019826496619396341541184254621485915074200286970367069342302077538086681213635297887003152380755474708426947633753560301675510398549597518662399248120272940757543122040866665505692655885962433729269908903807568460071344718536789452232586341997404352613223518791232996708366467420975292875085341581261983039267515305933234031049959970010227549991975738349369281209126902753982976000977170522678937973430871251520334737253904908698934014981609941889740222399748803176284041349960202550950663265568794115054293906079195140024928195342997062152115589312611879421527971205642254816536269156665441769701809078445478225798951474821908887155809473134297323085381664668755242840961141255420259527888130541719780003943316013045238540514166459772773238626723937101445211099710601107284742507538880962894634507314445989671219612183041178383135831889808171622013008673093584859086589638792371624476846989354277010157688541823102389270915471448208887711672200739702666902213248158765920426815307472290790673223295339060185401433980071841365117511936903740833151281051278954132742881433291653912738303366922494567520252399256158327136643955238601558120680474840460982265242366600153557519401581338711541984451953534760362960235926974184826736733070306505485242372704831255391056017619796681204062805777765406806278646729397734663011349599710987079046718521861805610116681102488210098850117447214564024542798887572256091174892117737297464221137062052010516205435750151613208247809647083748459718672804569173250200515738750898207181795327856520520056706413837710392721567968125745543698540955826870897070856762089178619923883876772533555859156659487548787670335059541181418002477356721238831057621455617455820448802502424987916302820647702955003147538220867684567604981954996075784245784508590548820658343269802666881682453455438414271996920613805946995080052208927696651023136250144563899651040961211987388491670482831084672086121868631015626883517037936877385512616442344604773474980822021718443712615233988869410563898851102232033441566651188912193205828631955144890816126987889666631102958778229131872015056129513774064846926826219596349719010422513545553290463202248882544198978921400780765037645823426128389898443452464120134773483037141211513845668887894907740305810468472969904024040060160190311539261195876290410893360238480822890584724291827756025642488941427159137556990794303794850496149345424490200394856213586607693572943440413303025742130260983124987726701652303261669777699224632636461487577257751906574418918410051189434570580191572862551235303116801208603372082449721337749810038534034522056480694715242581068787931223318727678924316)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6037059560828125925010820663029303772717782236043973589706933308517110244222774829379926769677271030185437328,6037059560828125925010820663036725322599944571677642132032217320749640888038659751048463918037181839844682016,303082807244572898360213390717087918442,397742645635668722782939543,49455591922304007577688642871657562240192714214713283219365656660516564071627775125983482077504776820548826147308,49455591922304007577688642871536056506104072077672231646879197663372167120672971402082289692976614815744835824127]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 554165359484217383569082702391209373930310405393375028080130445019220462855170428767795487128903521201846544835835840548636194668078095983678376655982600133181415501024917677973466693539676191163856026700000621552323769348839828314803420263649411287809969191520045976402923761664717627441679739456196948275795591933157143682018086640143139761444972692989754136233147118230638119692772511331878996581535620210238844145831779185455904666781000396838589548042190818930183998941862904885472756209334246684079894141763363345037569245175948709448522526492497858673036964270279089962942205135858892864875972156498474692202866468778662775513774478627930573154778193497350233850369009189194490149027022492035242963380804348841415218192099081363133957723568720924024437103377936492952832356519002003405426485182129217902010259155129284517122887763807424409243146962507979492350560451187433147539571056952127166913293792788912013016737505537194415564871181052655908911707875298122913349035830183021232585636565586517053552531889458570107132630538586851770576411802680504464248614886997567016503634329230891745365806369613439817416983350394187250627609071578570278678882981900731466383554443110411376236865219399245509494479383704588048020756332361185465567220238809353862506055025165866051433641201326101201882876472205054950485821476783266981742642117251458026246953486974623787312188785870169955299607281187856659941051696393313969344595910130008380625170804210438541474232596694678079356255816964782123666483027123047403719581917328069284157423540883143316388432578001504357112979813445153579069992366551915694686427421089847622808131149434575156152932901191070367506770290553177233132833121161447927045458775776564707281711979432049399764947281107594029577766037897620538802926298711643941528120886588017767647488814247612470431798086806827743307403590837268136130506341619369757500733059852013325668548893964745806174639759975055343815224495523422056356932426200132364333619857646752841910232084578210110746394208467980586488171261519165204587999232645436721868649337695021187225855195980044073523827765627977436050046158909020137318737194778977430220394811257765603266179316433453830601126704067184001706837146547963067980804863884276949506316746236194269889181068581610341830841893032219315006540198393106993964111078225477204374308988058313913163472516937948013941093849272446746755510825262534930593682055449263280001964157742938598528651484690415895794569663006950263726737219040588132314015567997041172779887526932381612132049399048742053672358111153272822556481307796696430632454920532230173727111898547080420053182121018667238460493661879964318485297074634795413029465589203784125179668412941095367422276859344137173367076110871518989131277297939171562037296384625651894859978252746993)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4679299420636222197724619482163052717686539443870626737642158205737528889136180843850193070668947886465722917,334986226591489999765774822905111915132,38332820833692042213143622685257174843711656041011603456260004009888616466113422720747657969331643053553922190000,44866987882458735513103107973294769,34400779250852296318503270167587509,4679299418175131247729477982229892114485340696807748237772161965764483088216787219164393381937822898386479800,571203542257706451138852389094406818862741159512361624907631130464617301475499090141959899388193022257851,2384766726542408381112066728138357908406603523489076585787802862417873514870717358381140041203553288474381451740947603750780550621884,128626952999588363940673825009220457645525449452221,285804709201802601688288722337874258623,200727545039833596032168967220389948096,492563410275764680828669543750822087286673378715534244445819821089154030390608274291573470977868880995462669735668422,60127369418428305765218450163377564246792962133907496091828386729971059349843313864980794808873154730581345544904,3971523233579271012425745967819,244597423605431250413191978370270145228,38332820833690675181399883630427276204578008976083209532543201618877140594724964884854078746452738944179084831437,4952056379684330959547406396110,38332820833690675181399883630427276201863910988249073563829550823542645458671920899642320353651748336444486298319,571203542257706451138852292752672377256511315528289564839663750386156206702479320121050531117156324715216,38332820833690675181399883630427276204578008976083209532543201618877140594723635251210101757546426658173778766545,12677320975595756876364735775926681945310446043264639412946,12775400690211173763299669985664301733062045347084389952211,13143199620018987089305673272180375937130542736408454474452,13045119905403570202370739062442756149378943432588703935189,12971560119442007537169538405139541308565243954723891030742,12873480404826590650234604195401921520813644650904140491479,13167719548672796633319776018311517301117484097521408125656,12971560119441962859449907598836277725614285489881907047129,12873480404826545972514973389098657937862686186062156507866,13069639834057379746384841808573897513365884793701657586395,12775400690211129085580039179361038150111086882242405968604,27719745569810391809318731758083108101122392556502755163326042606321904349,13045119905403570202374061970163035668729897803455039384286,107066489520598054882384624098109107263170799370259151930370783,571203542257706451138852292752672377296954527140903614946353459639506646912112474198850239404309546642144,30411147036411500065926920909627638002447318878138702834455062337857448492278968987697620089723766928771839496823500030716641,4679299418175131247729477982229892114816651486338282413640527541366838451503782029454059981937021672243702498,69726994904505182023785680267660202301820228946324409770466766404560083825986245131874099769288796899,8511596057678855227512900423298364538796414666299366427058931445869150839528235336177619205991140,69726994904505182023785680267660202301820228946324409770466766404560083786358863772264786385801685733,3979699039940425112510916043257000690813900596857749891939061986075824759140100838,571203542257706451139580926982460023205523430185615702701963993993715109529131010476893145987059187559143,2332242745393955365880387084181202476330801388832401350505739663289064,156514050760726434040399026117650500591855760105691151098551422751566400170729,107066489520598054882384624095837437773480555150608263014361834,3950056265095672166482481871094773663221782857389913661091468861172619065577024235,69726994904505182023874624875788577051454894198014605380362009243477297228894502654845339568428919532,2332241097478623131453507368257912929827234177796327593171980774386413,13045353389059634308941538289361406717386130363495066217198,12677320975596158289775650708882476986162457125648934742767,824322315235099713965089665348485095204244072570263698447935532542699410378473827505751050836873140349680,69726994904505182023785680267660202301820228946324409770466766404560083825972946357562528489661377265,2332241097478623131453507368252461100877974070243615528174242486135538,69726994904505182023785680267660202301820228946324409770466766404560083776455343457981744186608691955,656327998529529235054704161551647494717061271134678345136577591565287692013936044531684505240153463274878479190043380,8511596057678855227512900423298364538796414666299366427058931445869150849200232188905011309292277,571203542257706451138852292752672377296954527140903614946353459639506646912171898950169763692196854344438,121677728046276202792497445966197383123663220484855,291097320541195611110187948545056208128355410533420874949217394832308387450739517885503033576747949733711544802984166578607729400,2332241097679833692934203327034991609917735866559519795066946032085755,60277676143725831258677352167560489232793856776145941873057863939353543965759812220411347091832866625110438685437,7358114763638707541842495729326166324502182169515586106128100576179571666512214521192600559041703197980863232,99757478178645828038646971660450570450421823384323,898207368608240666728516737446159518885959683994904394446496311569610915040132217239787789153775925701383,74124259613288754233774401202843604421775393778061009890683656,8028948911314118386525519375315583318717246220,109644454175806151564399204224570058889341656377574922118220057343832659649322271045649608196944407309,81849801361930595798773918930388716300809611094868,69726994904505182023933914045968615031995353582000597259519928686637673606539501788830563050524355413,109644454175806151564399196082938784390546665657740038694851536410786862846470112021288232640552479582,1101609792847020088115727756833366619190928446237715300,898207368608203993615558199490047099350885270851120315876171581058607943236290960628560354585667818335174,898207368608203993615558347703921323115615413021981126996693633244188315256212931134267884714473757453310,4679299418175131247729477982229892114485340696807748115166525443163435198791139349357605013672192901640203263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1091725430116469346894146162620927657399531602445085839660271301796657554884034722534573014987647566180129476171249893566549909694613279569861629214725392463273126818116395290686364657571238731730313628706966576783330738090913749923140002797648362039157556922945416544752142460670554992301328032969625909475456801969309573027143101673890539736527579716251304553953624236612033527748613749331723512096913848366558465804406087295123489370819885905860949538551259003378536402793325877367225939101676388862631674176834571758566401301984582072844399918290583704991196413323985331874607252928309365991090697732567122187357669524060531235463581449979842098784091606683579230213819077936220927942412597478081089769547449908566778296784228247056763498134152229316734676308510441272022859128101830566247250109137276470360659928559746096022993699629415290272644567706889983470601360337113807015158373473508052347771644311223413264104544538372264448313051856615728162546662836195847629411760866850962341193611574016084500872657466457630776490365337662223705052811013940342605367309705026980531163517001854464330917525539635859613777012454917250576954258676550640598268130324408139008593026916756397290760048407982768708513745968287923614697903410793060663445040503287480430643086370945123351522344194581040006815853309784623299146490302010413391178158539455267058883140944764527688600822920941184576426301555878610515702122413497370507357827820009695788902050613612883338640012032570612880454161312283749668213335844780233471637421513936639708463447137276329790118538226322654825757619503490905749243857512500550609953489982184469430009356975850551252928587411897862533945987550322294244399803117150080750223301375203132522831639512681831169376445814823956410029423213217395489639837197109908666394172295476420572984982503264499584178339269404240933179699655833164247650227306669410682170500614966823507598740675452307672020957430439653023402624672967449548059538021350934488234991457010601072202576087893256217459226036782140844872409674813269857622402338863034505781234566425577982862774052306113694538751370311218836488149738124287229392444724269181139349080050811312038064203239730001278692290005200348439853110643503963010802939710283584310657185912918173599261696827325394751519303231215269249732816689470328076466394375836714081987974355234248815655362174180041792394628204901179942219785535570990596967873093343470812057348622110664719648423902771397035937455381446096926191339385428145142076739094091163808273615125316689500057631041214298054400198615202781912737428641441648954193610847494219940753754788006632529622382084972165291939532012181734715219745205337692443940391703475623618864104662967962105366318542874564301766932276062137285478485962693457410997088170741594475290669533655368843673285636303123162456435781831681555617021271042470157478124998199218205907708523362420575449040050016360214534326003959352032773987631468374458263283930534710822440712202963676861463052916741954553374496446569558216514817847100877068841353046095908204668170592770250954595934799338086296262880910663393130)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1633829685685130232042062089364142258508002968701549958322477498318921968901396946238807584158,27436566659313252466475005783508098053456305554797863116356564759746619283153063782836892835319027315145149057626814086753712,156514050760726435245578033395101903456720474735988748151699986162202410331573,23594858167529844208449983543747379276386774455,611520041609445054664205676505610766010152732507601662081286207446596788544611163796869048753919497448944,6694485342549331992102147870953657172498189542381026651641,41038415305642589288932744413310953964540214313368586729073615869390191353125852311344049919432217496616224009727]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 208486927942956581666746017468309244607031215693049981203604764083532038990388838429049943397009212328694241789037482043173132379331751777529534496728358940576593369343287146564079147122395189642202139155135560820132442824325982199130778348432415298106638557209352411643622207614554447111595357610287493113131558172614727171425638030679786962922407057773118144957908608427920792186276059152482841971781753940110160701726324681990649146277193171309220004025756034833661602266550000248531109867565016359266680051641587583376178851157473857552651214862728797488847844965840220542806041120446758673182217864666317382401950552789471420947461932344643160550038208351141773363966669746078387905836756868185085768986660661648997546696492973178624012237323637094228087528791562995093215996157138506773244991015807318728311685098678474008531082817166809785531553718194698629679307817485530932077838341932205414649792476012840823883037362073354077498685072407225001670599900864203390411605117184999107094391221350053179885037038816869478954352096495656841556605855543777186203508060485107274284350962785564979540492813724010442657173655234976199047601591151865355398995171892268566617388537076006017758784935438735508447770395517925236870667634028821678491898163524788878318967490863066843637511492100099315680187625013744709898783491093648859142156054391369427612249857651491971148918914762073491379229810670486655460181846452695364224407471147670285859207391020296857468968304057616395075910660991187677438260765821936148372100512557572304760994751788937979924357792965154551949169139246852127427741398952063241557625238161130555444416654761582797053871419457720009636465066926237812694228598927601102350626496530626952888646197304613141204972413693806149559795031610064414421547696066423704624562265198728523429312627969906227082326490145851611283916959638275080320748881252084437772450664087551798489504015832908816177368237887117296301043151050827844261740486491846105205984205486954535723989978085615168293030548417846704488947001375583514268949015104176310488554884279680908215663640108290458679918789042362960386835014884454025511855942102565497905365026322630989497507082919036747234743903868462567213457021914366871356132215174524736855572987844549913492390860779997887087203260244019450916598908734442494927638117187179038162001173405514343317511182895044208036217535849474169646706319446853356462378814902873927681050188388458352077215958184130038664470885040174262715801730546880066125064328370220617792308608452132661891637316629887379590766777264929272912346355310537367874293757727836757278139911537036619124729583047448530427038640109628841729346743746834131192058731838263946789053693635031192429338607564263708403112903022417292560150200088265)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [22942267015099160023377935985925461274742148617771289894938675068997859477518289012957404249839103115861743457851003618950861105930546719,74648442579277960774439169495313814210223722229931843515782007744945166862483013345580792401994296909,22149629344506439408336258877435471,2572472060064605885494559441998458617454414571075377160652223606762349806455544768583051910552472841410760783620154175064,5094227547768062096656256373142486612996699132858990162051837093272312525059228597791744556246058272301149645080262454874,74648442579277960774439151402358159113373591214569611533110676042553191881901798924410597031750512378,611520041609481727777164125540635656674996755160756506622365386720303058554112047941492403535059076886526,74648442579277960774439168590688117043690945483283523135407727641273411662132256274073397364575547391]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 18937947866450470212529938179614980345395556063421665107614671794299718574750313473766462275908903383283308938988245536077887842057608721673668155056562486982322023188933342922105003274696195507031460155340175705884370953346364139967468451671235669198601170218379485754506593493868597877367404981670351251157018068410434138938730013456757681818403789031524548248945915561912171603464263807747214267370364293739485849042285568127724576063239122456660237740608717363242805773933003548850166827514951267306653302194908619017616928796480522167608709849511836507130483615157943341130759752602340147766363970738473521238657383854829115903482237887932368032588547895044205440828837233785822183000690930420508645926800885594870223925221773925211532352082537023844070870313020866318238840277081082757340129740874178587046501812359413932717388950358149960697230428356205458129706183098961112082670214269485448946686903697074114944841039772057353561685317855909486517564128924479437710638979508751792025346052641838709369546296557389570437567787611944560885178248444049246670175575603578279080714310458716746422636683834696617866376562468612142239153885526201475970697011908896952551018754593940365795092698644641034304466481509299535063398531218083164045044806885595796302364086257328760157665880486276559827106537335880165299869494677788578601540411339304497739695889358462986504026747863299101537457250174658116043365861032757063003247150504706939937116803030670472305966191183619475695973962755915274210444192532118289000465556237162900516506865688706509155185363806104367920237770448475432872838028202405546841361017566311193146105630198899309193629307304571412686242346924319474073831869188811581890062674597510979588708887239615901044586166499019176308050662487813264731488340326203498483861672354948457971348069066246002863647106475677806610425173386074561686023962993859743364357145918625854261867719926828334426289819559277584651288652364648669871714973842107410389478851307117524027237940328790578944925831850541335631259921675025750529485543381218023603373907409557025472664347737097301257540282385372077728364563887796306847881876016386115271859051917637536317063040728503195007661402184827621279787572670794886517661951163835856621436419541907637621931856060352085211011861428617407222330386426246962844878162053380666153390519188456246172891409842483157302632250336480606137139747727303237268893668231878543994069308297035468100743099892243339598846623122740572394001950761514292930057676468154779969258457988422988594950725616212991180889381051900041080728690626814963411632062969138991322536529013590869858652984794621384198389053281761830512305370947186227289292461500151139931041121914579260975981417846614215022768452172501335796527421057257826840013146549493054496498469390148305662)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [65688718254436743015734715462138140687992862641483682081862085717371802182312229470789237525365899491604879749125,19105719072193197612516993655070651268446092288199573388109026178912858333,23071920447595523067702954170414077785572319484954649592139113221112513814924835795176,4679299418175131247746885388314793787621429924172270349268289391112612282728021825491384051336990512866504938,38332820833690675181542486593833746231204920233019285652196931123351217343099315677160511926830849426532895666411,4679299418175131247729477982229903875281998475910327181865560767710985454240964870943673738587726624126513388,38332820833690675181399883630427372546310131514657400273842673809088392841143979119499072050663018439864425230573,314022468269594011086027846700460246645669158815736402406966742360646626734955645551276974641725661004033163247333614,69726994904505182023785680267660377551346994577502119270944010728922143722402537688029033514051678447,38332820833690675181542486593833709175021714177771553822678478006801869461777017796830857896973531646382246572272,4679299418175131247746389765010012763326048959107248782692299964454283906905698320703799097776188693567090929,38332820833690675181538424955083500653004250644656190494950780477321856008466980336286784478123611930540608958706,315254382391989524373413863296198271345028028624518541865431876921063722781685677094808190504241837400340399835427059,38332820833690675181538424955083500661146434099328976804416709129889208828886585840342850675733382307503897948405,69726994904505182023785680267660377551346994577502119270944010728922143692676260709524916737201516790,69726994904505182023785680267660377551346994577502119270944010728922143692670215785152824428269252855,38332820833690675181542502010854141635357687648446357824291970655034376831315166785401739487064299555703366988024,571203542257706451138852292752673812900634579578897361067573335891330203402192281428141666966860841726201,8511596057678855227512900423298385931560912424011489168816407559682878868736223271716485400211706,45367538330290874617214014051220074921838097422691932730170052722006626819752163330689724073322910950365530251964494301475067,38332820833690675181399883630427372546310131514657400273842673809088392841143979119499072050663018435465036542204,2572472060064605885494559442022903546493664813897240664298675300630449939719996739303517737418667781898684996354427695357,8511596057678855227512900423298385931560912424011489168816407559682878868734157200336036259016958,571203542257706451138852292752673812900634579578897361067573335891330201373921594785258214648219225403647,4679299418175131247729477982229903875281998475910327181865560767710985454241208388604681644312362581724606720,38332820833690675181538424955083500648480790780634130815456539107677577598610524497809582080288747830616078266625,38332820833690675181542499026914723176637834716161096466153536082508246893141648895142791807435485379819856834818,69726994904505182023785680267660377551346994577502119270944010728922143712499017373745991314858684675,4679299418175131247746885570536345975488881854507401721737858746508306909337712310100450223075932963810160900,2332241097478623131453507368350470399136192968958232569119427696636166,2332241098885061767010649085350139585558068889198163239337366682448190,2816396549173399229212222793746978600667311026878078187726989137739787981348254061,28559851305147899529856113665651086,1039013190634625882268402717168979794056775772599373488553118766887007921172197713974684398015,8116614245978826956170664216824098231910119950804255355328,281816538684227137607647391347250868673,2297891170954205177217217212866,4679299418175131247746885509827938569974916971284383434625654728581873331097881215866065829340610958442213827,103852613432083728754503512030113728177836120665003385742799303,28559851261624356414425208422183371,571203542257706451138852292752672377296954527140903614946353459639506646912082763637907390277711967662540,8511596057678855227512900423298364538796414666299366427058931445869150852827009647748898833412557,571203542257706451140066705392158587824961727765988538652607341508941740650737853372562917590231819596240,3019778983489562137143865890696496751608819814724179051880089248707034,15745153735370926483165619799890099252045656541,4679299418175131247729477982229903875281998475910327181865560767710985454240964960081401491507194328822952416,157799550364095836626872052242728485175520032875199144616756694626749337384359785985469403403313577711628664276198277553373279533620063744488,128983095350493317943826121997978807315475684504043,1508732997163863097923444534693267451703691783807185388,165507709651093318032273053469594235374,41731730501944507414718420941792850522120146730980257440861904128923804838105636257682114220950752582793817912105996623393267,116206206350155187155013536072111444295272200390239345438964023157733144653942808304377586223608345077,4287252296635988943505770636839197316114795510754323147037867595714396329589023746326949646090321221252593689443327652347,69726994904505182023800517938676694709424488376879911099916308491392817280143777433636834529327034876,571203542257706451138852292752673812900634579578897361067573335891330203402162549105500884961630001148413,1583500491458453547109069161436386747835362017735193087]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1791832114137864549314299858479133169229735197475603676048647592980501276888226658574740419660552718384749329691147336922019441040565301405034638551155056970846123439033915893572390492128255659629762669824622518510348869979136112568068277890015180808167534477113910430888700757043399777317771584743822929639962760811029403382109666693900103729351745513169501219283100765802226914062534697257591047266269744843164712107239509047295348793343132200523902990418420220630364950823016370829566647268810537208735789487789325734086829584907988083315374960613876902611119019249150155730035516809878515997212521201565024280612983581454876073023456796436106914477602142248802147228979980834439203952967083504588105666859714499321705783148904484920869788709104824701896935454159746441333187732871800751734739680074945655637504522885163346851244700225547555957341900006331186672214859190014574014976947882717709126129823911966231277043148567061884168709242773836903331679153322698190371798249053707127644001099428921595707714677804704324074097575027592716067802734666098546792498494832176465702936377185853786115127728971319503717911863957596159635061007715415271193362629999989057869576600342464436325760637463431950060797019484937937162041018911880497067636609204193524240928490296387730060966299660883421030764347133447985213277615175940709034420276262097460472459030566142409382728188404198869414175436931327667225462138856576335676029357415650803655576124869937267027307270320873158596303990574684937806439163852456902693413966175273399610997579496339332267617015671168412272028165929680862441428603916981179531355038564486529796204405572952637977692485059559704831130010130337111253466571096742359958531085200857718204804375417673112860436997237556017058345093687854456869795474051951237177455739970206766011601917126927821533544416700837411048433347273027005954652811357960607935801747776645298023329684124857682357210091286328758585885197411761004614760772276533134650500189335039083445007483439526969333781030478550532296995536737007995855770793898646294024891837182936769179539114403514124775382033192208554869758429094873952594932149219110588212224892574101804868189509520148742761682911793438291276657796912800678292221440852340584941126429690170440526437361800547873700685989459912729013429708172500226908820416561371496750637627144701586547566543409813643435443853068418676709553828346721478998773053404381864391089166127470981224398058562388139676138967922067129260830098650659401147855560550248802196973902277770024491452453562544150904759124112224387859973448941680201568571592935528378901984158370217752654941217886492190968897667813300586160260693719425459763815510890122989994286139992958719326024340074098349851050537239439531746008673743282607795463904613103959085670373880795573176238905754122665294409276362971477339665829143533716244391138705683873452207025832825389991751129015924433269873929830529877573738682745212523133067481354041313617184461282012631744863953809434662802194485005007050948833318511755256)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [300354837178356137559319857624356087415821602839210467377717384876285107483137,2572472060064605885494559442022912001595797460007725848078040386105172182472075688954187733737926642404818201272916226562,8511596057678855227512900423298364538796414666299366427058931445869150860080564565436673881649668,244597424645315391850912364735225049605,30343732755711160325528212798648839,4679299418175131247729477982229892114485340696807748115166525443163337192151742799925309718548800582717649434,4679299420636222197724619482259400782630602545180813726696583313506255868472882645432521226766181486060221166,23170546457032766842864313885018611628627346725585534042931997309195139491816968528984236225905485339834945991707761259113273921296773888,40891863459698679828973265371280129,8116614245978871633890295023127361814861078415646239339354,8511596057678855227537327304865283276252627239211785372546526907807167021446947595416039657157474,299840464750482204119577444,28337477643101929255781,233962301564917944548577176365174403943,2582563900555178183667005867492341577757533707714208854362169239763396543305209269351362124412434059487921003407012377489,244597424645315391850912364734956614546,19262640425304667556991217314786192038027347763085833083100182449554362485195464456183345201500278989914542112357576092239124801913992084,30831689188533410014848156450599829,21073691118513079475233297411735205262465898013247497006200470591047275911089886719225675507076841757011516563721359286449064,2332241098885135329792323673735849439864621381433833336828839524938666,571203542257706451138852396505100530239717040952707672338491908481837781931845328588062456227276460766126,69726994904505182023837571407232635868919351482811825250071981202033087158290259112619556567269880779,20717255038961088545124191381332221382199343623816232625230974049730107483054507285266168583003474285903521247588257817883994839224267733,69726994904505182023785680267660377551346994577502119270944010728922143969990545545105088494950265819,69726994904505182023926506066134518295086575278905002374540159718634338211400161315345675004808377309,69726994904505182024052481524857094750663768286066868171721358598594885368300067577121363965291639775,95247031415520709951905511372733811551114815882737044493440293709721030677150401309773355368458431856877071331841297467176937860734510757130218705054049942410189630755783106843562221563393023]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 79758294889707669917746641783843129005550200410046429103844850527158853326897787915810768106349247170629337388103858876387640418605352263376977292278035475277161023332633362233856570732113780897721860937664710689270745547802721163152993730660821210152266999109377770131019003121246894280115634160294984094912435293748207637412931841217738055488447179898441883788482183525050887271897251201562788368091090284336682605846523121961684718437394570062909614880924639438163024781708818637342958380773691258167298196046520077743113377729052929148639467327713430498084195462019740847970114819865903784738032411070486682428731178594774978944677364474875713564951058783976596560590438837001869703468462878535265783055887065207488161805173407342606204291044484552365555881149457791210598877095662641962251516824307438976863072339208578037378026459212774987782540117409256889700676874307124090562686138739130708439892426809455238657654953313098667318759871200313901238130801288390451605312851796620274466501037485403416703892967111497948641547917836346032296475292926051914351472678510263494993754571198502828870582110442574156333788542583249699040753738814672346199678262011643948369127998971056637722058922970940505954581220859982197421630008610659430533623534606465591380184246075181931387319137666710324584773775401315643358040910038296813692173652671442457882927777027603509530369141867877154955007636208350466255619321678253158010003689371600659759408147245910036606396535136548077066125103069637147039519511183346778399851691216364590893408892620949650828385174534976301148002514402393678490476866944787656463543514001880628628407103137325463385321830466192237748529237241547957802349177847461674091852661888203693988993918997650783454862104579659412018719945962755588283028947556198853462230301901313789210483609451458159082681841822305839395504853423071167935266417900528794090655420116702866578985067132455013379995832966084858425645600243987284373733059203841558116582685797591964756470402409485238922064822387568146430469716525236636769683959526064982806649249332972727050780413909423542399544139451831085499455507773595020007547080500162875855439130088009573053648364986179209102418781222992691622027253933625586423806155724096879919081611436033779193210657404166795772218788741728213017000743769841570724853570755290688450638940154925868452205610307997189112217625544401092483963789871194973819923571289478209176554502916101933703532132000086418863297346922126471886530776545850312557685664419626002285375503592703589594334846634666847735330270818938123585385963892867337443629811570689771730669814299033237310040335825889743036118948171327004101094389563851825747087051086256434245746570014640481166531577127374155891974185614638999875209086990938882679197324104147736353878908836153569304384879618384038603274947703627699285152636406777852839732395231513114639163150167832642583171390459841695554759188017836843877923206792810916904837290614664820973793)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8511596057678855227519234790921952620717694272804177886944453472703160659137265955622219736528278,16719242843022568825094874973319671197410509504287933514806085702066719210148955069893724131353716199730309374209715348202692173801567643,157130338400843564443726053226871340721150593775004,36541956938209240966414832804239251042351003579806,38483200975584658736988989523822037492563154851159068362228847115836301329384314051979171236815415078358932895136,2572472060064569189516703133529696395984377804307551198859717566732007053632114802044463291770338622074086956263054357921,173312929573678060991853142935621380436017711621975215189052309028860386204580056453179867577719705284323558888523530698370430381,169496691663153560267213718483648329135,148890899370232367044355818962690258353,164843095663143071054422709083203909043,36774836781736527150140028494167878783675323671975946564136569770831099319,37484418605178031765825618570589624,63734730825571374694206670093229096967992088520848168080295547614556652987089644861816599260339194029631091094969,1310985411994691956722069113837708358611769093293705507413207134552851764621623829893490352682013811807569295079372923090990513517825161649305018,522114914923080701494941041403732944516655275260780061788653644226268430090343905405079066873885010726166649345521083,27018546640057439409997312358266302,2332241098885061767012476007014627164879274824556737119565384484238783,23070475260998462670328319749912394590980913985363389907571079820666345055691076646337,12677320975595756876368058683646961464661400414130974864835,42837697041332573227294194533905860,1698659312732468847653549766216987039200715726804133454796494513223109,20156471919944445779033688257812275757960483393189949140704591888601583119732886844870,189002986307641583888109191903747813457365360448126019630220308221193432646777971161544139,3712298222218365852659324692430016172230237070089963860406110927923836686792532468890557525313991433860909851008638760423,4679299420636222197724619482148219568584000744965024066405599461266198632465499290450383205092782440401974764,300354837178356137559319857624355641390027931709020436545374129176130254648813,3487491441347079948009930475480823580730808511481962039289529666402769115983033794633368437984437637448419832044375772654917813178191869497767862182527609822637235781088767]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 4940574075833080274880599413192362538308422994603952645582590180008547640245939711316747690806055880942794651701740894157878394639873645692283201212812046454766988225219109896934781518363227664885298798834562887346190328532252199197963125388307505685708568931568464949850851286057101495749479036559716944493133113747031767080815748437003649635677481674928619507566648027677741143928619357101799791735996627142140235082166344918330400914673615754836010226422569225937725604023944426078450748996499174916833985529059850362680308580778467936739608506160115661055811382711390571881984339086338844737440595691377943208137939261914371729990182618917518228441445838853623093063525407496782976461366197294170644950097077847140312169804669783756133607333274693111054518833945158034091919460001357700268671035934301620387007081813797390786064261049294775258129722547842358131826293645821884914819352504501730194462695826734801648151704459775844374525620447630006420186019989298138586039049692810809596017083689709183404337471457398247389688501123294098777578675397768787195769823363242386235314831694290996543429593317331967004490966571142220578875070678294464561912059712370081806944205182413560241480470494742044249961918735070182022975019611297138672976160060258213830932483889183281662643023145124071672883569107258678243700215901383315770715830804652875066387636951355174525462890045782829147427598683668823518533605953697459262324972076300946720029322353827719663917151339053437894037994531099884263903624217480849393702529855164810538910156925626398965463775633115507423956828795635278400646140969074051136974096706069549713391322368804089502718549503813746205029283681708687038043909825776672025669604666744935061465979137865307989764036068724083500652909677979082192343609805482668065094309293341858106273212682411027003524484377569925566746111907159118221616854149300277579936044229984856890031339464840086812246877632572820164662273597187891183660370075358217633449436338210256743248997905139563818088936486523079168793885474114749821567720619852665019661201113779642735592326857792896383057762258382664730555454909335631166793884755673861715018217256540221076085782248341348390461963169165790991837389306313030367123341944851640233253285298049581513589608408054552522568611348851845200810260588058537032836276673098072002327996905527278386226904408106836553149872885803032964681163771431361803534260531945284165670659585980697388152416302473799838931534167057741416645263731883941839135445672034281905693673636464489172200877556157824756606952457999365993102608331149617073199549639748408079345011823680396761214123747558823139560674818916697628182647212074181304083865518768031240063147532890358301031624218909193768915224979535831761541705008765901619930247049029524543923223720948408549490666869981794690866793263992563300036124424)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [620619930414066899525805527884876303594514202049512006567160688260716844737534248197541218280102157103670734574696021,55317554208909956405450771633850408777211022782126515384484620464205835837329043354103464519557968565393227363962,103905490564820018904200896320458859344754292921346988176855511843737042337833612746563392660784133834,689911107585668202033716059986488070297335732499754868574446492059700932994971697290103717607666008307408,4199373111202884625542819264209,4199313873395001650944229488338,536890667246717432475834792423715760804244375064683588746323487378486533454671409811397134890213580807952279319721683,536890667246708469942483382373590407990639065358047793843139813328470092205917292704337679859947167541141499197634260,46299150691055975719405174484249069747206343234666429508549485273125489824698823244833005346928177769544172025558,5659072544369659113834316567971488448484363881823657130394720136465582704378486253767751189884572298004211523914884560602,4489115818083072161882327697041977390585366659176751289567452363601627,379111964865851286549142397426639243051078115925440184328102597289796505793096163225213436893311379891110102288526275969464514268,2351396536292073676390529457371361332767010223991356397907123434949181714729896605830196097255246180242575788939621059942983017805533,2816363965088748691798883555885371766349157101633042389604751887963091800135153374,2800569703991596682541251951406916112034208623588176768730548010373087904953685938889467778577840276038475683327209816910792329639647,2040923198611153421032089230141561425465150085972648134131602258553066309832636116930386246503139184537391281031459393075754173576929,621851243107684067110991790023339547546508113728503686372666164741158068870406543862027071095522578773828060494018275,69726994937104223029713972373206159244182882628432337500656004582933685829074511358206096044042860260,1536643414204466131293324433031608509478167883256747843503811899611832527457092486127692338362486383682395992445442288827049222218304553692018406,6770979117944948808726282135320855056050322589184278238898269885000660947514682642609316266823484430862104298,571203542257706451138852292752672377296954527140903614946353459639506646912082763638645296084850799916783,571203542558132595479802862528293389775162000078822682698040257191158685065608433624203555338086711932665,69726994904505182023785683886494557904951396837722313722471168481951042483510035047210570783234569980,571203542558132592495681267022256866023241767550279981945213065434733939214721420341905940845089567913726,571203542257706451141402371763241729219572806216118821088621514941755674986927696638170170371228670473983,620620080794188634713222840923832811401932400437054680402600444427977651955564061841813171492001748210161024134919938,68544546035089724220860565979049944386120017075191517057605118385564636726614327069664548696695438619793256724230,522114914923060541605010716384317790718001347935782585788118909789674137602300515465501279665255582958292589839759113,5659072544369659131761298283053318831653609118935047343978503240550675571241150679002298271203986510864361888527765583626,46359122283476247607388555534772751199772175699525563761819650524395121093464383296917250347848771601761270031790609625364235,5084119701865993295570721512848038391004630233428596656945783092273544390772563520441175600403948188425528057137964627724,69446386386874876380618911145741750554608044352749547777232446032302788087516675400231667984824220163961207764750,522114914923060541605010716388794185542559782120687534579234908634130909843024042390525754389030385975377761816131343,562748233813092348292673476487591499590401648754408527460655906424756078775548612574638808835771176267570315039717136,561516921119455020817289756500378297870762603997864624882836081349525430640126743401312022163143317633275687977727762,5538029581334335280421632140637596637092626244771491757968802741311426387515720763048910719055186438089182475286204233493,75759268849373400954552964923812398115916640568410103451241748996328097547071975012097726565939618558141869963030,561516921119475180707386967734661004222159203841562239018179935405485771090708537274344851717565302826364696468240152,10055269136042731213352980692946996428478649550036659650572613172369991473522811026492736125794404824499992345,620619930414066899525805527884876425078018923435364567195836992040613885934285511138935862355825008960871708036806426,314022468269605210631660088126122365818332230710540971690491415882957950405712544512195038367626166820099906427008795,523346227616697869080394436403364050580285842471534290956891995644230722523561379862784373490447946924726441786586909,38332820833690675181542485101621203390316777606032851059962358276031327128409130830336186651269002948160058930974,64636571177354065562766240476071472699947795984302637920212873655879318774226108656140253412377394967917013088031,5084119701865993295570721512848038390883280122098637889808815146491142822581588016304240778889962827268710347151669049120,522114914923080701494941041409700641198716770831305486184084840089604779287155925459259076105178369552358011706652449,4287252296635988943506591223004133600365209534572355619692012561722262270141356116373135574843912325756935370296285837091,314022468269605210631660088125625042581922444068385581213616555854793708752911181139744955548054144437482807997085477,11585384211127971270181000338604602434165049876889425882125980232161760082113634037059316889460603973176622955215652764512735014229751590,314022468416407041380093979884166349432014197555443188636699860132224842246583741552853200736506621836088908271695656,21156363473349372679669573112258469284541842886586326612913943642145786561189827047725912433784436601708305243043003325593386,4679299420362815857126742384517636111285237933797291780108091169226087694587615938970161717079102476158875437,8477342088241562013364735431230419925844806113056623692393932766976077834825107921786178549765039832535512879,38332820833690675181436559230851773057647612280632955548158443365466040459534168587280593662983368531950472116016,69726994904505182023852392796090616056542807518966418981911944166549953130438647664985973410456778552,4679299418175131247738928763004213918544173883007915106783463865935795140525021268597505407466290963902740329,5136238467866137367487021622276700378336709880021013718634369623635828,156518799229632642889552041851075286520655192241739378764819432329165565704066,55317554208907495314500780970566693093636690328198218188936638715481620341487272439024793131011969754922483824556,467954141136393348141128101965698978630882770507964671172465254734994826397462505647811402520200227980178176272873398,30411147036411500065926926378455406280052587116997138585118401911318035916267075836253805319010589577719059640709301758179309,3833480324189334307972121411384496423998107313348768749859689852908056340676164481034342564007438840530200025909606594555,21073691125900955618718232315085778499603415625016916020388049977433489130955499471145629606462652467320753976463513727645695]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 488717790950461151669455372102479406943594439036128863668591948846295662269212224723915106409135465691625553465180322029103586403390442321318656034308346993050260817525008231451593929581488793967710753798926444266206952056073620588806863843818063595692046893814746733672207032296269166943364108264687649208041885740790944328289829841221837691060382033900435086188297255006111470182792826134650733064402948975936586002190053198962743156521536841053793935983458105795465858266042261676522078593940015863814103093984167827234468723034283587103199763884271767672559718445917928641998992538377121823231667388469433331127927263597560281543178606186410312440185563926057303165387684477040641573303722904642808694844671924014068561535230322040367350781860017307985503985254187016584757583781509655769951679886745274319512859147782088990223133154860130464031447986227551872125304062532738749951012020575272847319945527809452385010564066468587881180502028108478315727689179727557251879071948788976072272056063248673781971872528763070783575609175407670712052029772005665746616752644485735600181374209095456202581082115779314226034996090216040378522590104940190821086254772030497327676240876950214157913194563306257733327760629639110030716643214264345238136088983755057945254134988419350322034897189704952015008044300674975300668211434975329756365362453349284849180663694684979131633607624621759343229325191646288076002239467410493170592845501428342231585564848829771091862344799379843686836621740987871996824745798420039683484234637176321935626308618308147839626485632558171230884409027566402950657689025128242685383233835612447464348712748005339762789550604523024830314704881159996707523583699628286309578247584720160800574926329519851710822332874845513884790988479557144814310405248481711547404979109918022141091534076871147576998054946351995642747431892172946369852839317246258842562060614313589252241497375339979707406476120129330963121853456805740665060131718941171307279576101826049781472187771593367824438596391371381933447006906708941881184171449917077628298716358156817840875073129414241911038866616619542261699121712128921380312546511013901279769727497178846110770895972747193354353767033987885647228880524815120689121716700365251441251287075679421116141308418967478133074013800024271147612834378596560398717418961263246828289851957882854946950005252939327081230163371908968088070318090411442343343232646946783154459745780673962895624532360610426461349486618556802331676811115534224946032793713792910464046700241941914749954523959721301675074925804739217078558953992851856301283080692006499130867590514675759471791839139440937877908231812427793862257713914335536293128846778835789527854572192966943786872401537611778708557195837551088943505162583243680317175108892485986059064658123725356069536651347557117097016399966541031974006069441732102516325390750948894208541203032329423172669363959302899972598595897321124240241155721721573259347383814996386867462539532895944056090209240060820641780734004535778217249632338838884298151520628104702431284718106174639016773852)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2816363965088708248585864993670126973048764105716287064038325001886322322170820748,314022468269594011086662073789558343972512067373661998194774050944162248365235998477259727824709221267261118484691231,69726994904505182023852392794655012364971837623971855466950908065092658473639884871955690077273831831,41967578813629230427507284906326030116321185704526238148315089651053476259,103122393900343185797569853484195323163810223435379945815349478582120736103621212291430923014725752901219510053980673918324761046051339196692225763424683,13045119905403570202370739305821765452081515139110610778542,4679299418175131247729478832206839726929709382745566747198931476569688910713688045723537163917872809692477881,6770979117944948808726282256774726954357838131824492664463054558350896270660203574711640156968102290710968765,571203542257706451139398801773813861293849293815577439985262106489083104072144778848364435164771664378335,636942899557956382493936369655258094233986135373881530712517325239452585470235418377410543490952895562889034513668069869973209676690954552095003161506462190,38332820833690675181477304426530424078980976726706309171119973500775017215557864421198011916184480559437415823871]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2908382359403873628866000224719873869262018444759810048829115329169980658736532210006952936735761990005800729060582629766983884082696578592927994938760951074512833264460340642597119318981028824830706997765042096164968047825179181887750244159115472192553939036967203110422274224410990589357074924183657149005978132279861950641890759254925016120086839738542566508563889870407021496239990603309078922297942946410252481075628614422147219366842851319814234978652357642228164090993694605704103615333315718760938348470849327573086610477576082837153352943361436675343147135180936705862769506275110091139710783882970466493445339423945426871823450682101981832784632901181608856239712434747925644670233291537400251251458122253755542105306211809467668432487662811285260650511893660211727647688530528757040850893412741546492717380988416703233813673146746957764097304566270807082001379268388359456339838310683962830344472140636329403712945148922985840439009938317438737881897590326359877597295567008684790750400858656841309383026010005601005413413047447868775145520508062328396603459057869429504115595609934814043977552140316266778914213862830191687702589784516747105633709327827949688090245083994828825244864162358037583429727919079616691913272977078796879551266892065119019331451910396561359660549267918353739334743417850703925238456173752642871253638942906206705864057789292849509035001593225215409657409552561370685045366267226986186144869275051963808419927625089611724402189102765561653892057523682853361029961066680580489723893075212384755153588091208059793004118549433841043204852034675786751600500692723354514476410825179161193728540086105240490685549758037266062090400691763793253593235129373973799966212752129552823364082219305514951029799796889215291303773865019652444808473831559774680610320502464632803607108837784574914424711928975820352844231371609186761499966183617077190281741116394997550738811479409591485221926326971831046759513675619879940518115175460750904343339051934194964512021097479952796605986148319941416721187994509496602111045917399703822203999999957916690411713697422590241934642123484760336867336012362967962628159969036633444073502449196384499664132980871920919922237510528238194067143616589402572613973657703323020291097921152145638905631710278953919192414865603627041928352775541613426507521083035025958723618756493031575317064007206411064008826455431381562408738300510762172972416089498812345757684914046266565545270756169331687220510077131250255564642503524981615426302853042762613821426521761377942936888607758404267347271659265843733855219593240498677930185084102605879438000848272957660554610660571881921725226373101683272995800920289580141120013998503184193609047876691005103429290457428799456954238971361814871798864002165694124025558696999181418)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1350389315620205094486918522841054336301684,5476927231745397069238715464318,164843744254495246859050933971911621328,8511596057678855227521044042316285689083476272457501888055530769664631161329008937800159214025454,1219691643706588112380994861253014789602034,2572472061417513208283255209710450046463656243882425430906198464514266440152801354259548597077354569183241440654467906292,8511596057678855227521044042316285686271187569444938635504660816213561317128898872664926873303826,1039013190634625882264758352453413639989796712194746878303092217513311987832400687789938686748,2572472061417513197083711012809408494087709817620588972617297938399121712916690691156599013076567606380685433349494389542,6253327187192516643294869165969025548477583723199129369390,3712298222218365852659324692352613778665499407331855528258266025047319332626519204790800280210233893881998553854385437518,38332820853851932243760077824525909893523402054823052552130594230340012097912346294609153842398333592867371596627,2816396549173399229212021877421652250296943393065232357782930694174077368748063577,4679299420636222197724619482222345504823267029579717518197162422244649266036367264306081683358899160932793181,249128116522294092308358659108199267961414966461571983098564631663277956713830900460701101432982910413313746766193763085394754403,100622044936076227376362615347833881192177354733511783564754264302417520842072670278978727974883408759,100622044936076227376362632537709870757259832475140420817963753592391603527658695875597636317321739254,1414231471828726090639736073886037156659127963834544946969731615527363033775861213648961177616222201204445770898853665731522603367423]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2269673667879949159721497894189648286153435950733786559209539820211796353890081010600619149020749858848744134445823861502808562631498306398188255830302043098139816505993891686106817883715469207233106010594595737686419922413865994645741115174684871744312194921035599794931933980869938823170976817434116709424547208925207057825913593842407235376223374727050133350077323434479695808511273903150691378269111531086335312118681773380118519863765488738276490728165342374316574118112286168396644230256568922263261528993361890705596597412947711585780720813490322080796993510914726050066319852253029174316036837607038248076732438216465337206238872334585630441046158948415875512608758536744365287202592901806448411072329171579358819350895269461524473957372827064621176030775158032314174148260063192914213273554519141996172217553729256224049466414507949747709559190572164762567288772795656424179974371481695948919808137711854044821684185648288976153612385226999766109284337408930426264955853317171124402769953216094052148499740846882270477436424365528561761054003132293003688493639168962903841529397652391419335598356015836830590920955578350635807772106716264728071986425901931850334413504305982665031143895501262084538324476577888384042191650511889599279696577753831108570273000539381796841324677839334846576187654976934097703805811397560453389758998404809976405626342864439145046268778619823499100724296661669461442185120820489194382702038711482960400868936871245799236396324571416602360160303052063817893847939645962624854148788448725069880491246878518782444406394168908354948975094333028681193368324719303902503078615649246433179719610586800594184891115595775386502744630800155629662527872720136654953323120101149681080934548907744625131092226405455101081993337150285918426467361955788549833056684047794209084853269637701576214446637778481227114590270165329489510468301187646905125318103660709680837860067509476642369298114223155762937430973456070800434528122907484087967572387016379987696178931220379128719178176607590493292048800806202776862007328860609654667191209276248155454407885230135454540607213256240838928454331681940015687958497462691962524321139169213839000079831468859501763026156609574881796575659974466516574316130827213460137758056671230873804127309227308157912504199613316994011199832354629275825770755862143217336243156833541818781683911488951643133965031327368724698619618710403027865850295598086852192858964222241152319345190141407623104802779613111425164848497201016697619008196968052628517570089172647347345677707599109549685150048917379845681801978754659412941659451959870695581664186058413614603309086449926780300734148414518560140359791398008078919688091523777397752283032309529239935297446008717424213320802821349430905731879598469105598727707570756579818301386248365720577250150642170398346580838855694364760596724545839388896174431841493084676054466189635151802)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [126832664872390854768647259820973344725316981469085312292857936708166491200907879722892786]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 499 s22 15360 (Replay.Compact.unpack 499 15360 7123141585686795529713564615517843365569532773180629964542303576953977974608667008743111302514503801013192525767587899378085233303091943634119460272096316915040742900115913087031807071754868071555613252985196916354607362137710960477284426894534575776349289358159157655227422956378111728817270606038695302657002380254304007082742691956921494325179669561788492212666281455669654945746542203698348804836218525957199693442894652542764811154373714461484320103909871720937767011679849863502759671550639222334501304147047864977092145156121057102640613067453850173355475907785885395554640110812158820105339936495382745109832940227807342516015454097081829569613525801667150303379825299777054500923705681720020755752980480403884021821950663507939324692426529460548722099733022048563881845652663568930497124838429245849585257414664257353538160557981619624767605443139941450409209227828745498584060539252210386966187813293414741823625864694386419855522255466184863599084395193450784747401923460414655252346336153259463032329064465792870947182919433260618017127423236372051991720072808982675301327126328457673642833267185219207707909784544018077616771005035467307055189462973357573283961578066158521439364314781628435353212011196889905980163676843780148314455149068368793031694977863635880498339452492147685028953922127893199998293950589369695340729875467760825091072148532934491034751553481022531759603885641237511028469594545464134186659164119712037853898487859564292563304773192656179365109131047197705313818992542604794943609634418946677352069515183623918936425926360355992865151897327770138149135421938745695519966019813022241588739197216682017862275089595088333321109693316836160166483164144958946741645843452029468154230930360595614316983405157702397850529671012309970266369529739287081154574918689705380935367648141551212786854643974515826036992609364806793690191555136624172548624248445354683919859503516716805646775675725852365927934943277177221614110894518930748409725958142554923797606939731201362958998882558835901323118095365378730282789836806939159118107094599822147540534944846355471858341675425334249300297830863304459757733143879549983786144200344645553388501779906260403555070892832944500032314989862441432083630336083423590916342779638109429093503983502860148111900631597673475659815866463927918542879518906773128106658349300304026156655410836702747315540015206239948786392722719144117321647031288061355488470262672655215780385498507268852161947422071197885074470985577019840109489779461229520057771378187858181987295153748441851225919016744712458760986787796334861324131413021965576911674465766425637535435475130043667742581461976085300894955462491635523098533366900266195286737169422538696352442939675715674062251196993994445266900471539112297537596713833776386989669252891617004424)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61516314497028527207457439208042123683213071049137661381116930063171024322568 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15858
  rw [show get s23 15858 = 61516314497028527207457439208042123683213071049137661381116930063171024322568 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61516314497028527207457439208042123683213071049137661381116930063171024322568)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61516314497028527207457439208042123683213071049137661381116930063171024322568 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61516314497028527207457439208042123683213071049137661381116930063171024322568 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=45 ∨ z.val=77 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b22,b38,b39,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
    exact eq.mpr (j6.mpr trivial)
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
    exact eq.mpr (j11.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b12 b13 b22 b38 b39 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b112 b113 b120 b125 b127
