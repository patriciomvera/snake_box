import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441483431939) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 4210951) (leaf 4342023)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 18143619719177) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 79715733987337)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 31339638366229)) (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 65426780774423) (.fork (leaf 4325655) (leaf 18143619768341)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 18143619751945) (leaf 48930482233353))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 85214231765019) (leaf 85216110813211)) (.fork (leaf 85218258296859) (.fork (leaf 85216110829595) (leaf 85218258542619)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4325661)) (.fork (leaf 18144022454295) (leaf 18144022454287))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4260127) (leaf 18144022437905)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143888220177) (leaf 713101823203226734181224775696)) (.fork (leaf 713101823203226734181224775704) (leaf 4227361))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4260135))) (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 58827831877675))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443))))) (.fork (.fork (.fork (leaf 4374827) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770743823)) (.fork (leaf 61026049810447) (leaf 61026049777679))) (.fork (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 26941055115281))))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 31339772813363) (leaf 64325524299827)) (.fork (leaf 64324987412501) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 65425170161715) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 31339772715033) (leaf 31339638497305)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638576050203) (leaf 32439015923739)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610801321311109234718) (leaf 4211007))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412128261)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (leaf 4243781))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 52232641437767) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4391245) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209390692394298373619726)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 53331750412365)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (leaf 62127843418129))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4391251)) (.fork (leaf 64327135158341) (.fork (leaf 64327403610181) (leaf 118203876057175))))) (.fork (.fork (.fork (leaf 65426915254343) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4211031)) (.fork (leaf 48934106603545) (.fork (leaf 53332287332377) (leaf 851768033450251791294591041608)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (.fork (leaf 67626072629275) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725718556749) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 4366867) (leaf 124801751228515))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4309347)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 55531981545509) (.fork (leaf 61029942616163) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 62129454243881) (leaf 62129454227497))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4358505)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 67627146567755) (leaf 58830516477995)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792233005)) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 69826438291535) (leaf 61029808201775)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926084202601) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 65428660183091) (leaf 67627683438675)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4325749)) (.fork (leaf 65428660084791) (leaf 65427854778423))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4301323) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70927023841403) (.fork (leaf 70926889607261) (leaf 70926889558109)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4235779))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 950815326183454877938036244544) (.fork (leaf 4292993) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4538757))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 128106594902153) (.fork (leaf 85221748859011) (leaf 95117487743109)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 79724190736401)) (.fork (leaf 79724190703633) (leaf 114908697059345))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 1000309959160538700495509815316))) (.fork (.fork (leaf 4522389) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 4555175)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 105015105872015) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 97318524526761)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 141303955857593)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (leaf 119311441666247))) (.fork (.fork (leaf 4407751) (leaf 4506055)) (.fork (leaf 4587975) (.fork (leaf 110514274869385) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 123709622460617)) (.fork (leaf 132506789224649) (.fork (leaf 4424137) (leaf 4456905)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (leaf 122609439662223))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 123709085573321))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132506252353737)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4522451) (leaf 134705007206597)) (.fork (leaf 134705007206485) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621)) (.fork (leaf 136905641107669) (leaf 4522453))) (.fork (.fork (leaf 135804653068499) (leaf 135804653068487)) (.fork (leaf 135804653068375) (.fork (leaf 136905775325399) (leaf 123709622509781)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 122610245066907) (leaf 123709890978005)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4522461)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699612367) (.fork (leaf 140202699514015) (leaf 141304358772959))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 127008828317795))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 135805726941411) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404873)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 132507057873069)) (.fork (leaf 132507057823917) (leaf 140203907735787))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995344083) (leaf 136905641320661)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 141304358969591) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (.fork (leaf 140204310388959) (leaf 140204310388927)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304358969585) (leaf 141304358969569))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904033)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 117107719839761) (leaf 137998441078801))) (.fork (.fork (leaf 138000454344751) (leaf 138000856997941)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11275427880) (leaf 11678081070))) (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201096216)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 11275624488)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 16107044899) (leaf 16107462768)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (leaf 13087604776))) (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 13087703092)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 131953475846196))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035))))) (.fork (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2482187) (leaf 2531339))) (.fork (.fork (leaf 2727947) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3285003) (leaf 3285131)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 18858770448))))) (.fork (.fork (.fork (leaf 19127205904) (leaf 19932512272)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 20872036368) (leaf 22348431376)) (.fork (leaf 23019520016) (.fork (leaf 24764350480) (leaf 28522446864)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 13 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩,⟨(endpointC h 7 0 42 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 30133059600)) (.fork (leaf 30669930512) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171))))) (.fork (.fork (.fork (leaf 2465939) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2728083))) (.fork (.fork (leaf 2744467) (leaf 3022995)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3481747)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 38 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3743891))) (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 18321965080))))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20335231000) (leaf 20737884184))) (.fork (.fork (leaf 20872101912) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 24764416024) (leaf 25569722392)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 26 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 38 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (leaf 30133125144))) (.fork (.fork (leaf 30669996056) (leaf 31072649240)) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528))))) (.fork (.fork (.fork (leaf 34293874712) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 3022883)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3023011) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3481763))) (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3940515) (leaf 4071587))))) (.fork (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 18858967080) (leaf 19932708904))) (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 23019716648) (.fork (leaf 24764547112) (leaf 25569853480)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩,⟨(endpointC h 19 0 42 0 (by decide)),⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912030760) (leaf 28925296680)) (.fork (leaf 30133256232) (leaf 30670127144))) (.fork (.fork (leaf 31072780328) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 18322145326))))) (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 22348677166) (leaf 24764596270))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 32280789038)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 38 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 22348726324) (.fork (leaf 24764645428) (leaf 25569951796))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 18322210870)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 37 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932823606) (leaf 20201259062)) (.fork (leaf 20738129974) (leaf 22348742710))) (.fork (.fork (leaf 22482960438) (leaf 24764661814)) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 28522758198))))) (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (leaf 31072895030))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 2236483) (leaf 2236611)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 21 0 (by decide))⟩,⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 17517051976)) (.fork (leaf 18322358344) (leaf 18859229256))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 22348890184) (leaf 24764809288))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (leaf 30133518408))) (.fork (.fork (leaf 32281002056) (leaf 32549437512)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 18322407502)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 1 0 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 49 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20201455694) (leaf 20335673422))) (.fork (.fork (leaf 20738326606) (leaf 20872544334)) (.fork (leaf 22348939342) (.fork (leaf 24764858446) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 30670438478) (leaf 32281051214))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 24764907604)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 21 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 26 0 (by decide))⟩,⟨(endpointC h 38 0 37 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 28925657172)) (.fork (leaf 30133616724) (leaf 32281100372))) (.fork (.fork (leaf 19933085782) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 18322686064))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20201734256)) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 22349217904)))) (.fork (.fork (leaf 26912620656) (leaf 30133846128)) (.fork (leaf 30670717040) (.fork (leaf 32281329776) (leaf 33891942512)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441483431939) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 4210951) (leaf 4342023)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 18143619719177) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 79715733987337)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 31339638366229)) (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 65426780774423) (.fork (leaf 4325655) (leaf 18143619768341)))))) (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 18143619751945) (leaf 48930482233353))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 85214231765019) (leaf 85216110813211)) (.fork (leaf 85218258296859) (.fork (leaf 85216110829595) (leaf 85218258542619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4325661)) (.fork (leaf 18144022454295) (leaf 18144022454287))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4260127) (leaf 18144022437905)))))) (.fork (.fork (.fork (.fork (leaf 18143888220177) (leaf 713101823203226734181224775696)) (.fork (leaf 713101823203226734181224775704) (leaf 4227361))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4260135))) (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 58827831877675))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443))))) (.fork (.fork (.fork (leaf 4374827) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770743823)) (.fork (leaf 61026049810447) (leaf 61026049777679))) (.fork (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 26941055115281))))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 31339772813363) (leaf 64325524299827)) (.fork (leaf 64324987412501) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 65425170161715) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 31339772715033) (leaf 31339638497305)))))) (.fork (.fork (.fork (.fork (leaf 34638576050203) (leaf 32439015923739)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610801321311109234718) (leaf 4211007))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412128261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (leaf 4243781))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 52232641437767) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4391245) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209390692394298373619726)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 53331750412365)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (leaf 62127843418129))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4391251)) (.fork (leaf 64327135158341) (.fork (leaf 64327403610181) (leaf 118203876057175))))) (.fork (.fork (.fork (leaf 65426915254343) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4211031)) (.fork (leaf 48934106603545) (.fork (leaf 53332287332377) (leaf 851768033450251791294591041608)))))) (.fork (.fork (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (.fork (leaf 67626072629275) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725718556749) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 4366867) (leaf 124801751228515))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4309347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 55531981545509) (.fork (leaf 61029942616163) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 62129454243881) (leaf 62129454227497))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4358505)))))) (.fork (.fork (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 67627146567755) (leaf 58830516477995)) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792233005)) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 69826438291535) (leaf 61029808201775)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084202601) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 65428660183091) (leaf 67627683438675)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4325749)) (.fork (leaf 65428660084791) (leaf 65427854778423))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4301323) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70927023841403) (.fork (leaf 70926889607261) (leaf 70926889558109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4235779))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 950815326183454877938036244544) (.fork (leaf 4292993) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))))) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4538757))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 128106594902153) (.fork (leaf 85221748859011) (leaf 95117487743109))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 79724190736401)) (.fork (leaf 79724190703633) (leaf 114908697059345))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 1000309959160538700495509815316))) (.fork (.fork (leaf 4522389) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 4555175)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 105015105872015) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 141303955857593)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (leaf 119311441666247))) (.fork (.fork (leaf 4407751) (leaf 4506055)) (.fork (leaf 4587975) (.fork (leaf 110514274869385) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 123709622460617)) (.fork (leaf 132506789224649) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (leaf 122609439662223))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 123709085573321))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132506252353737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4522451) (leaf 134705007206597)) (.fork (leaf 134705007206485) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621)) (.fork (leaf 136905641107669) (leaf 4522453))) (.fork (.fork (leaf 135804653068499) (leaf 135804653068487)) (.fork (leaf 135804653068375) (.fork (leaf 136905775325399) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 122610245066907) (leaf 123709890978005)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4522461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699612367) (.fork (leaf 140202699514015) (leaf 141304358772959))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 127008828317795))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 135805726941411) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 132507057873069)) (.fork (leaf 132507057823917) (leaf 140203907735787))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805995344083) (leaf 136905641320661)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 141304358969591) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (.fork (leaf 140204310388959) (leaf 140204310388927)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304358969585) (leaf 141304358969569))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904033)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 117107719839761) (leaf 137998441078801))) (.fork (.fork (leaf 138000454344751) (leaf 138000856997941)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11275427880) (leaf 11678081070))) (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201096216)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 11275624488)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (leaf 13087604776))) (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 13087703092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 131953475846196))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))))) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035))))) (.fork (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2482187) (leaf 2531339))) (.fork (.fork (leaf 2727947) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3285003) (leaf 3285131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 18858770448))))) (.fork (.fork (.fork (leaf 19127205904) (leaf 19932512272)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 20872036368) (leaf 22348431376)) (.fork (leaf 23019520016) (.fork (leaf 24764350480) (leaf 28522446864)))))) (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 30133059600)) (.fork (leaf 30669930512) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171))))) (.fork (.fork (.fork (leaf 2465939) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2728083))) (.fork (.fork (leaf 2744467) (leaf 3022995)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3481747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3743891))) (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 18321965080))))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20335231000) (leaf 20737884184))) (.fork (.fork (leaf 20872101912) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 24764416024) (leaf 25569722392)))))) (.fork (.fork (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (leaf 30133125144))) (.fork (.fork (leaf 30669996056) (leaf 31072649240)) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528))))) (.fork (.fork (.fork (leaf 34293874712) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 3022883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3023011) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3481763))) (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3940515) (leaf 4071587))))) (.fork (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 18858967080) (leaf 19932708904))) (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 23019716648) (.fork (leaf 24764547112) (leaf 25569853480)))))) (.fork (.fork (.fork (.fork (leaf 26912030760) (leaf 28925296680)) (.fork (leaf 30133256232) (leaf 30670127144))) (.fork (.fork (leaf 31072780328) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 18322145326))))) (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 22348677166) (leaf 24764596270))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 32280789038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 22348726324) (.fork (leaf 24764645428) (leaf 25569951796))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 18322210870)))))) (.fork (.fork (.fork (.fork (leaf 19932823606) (leaf 20201259062)) (.fork (leaf 20738129974) (leaf 22348742710))) (.fork (.fork (leaf 22482960438) (leaf 24764661814)) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 28522758198))))) (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (leaf 31072895030))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 2236483) (leaf 2236611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))))) (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 17517051976)) (.fork (leaf 18322358344) (leaf 18859229256))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 22348890184) (leaf 24764809288))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (leaf 30133518408))) (.fork (.fork (leaf 32281002056) (leaf 32549437512)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 18322407502))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20201455694) (leaf 20335673422))) (.fork (.fork (leaf 20738326606) (leaf 20872544334)) (.fork (leaf 22348939342) (.fork (leaf 24764858446) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 30670438478) (leaf 32281051214))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 24764907604)))))) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 28925657172)) (.fork (leaf 30133616724) (leaf 32281100372))) (.fork (.fork (leaf 19933085782) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 18322686064))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20201734256)) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 22349217904)))) (.fork (.fork (leaf 26912620656) (leaf 30133846128)) (.fork (leaf 30670717040) (.fork (leaf 32281329776) (leaf 33891942512))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,29856974738307892275596510602104837,285804709508823820836869160395959898123,297767842154853557047076814216054706198,43974660955555465882030788471492639,204715715923834479875035254791665913894,180786690887054981592196098807461843014,22717804197570936019325552790081636,2795589178279578608743152335584827031729545696354209435757,42512821916204311943080085215842414,38944762048520955777485351886524529,180786690887057399296261342489443831923,32886730854116157514563312765433374896712696565881,29856974738307891843248747082846337,25151990491887668129870123727786115,329669314529127012267222960764056244356,2177945403340812686520137377560824216293511,22717804196366732980586534314741899,22068687851214777970012097658523791,334986226591506927531424742891830644880,419653683581096794428262713848004000833929784370751729737429061838,204715716399240931661029344854877540560,43567269502090665129625028923592914,1481004571746774251303190768474697601945812,230707052368223092078908871938515679912314438027200030467262286966287883866330,20771653696034759424101890259423452,1355834503622278357958254397286919171379432,196739373710084838569004015051107209460,4753999269073820604872522731765,22717804196366732980586532435136759,285804709063144854807534779351545876728,139864740089,204715715240452891677689824394535899386,145237709051,110339657981,297766625527204496884829708158133866751,281815159004971260743622292214492958977,3644650234838908665822849798402,319035490701483669729178003869753413891,24989711405599679413259709092335877,147387617542,29856974738307892383682901658996999,2951377208353343733151826252040,149531234569,129667010826,139865002251,133428187405,3644632100508856551023087980814,285804709508823820836869160389517447439,2341300877964058310528334680027441021751568,159516447083345077272912675471578501393,101030090274871637800221066389944144146,3288099320137791868688260272403,3288099321908733349556975440148,3268289863133344097525284802837,2206991148294064896001969964121238533673771585601999573270,28162481978542857748122236931294909380025227967029529384586548472391176472,36749967911721569095962,200727545010068634460472869235045372187,1644360053834124851057981014944967000494364,196739374185455023761037313553412002078,24016036828635119678110564402598176,419653683581096794428441141587663728759123731772907792262642438450,2177964678688214697677821434983189379027256,265862476172014914599720371987679809849,26936109646286007343011323707789626,43162096766047774152942870219264315,24990355211791360284353322327609660,24990355211806855621439434022064445,34887626399937359663897861271523654,220668398865760987745790957904384790886,8511587902073522695223460884564749350792402787379260206808696148481474013014593559488446937010643,126832543344408399190634770438580586805713797994117091446885891387833645944071349935182318,43242750948432238402841872903016944,1897368297337736224029132358009596181264290183006105573556448774887558100933710335]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 112771971211397593393625607961300916547689392452233073279698622431879547508930267445201555605740298773210603288329997868768544210214977933376564229013093982025603569378448656464083102783881332870811987768796518542962411425692855106094680529536260366176702057747453370851105905677257087825789530834720864739997800268601930453335472644491395796270612359961024015339245262018637586912450304805273469517951060562899876132671021403766447682134770628175766838333394019931989689107235869816293731524065752657921132079403820526212754278436573920516195680703654026770931207291240161677868844954814932199495984913437231744604909197750957742102616278390952151591155902816511377334397165555785421949658901924236507282351507977312290707031182168698044934224708433399328410113182253361623036569387518805872079186533509368943661175847409114338916260404953582951065948259547351514105334138315523532729906525257315368243334869709511842971313597541928597886035416745336687108731599816912373254048380146444416432476025704058133753559313521896791125286989654707032400013774904050924738627211227501924946243113142789040436860381491531240325484850391406392597362220008923802248579771214825141480429593797252055840485074308839900378121417787389815153734207333154797149204916334455136055120591268048146673816072340081353565454596645656783626778331290334570642901841283052648536854257324363612913773758572237127042844000753642486476061306404251075829435951236935158774260142800676291652849008600725155009119744840177013512639738792564076081784264610562931419359754920489613240037026960412967823511954410785442426124618367680695496624412558782116447962522903630075428210068276413013497250945404953275623277504078799497905165229504221030699674411833437899698955355655373461121654398746105805161964604166873927154581902312104756047399470205190645599304897906867059036041956677225627715446972052354157117324525244951193676439034274347502963001526099293189852479109253491996443396565606420599734639240171772758131132305153771809370793189284147090465606285787320701158872212664576339202502060513083018128635421468454905325041243613524900175109201845912674456555170954319984698874473696892623126220025602748890324852724452211941313464946984927100694609222024185743795567554051142865003658183096092796172743618402250258124675361355158717467955933839850371188972896797851630797334341460809800150191289412143400464747501383281255932067956722419122594977713337420889877413717540904225386222346122814396843880539461520654115196977889132446140359136517247076479079462414465656324279391443288449347331523946815716438578584036352773305390691592314090887194145918030637230866870822665438464148000884358115341086423821499926445028879082645865915502229031814759877945236219397302502822057860180091140340167306538563240564746873755923977779651419279307837851707565670370773135472615344832816598411930558957141537370176930875390450094377596956097420550819929287503030237009108526666519873182992473312666039704642983240476513761541032659482585285899183055835003171728741295946079612652871197108895385781425759712714409329272347650047691246934238425866642875482134004723809589657818)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [33207904783999414309455,4199373111202938668743448072784,38944762048520955705410162441327194,2572472061417549908741420887873840524626849779493651472656013844593206847544953379201979503442158509474217674224812790366,4912455596463784758257670165088,38944752137747086612768778280243810,200727545039799748175273112655523943011,36348465030176330186136438178845285,314022468434721430308091621918567129507438347771464993721848334009346220031945620119786335315295534705543448409248362,180786691213871151963536491380830638700,40891863459700451058728490971697774,32453915510862602248077773164221044,42594189297145527381072347183256184,159519692466975041696094689461447201404,4912455596463820795857493037693,1644360048722908113336188652890461175059071,29856974723800339286011030179058306,1247607548387978116113625580038710486816634060365587255076394834721524488945242693806097596452164564259459,44542568424457712653901311507501702,113278777098418822272698911679437475072252835992205,41945152189828673927506035142103696,2733473160643470340087429075605,204715715923870748239973569215937516183,30830530399281991810323858977591962,4912454387537965143628763894429,1229689590450555682429166041794162932591660896387710058797194921913814153975801406243050576505991707333280,1393924860095964972515950485743240315933345,38944762048520955687408959950426787,24502874109260193320881697697501862,314022468434732630945646895122765571931922959069253711837035192748984203448583646648240607700994710068596856013820587,1644360053834124834132871930343378427253420,200734117808355358642840545602935657137,26936099741556029352577140663915189,265862475865002157194043504385235358391,180786690887057403723516010550748517052,4199373112531194322840518398655,42837340469862738669863241236419270,5268800961895575607762986799817,5189572799381311270169442849482,43486615319706200879726026239840974,1227449845708377878220065601186383281905148623540793448401265786437645439947616670850373898458533623599826,1236408824677089095062295370308657059017635205529732046540865742841500607432337314631897408431620052062931,45434994447018386152554990564086485,138791064278,138791326423,138792375000,138790015706,138791588571,138791981788,138792112861,138793423582,41944676733798531495709248820712159,5120248157181329974775091892961,139867362018,139865527012,139865789157,42269195287456958222492404841288422,42269433000960491897992718200410855,145238495976,145237447401,145240330986,145236660971,145238758124,1211771632513133248744706503549615378366687732409832862517995009106103819006360118680003556559818850407149,1211771632513133248746163505222404171958297105060150901656965862730898896849355544232707756005632373789422,146312958704,44218049870799285927118155486925553,140937827059,140938351348,140940448501,42593713841115384949275560861864694,142012093175,42918232394773811676058716882440952,5239090400952726481165407818489,42918707850803954107855503203832570,143085310715,143085048572,143085179647,143085572864,143086752513,143087014658,143087407875,43242988661935772078342186262139652,144158790405,144159576838,5318318563466990818758951768839,147384931080,147385389833,147384996618,147386045195,147385914124,148459721485,148458672910,148457952015,148461097744,148458738449,148459787026,148458935059,1238648569419266899271395810916436709704147478376648656936794878317669321460522050024574086479078135796500,149531693845,149534315286,150607008536,150605435673,150606222106,1256566527356689332955855349160984263929120642354525853215994791125379656429963337587621106425250992722715,1256566527356689332957312350833773057520730015004843892354965644750174734272958763140325305871064516104988,42269848960903835281478738002481949,42594367514562262008261894023058206,43243404621879115461828206064210719,132933509403897990269499990891456271136,41945350216704183943947613135672097,43243424431337890851080237217977122,41864438482336106327835994766054179,42837994143311386508185462827782948,103691467250351550634766848806026089253,42188976845453308407842385458303782,43162037289307330768059620097659687,42513000181990477314493308056507176,8762595218031459531729805416698665,8762595218031459531729811590746922,42269611266746657269405941041074987,120968510211652629891471774231115993900,136919246339342239578329906315002254125,44217594224227918884573400583508782,45191149885203199064922868645237551,162184964378319170115823908562999186224,34401264526974030852492955592594225,40242836246231619887554211526120242,26936753373896771997326899487871795,110464673197604256823520034324879929655597521200103882668329895650887964010484027079651631259336151860,8550734043953544736025779945006961201817093211506397478983658970180432730829934407078052976476326022162256693,2931508511770125558515583161142,32291636424574613711617968346075959,4437086614293784211702045217592,4437010451524426632295009489721,4437086614293820249297304687418,3763492480381300689683561190203,3644650234838872628229737812796,4753961791930654664802058638142,4753999269073784576075503768383,4912455596463784758257938600768,3941850147122770305940413682497,3307908780684068547398021354306,3307889435804919377075756274499,3704068939906147500674024936260,2931567749578026538715247285061,2931509719957967308410813944646,3149471794041146863020470637383,3347527697054273456135469601608,3684254645279851767947855532873,5051104882929962842485103203146,3565412399737351657696087249739,4575694797429831507103957062476,4575714142308998702820923478861,215350837716757361801984392577199215438,3565412400770423373424914338639,3288099321908733349558586053456,3288099321908679299764377228113,4753999269073820613670764811090,4753999269073820613670763238227,4575714142308998702820921643860,4575714142308998702819847902037,4753999269073820613668615754582,4199315081582879438439014732631,4199373110022220940639400629080,4199373111202938668743985861465,4912455596463820795851050586970,280485769175771770241790212776003834715,4714380351523042100809141457756,3406956073380423191238185063261,4437086614293820240499064181598,4437086614293820249297305211743,4437086614293820249295157203808,3803107770711898492090389107553,3644650234838908665829292249954,3307908780684086572791647114083,2674006099871630507778622296932,2931567749577900431328611144549,2931567749578026538715785073510,2931567749578026538715784156007,2931567748397308810611199841128,4496476307207549781085215986537,4476666848432160529054062220138,24014927634359034497631122274653036,26936159182022499016046890506031981,34401432955729768767786889899152238,4753998063689829875798022034287,36348603640773775629365205426770800,4437085405367964597072870511473,40242836246231324739633639013782386,24015403004544226530929624579445619,24015492193046716318264766279848820,38944613459447729001544553591247733,26936278003712760627722096963097462,38944762048520955777487549300511607,244597423605431251003163463579737822072,314022468434721427027215534742059464335822804094143685187922818650264679783629953665123379984076975874815307819357049,4549711394572603867728902718383357571207631739,354244615838900883189965544579389297533,36997412994932236559161740448928638,265862394982955378107340423002442961791,285803330275256584802972368094839116672,3288206918668078472369946366850,9926833213547587573720117000523246341798200834560028497797044273814628435735667191429683526847214475263710084,44708187054823611381212000756976022288994544239444935883926680148611234649152640831622028224343722153400089841065066525463432,1227449845708377878220065601190906410417962626052657016541130256410047198039110826002509767798868081218442,18290428008263973567166146778835930590596885036399894095255932483405973123849603865837640511230860,2814898823222011153470953464510555282019213,372203474579307724337596985681841820559,3479275619725248328983523385117586881175982993,40242836263157024156074383848739730,38944762012251852933385782236812179,1341079759840499971006083916684386130050996685400183700,2874788520043643710325391624171279861748629,329669314667782341296265610299314705302,10073617124970952150463209537822579906009086630761449937976156622714993814239532923571976267035039370599043991,38944762048520955687397962955101087,34887626399937359663845067264856992,314022468434732631493494199118585737782912391698317083845501024645569636500097647059297095450321253923375393460556707,10293792992105999015577848343771580252325556869721604925854965151296138410344027465146698048133611436508287909,3451292825472219281187134125832503270811553474445175419532530640753601,101033011130056508903720690379796517827,3288214172222996160144994603972,1269244030291975655258404663307678342243289005149393862,4679299420635955191189028291334129978922241629579253826784131545017750337784479468535485077443808142779585497,319035409512424130431884028385908495322,1414231471828726096796751049440211890598264124814275848556538007557039300064867683885955477219727831181790911645060847071192030483455]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 363556901662576954170397885863605324774706295259562864147846401271269570287203958428796658031224434509877549426696815246730514717457704188096016211472304157861090659002977373201898129228336295428398814511173949792932679175403460939048530747044207036572745991224244277764036938958370649348100668392501968771501685658211985465655978818304005647627739733003705260786343194691271458295324442280664873981366725434755488162942457259086555906477032579532940137665436659465585033563272765341066969219380457280017960155533377060669464596480506997346823431732273798322935075747821230982528917921075195266932791249961754071216168939857023952280071961107952408818735636577888019909996285836076737484163383409231167986870644419639105477572327485318656296080398060437019101819322359857839357297935152027960581572670541882058913593592283681129822399579346887439837781775161613925396198171096829988309361097664901455081345745693734376065424903049529755616548436328952794743853122913500983997756149954190486109741261542763197762973338132382834220577231403138973052150330685805317178933226394669947169017560061363926575207406018047987095001206615063372456756032599549312035356591935040462922470571381685272115491349325370334008733823390404942288180689662262943266581403743456376673600992624072491625254639930112346334384661662872554556703411237955997433384201231099510216513319117512392294157439593489048095707562878680068959691706148964411921897530618858350006899746616089097988154716052169959713260327427874843712022355012750209716105853425881941794320403856464983274624911880303902966829637310585563038606958477260381725221952277194304159610864905365895655293996574063736671183769003980858212111213005046877588349828327397335774390860975597388870380388657666930519893701818129318129365800196237061200174076125893970504295691832811585938791497082759717384807479670689447049268086897609378742360729450301589262730557933216960117222974987944022388714115882992821865830321991226142242129635453512764805864950334687365922610338489198242108915939287732885606616739112489240056378439239974495159092348150956496093640119431291594926389265611441693512321973620685417482496616391083459056786483062209894891020878252288714669799930425161066010667748358012091000064118956848726608365384770165175672048377236325441081238094694979673397070508742616689407178926236139060659199233011663293003683323205347236722479524636358260022695042028800022238332371806568693744462208173601439039607460071781682885547450341299694721696622313183252950770112492404083503842784629862453516686204032177342614949235232203629100937030236431921028228903551707639360966300135768909605231445463343729745171085954632013554577508760647084510812022929918271951890316111806414646785583959723174656971392374713095477637663291700550242480687124580858480487135746263671966158609551545022314160952378012078275632863115788919551813248105278141161512342436471868513588910789855687228880574082901912617631570929614553337137931855565592075581019474451880163447854560187116507167078077974987822564750954590547906352582248588547343572352757896990648262061829756486143671673996207225361353080717125637801168418856319772865962634725399359232178671757728755588738395155810445482922103467181865465873719083072525318154425637799896361009941470155887539936245519916859087712547980724733828874644162039845157769710510060013140972548966428817878024040702667165548020920542951049621812211062172773797164788225218489803052233319592481775568086800047251935516212395695796184364236900655698944739463355673713803259137282290565897183375176214026838362508855870731595829202369352102613242848581772276818552822492408690445974933242921546966509728438708825213993976565409745811848745642455230100360983780326940340116940750065058669860677636682565604279516837710471441735272291102607847329633752866522102353764628566159139545399417317493717962689546106311586733961646725347860455949418858281693611348)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36348603708474949747403141386605636,175397146440018657051985400766827420561547909272651,301055737132834089115325516,3644650234838800511252675728464,26773880095735248403402004212552788,334986226591506927531586890074628559958,169496772654143899842582415267150435455,38332820853848377894480864230573512530442794050002449486712877263624467091933360781271749898490862307167806002322,38332820853849198113482287002290719229971064339508509745731835052366235772532183428740308557250330818915145454739,314022468434732630945646895122765571931924768872814720820626671364755487687559518774361303742029577272862927893927061,38944762048524497642419495325668503,334986226650931676194563843172215821466,36348613619248819020208302120735899,41378651200962698327502338215842973,10055269136043031578381264871070419602809356001114953594902027210646293344795805356852091951616241153672844446,334986226650931676194744017943636219040,8141604095638547892120304075643675190909192072249525736614,10293792992105999015574367020326783090880378861183611816062472039982390624735305444034466224280416840235193512,69726994941178294982390356145074070611980792097173030407830124511049462736878365934122031202038813894,36348613619248819020190709665764551,297767842768958861700448934284258972872,3288206923538307164594506208463,348927703855761219698350316338267919601,26286993318060046824709804441834738,204715715834672574343773432228915320051,571203542558132592495741797540446786453346648860041465102040595441843682342715286727298919528831582836033,2852979875018706573924323388516237779998018,265862475865002155865607695309296112963,2572472061417237957085800444544404990131066511547891816305473729117029804156732324096997134900854531626046452024737895748,24015403003335005581424214561461633,571203542558132592495741797540446786453346648860041465100944379994517198740507573730409218223439616251268,96427611856398621942648690879728451308285640972216541248886179,5796875657426907450951078237463331395958005075094115221797456727774630,204715715923870747649659740058528388519,300348321700630409448370100944702040409920155342954501324799445804510898918829,1644360048722650621809050329489009789146563,126832543344393923081120020737831234973857301769675111047017973611005743537448153870603735,1039012195077275020594412301383911003382489777361150080977768576597639572969252768450961577463,6470808500510084141848590713818761332943441232125554634740283413894655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 168229784292918566132810329538092003632503228750758592720188531670646034210517669836376227951192097287228451662436580832254645572210253461259810344671921120355798849842752348505797529827387825048328017089884432341570956088446438373431093933310954673676920764826341425959532290268893550867038198135648189241612543514561093673421431236499636797092547717632649290547286945102047993592735160199460159638976586027082329738353737439963951020297977399731977145507903413678536183049512815377369001514644440436225493161059189929046227146319655340048843757195100673970749274921084246731058682158644510945675356303162775966061244460282004171935444894807384016713501859207841821425286480065497383059752898030700091043071515857051826477134301235458717952857256484944781592628731887590783770461421365952355615856908250150967116976121862970129518837513958330599567050372286815231685592552230144811961014668850164134188678492830305389681377498999613667774520751164067200544401536305848063554345248415339853583481963138934504043155533594149391429098672068441417248507255714645023012701508832726913082928426245954768992069220489029964799997570379204678180172784242480771947534493367152365219200731968573194245115558880444055499013438009426523239469910725208556448604286127511114695825373599683934182597258411247180531596944588526242219693146820417284742659965891827213518006792176803123550650595357396962263930987867331985804549473936986617336479830673915885061842019807454087720045115941290658317620707886716991666029738277302799354431422870200985871993112742493654963731903955302501753625615676500419749982036735410322005915610767493359534703167102841424390160802343073955778524827847561291459391861743630792321569724703421417010157670708772826506486044756740718129704482723135932210426568196826246890131343769119435265810410497942963773375379288087578361888216783938864744001114221455582998339873917797640961740780004403872738378020584853988411427160988865489709057855299326508225434384162460464207122995735804144800132968530437323608465557540150338649632094645559410318330742820297272261422921556675614593457907024913058478596120290204494030962880075204430458490176609127732766269297808529430931290257616734677909122020746639929997755222417964301109092590085967893450105729396673667215507016103717197396189467567946434972937540797967423075732977655439927104913084752983954766828449397148134015352113858404560580000267280936340933463221081268817710922059313289963333842883827129889458029092234730112923304728239025600133327104465703229681783022437604547470158628891514893365971509426706847657291323797739356268030974823694349675086166651470769342970409676301612936872048138454948643468815259101888867036277182280219812274467002531227171627624872261518808807373688170327344988457734529055516074323033650573593630629964760819380238128203357902351074376748424597229340333769925718295229643674856334773140519472822020827746711070826432599880523644913803623570937455116251958261)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36997412994932088985341109347817024,3288099320875715681430851163751,43486476661956663344217073532376680,34238985495089327422093531833013885,314022468434732630946314444042881950364561105153286971742622613659263063559340569016697627166827161413207000126428799,751327671079381300143742187551609514912241527158019717,29856974723799896564089489206974087,34401264547527393225536329593558664,4753999269073712500858944394892,36348613619248819020208301852235407,36348613619248819020188510105638544,269408099156990343750078204944663368059641247310124689,2931567749430452586125570872979,334986226650931676047007904981048891029,36348603708474949747400941826479771,334986226591506925169971285479365809820,29856826164950110498593756398720669,29856826164950110480508988338771615,3044700035301484327603480759734819511588972599195136855373198498698167203026433113160960275781517876003569256906193470711384542123682,82523071487762040016619056965558588423061659027458710429833307640147406873195329287826566625385182719795496326819,45191318289781158529746954191279781,2901980534962489597410538748409165874566822,297767842154857183824535649307485181607,29856974723799896564157659196331689,329669314608361220295993045049566205611,2931567749430542671314674816686,36348613611995263976402144514283200,22068687851214777970012093631698625,1039013191181001509110079273640859486566016505814469457472854768968903960569180177052379223813,3049094187148236516265884678856758157973255,30830520495764334128664042811561736,200732819238771281090624943554426345228,862311080207371770828475226045567417779263266879826537581291837199,2572472061417237957087440882587992249074345888218230005367895831708826628765619200647358812006826167692861581393913812753,446096283949101959950210836,353583896776798888393265819896591226646,1030085803425866628615685379865,11683460271360928952060639893886748,1211811549972367888538928154133517292141583256673195348517582692048040424431629796384853965225652943689501,21073691127130013344431198754872540569980381349054419896890072818160773337660327595837735790544405936381886048120658022471454,2814898825899734948486219871193763530479391,34888101785837554388561591849424672,289791500574969112473386972039515608865,180786690877151461277913056608269047589,269408099157023010857464874322448136472502234062624552,362234832558000212017263669949102102314,303083537579696609788990885333387450155,36347989618887069809970807240136493,121319087369427989526499044688662689905019254314799,4437085413632196007489959270192,45369243023613859980163917706481459715154066280877059397536564858148289638743878011630119792363404164589535439860086587103028,36348583901434321181318742463747894,45369243023613859980163916065242420989424781720602255919506962091706174035055488458199255171293440083993047284630083963295544,200727545634048443732645679314963470138,993845963730354090201080174089524756296421469681981244,334986226591506925170187458264700819261,206045106109543777319787973784808134465,42090562382727727232096686680918748184218456243759888733905870088633901162050192289512839013456165236003836106564,24015403000916416018380011912566597,22068687852419423748623281525495623,34401432955731096933360196986869576,24014917728420868575359661779752777,2955855452973851307519195099769119932299610209189973642188875300977706953605121492315036009430556077365473532935179779397166206916430,36348613544293647100473243922863952,281815159054502161532197105640876185425,24016086405474498940258565040117587,30830530399283615249872344632399700,329669314529122173022133540928552867669,24014927634359181999515119844038487,265862475865004573717246933364547753816,34401432907372293315395946845312859,24014917718748576448615305640974175,3644650234838872628229469378401,29856974723800044570455812294874978,196739779833647096794409754901029820260,40242766921589124199874298682840934,24014927625896258540359344638302056,200728924847881181770702995869718222699,2700778631159290431109806842722149849274225,40242836263157024156133766066607986,24989711416483701102559725712349044,34401264547527393225527532158752629,2824649826625990995847872981320387666944963326352433221698821224579803415683155596275183123232433882073171684389879388028,42090562382727727232096686680918748184218456243759888733905870088633945763540589350759116039525742696635008391039,24014927634358739277657348667316098,24014927634359919941346655232825219,180789044280397931634582743388680099717,24014897915335315691232747059419017,24014917721167018437698118224189322,163707095806951563424863613256766459896982276577165,348267877318712142683245419468543039375,29856826167367962137818616701556624,29856826167367962137818615895332753,30830520495764333570149508827223954,281815159004973679185611375051235825555,38332820853849198213741139600593662183011428024109745539549805642840911432609253519130001859843920614221334812564,34401432944848993723449451261204373,206045106079863439670147300489048037270,346274602856122751956330644648507905943,16855311718504612105564229790409293214722453655846869354091676906292722723483265787057347483506587,359053624936848659371366302,2703702151933648721566110947232,24015403004542750683273349849847713,1756051844265266091648894985625575943662855951564681030769206843065044937145409091134434678694,334986226650931677965757552016664303527,116206206350159663125005273315878398694406354337233093810576668081875362647524948820843913657882613673,24014917728420573355390289171453868,196739779833645886687998519554443843503,42090562382727727232096686680918748184218456243759888733905870088633901205609659623555699853398871305939731978160,2931567749135250637747737106353,206045106109574001498440136028421134258,1341079759840592533127041922650639879567124523192424372,34887626399937359663776897543935925,281815159004974888111431000675795244982,204715715834672573900997489475398571959,40242836255903469238423998906767290,40891804028902583452531050313160637,22068687851210498055109441380161470,334986226591490000208712833665045632959,303082807254490927555939795688977864640,181246185890695916327689641719604732159370871609285,38944762012252443247195133672200134,329669314608361220295884897078341965767,285803330275256584802972368088396666824,4912455596463820795849171539915,2700778631646068291820592621434194481289164,2700778631646068291820592459300206359779279,269412849394183482057630422354510742272736904391792593,36348613544294975410161736666748883,17841908445161171953006299367780495452797409236,107672401642208914668847549764440535324932992090149148984907738,38332820853847830447658146330817805705056494640398399070791359698518637668900140828262131345712521469093665150939,2901971892952276043554826052449351789287388,2901971893439053865579837921443282954590173,329669314529129429971270148265547831264,334986226591490001536878406972133349345,40891873363221060489669272447752163,24014927624687332720740317417150437,281815158925738261787795402014312208358,38332820853847830447678517188572238693863945558172169092951495924211530076512695148161597845644300107192664692712,38944692687610242995666169492969450,334985658654310538347041256861419182059,303082807343626238195071916825347626989,4912455596463658604682418624494,40242836246231324739686415571916784,2896650335486922270927977336381814061733873,329669314529129429085700331937922979829,6794604315927633450776279633827627868682058909323276680563008071145463,3050580465614582504431130122233,329669233478722800228498581110063011835,40242826342710420034693485685020669,4753998062509238274873430644734,265862394982954168886372903193915430911]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8710082175320520242961261817516362145775156724299500391730598282035961515642218027585729301032602772458356365660076481443200913512054201406444106556459323924260690548827777587702293917149359796770720811754844425360610390697124653791873306884938301499542895386500885251229964137656158713612015039324882665313102200474601405811397228230120092463658600752658666418338154098785230271308082145159551436981677092676500615139768884309935570585227923546183558817255386467261052904417888157537549142278047403279432672871962540715343589756908209156362235196104006833412559243024252192552112292669873649873698594262393649520949782236547727495996463526550084171651522623933331990615086792149944162380467363752164253498463891616459353409918998630201687317447750641267851328936824294876609252499660938676811722580536753264693942693801836507967603287054192383745041621868806313558095201011174630347491996227351833462942844349139911993996055857626498192251276634354450375693525577444407117755896327898699817397114086225649557485461594509044105502180235334656773226063121744181641295001402294073676822979985792322407668301762119386214944711585507928391190688609156750211563366143034905396737770793563908873447654097079033454672364638693474300628588929255541240849993333253982507805647053962233824874103735693983679862147801136309269598481224670380035556601302775690582503387752850814692327669338681813213957443955828424757045302901562888702728982570236398413920032750803529257482395599198121691850812651142709518207592723323885531461826391703498946599845677483494253370039453575053984593609361773693376546792361440991191831900347228677958882393823458498377251487632543989344090056665356909041480094488555499343582362740302698765813579848429176529402259557193731170558905181846259676978722903958486964178412463873273467737711808347215333435408522333973641666377715027955414188111652060849647312820398630430138533316147032413110128175118343138064846906931316109876446334875049728311421658564874352962401690532252289113614836344115693452457193923507995174201515761941017885817523345052651017877928491488025856825985638940873935595704493732079915254220069350746873906853683529330769620226766353790463674343305962072499390384684165691885823600550998585087431977261549896885809779649249808818738113919737149482935888850308564117372643364628194081009039620302742228100075347230321718659975269248449073188152250518764574176404748407237061143903820973439711646053631619739832962169740419297734248475063544193552466981631072790520418994972841705029627463569599099209864107743835269681776302156233530668098301127910916758678795818075440898492589263404921117154208763572064976402510070871684038113257624864957767530585617216299283339915935025440739401575600481623826728379189958409550240437085282435114821531081975988114731286711586524705377758707366053696161577924486487156571529635425711782078402604765508504869364466894583374092670870525327881147694860554520546529123533509150823037784162640908261555350493146039730493321274008088970308383936881842287198112412935266131177622896939880288631841497398488905493714840894977714492466561552840329244621776578698424179238568277562110065770354034426336522033812619298854363160674062731669203845370807296550699458936728744602357767704262069487693306287379127434652092734375212099116039328208922730287905845475146561223935513343896627338524256860728605672241256588692213943539834140508666047029460730703492220767323667185258682615925880863963309939383373971890056961441451848027500689014654700)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [265862475835275876673440246468148992001,354244615838900884223001227105633671170,38944752128075679929761952311547907,4753998060147964961446329063429,38944752108732128964152934479206406,38944752137747086234360845190076424,34401264547527393171484336630306830,829430722490882611887124342746459633731324248616651903312349501455,4753999269073820598275452966929,334986226591506929155026502343768938514,204715716399240931513455381269547980822,42269383506330724808859309045880855,42269383506330724898931301593290776,2814891514334511264904423498508034680887322,200727545010051708318298544116743772206,151203619704477460926586996858750935128878292646543080758764437187137675302258318612589645218365675571,3049095516132774056459739129932759820212277,359057019408000589192337464,44645776712785657784040441570225546870003198856972140753235402665660989182865283256197232059816572377347351746629,26936109651121710621469832621758536,135574624331,22068687892318255800852101250422862,359054658098656165780101202,133427140720,359086538053597608091555956,69726994941171829658663071003983224127068628710458440053699594382485596198148398715097372681757104245,10147009080682634438831274483027449525896376142861505969286678500016968177757088747567399382408423862572259446,54455112777958980425847,1043790776849797941409396965943232568581188136170214536008747432883353604837638477425782178835698460760185,1426203646406363384273394833530,21905457970150020451226353882208380,36835133924361464179372770690439293,3288105366537777359709937375359,3644650234838854561045811730567,4437086614293658086721343985801,24016086405474351366305971874011274,2931508511770089520916028692619,3644632100508784434046025898124,108525105623260828820473394025433130790347591489678,42090562382727727232096686680918748184218456243759888733905870088633945763540589350759116039525742696632592472207,42090562382727727232096686680918748184218456243759888733905870088633455119912997606853877524911367179387195725968,42090562382727727232096686680918748184218456243759888733905870088633901205609659623555699853398781214153290913937,29856974723800044120025480812861586,32453915507237153225034192329906323,5199430377267353556949168986260,5229169955971864506967905409173,5110327712200468000577589483670,5397655544949697129464526444695,5149944211604387308210647144600,5278660957928441062175480715417,5120204632899912386988392814746,5159816296010221388152397011099,4753998063689829893392087128221,40891863459698680045194426265114782,5051103673118555368540612794529,2931508511032147689380639905954,4912447133983047440458673821859,36348603679460730148709631205021860,11683579128112548269898104159213733,16226640818596233474598515771611302,19797969284462789320779285712345255,314022468434732631493494280606491025426758603348826226303613575101372876947247914492660954086081624209890086867802281,265862475855098635551324661907005348011,22124778550444591377269651226605995131755993260,1238660052619079359910600678266887660616232285924861911344072244245856504485521843564086232609140263458989,314022468434721430308525498362792022592083238307889404952135721644143875314126234190938803399929525305010855493081262,19983776343622017019636671540078572498660530351,163706025371154781616953599482190788302644208736432,5457542365090772873683105561154299595824529325199271542912351229981025897837563907188796048673668678613091274118154786993,993848156205877428237179536917616913653569662451259570,32886730854124797821054468377034102546341315057844,32887310717063413337113088666322112093838343510198,6794604315927633450776279633827625209982678424247710827861520495024315,5796875657426907450951078237463331395957985266844560836098429167081660,1731607412549252258613673637364663405730238326821337285649604826381243714395744262991359613117,43829788191502278695102,27422946905149825990960749471701184,26773830569670458164952863059581121,8762595218031459423623622881810626,8762981469831269181649889574099139,42512980422099431470921939364714692,43162017529416284924488251405867205,41945072953197184699051416328706246,42918628614172464879400884390435015,43567665721489318332967196431587528,571203542558079628564132209607696896828689868173188288449100485421084986649381903186689141010989400037578,36348603713315375554471914755856587,5578428951414004773233306294096238682546530461563940459512864994461180023227349023547163280452645361854730863132293568717,10147009080682634438833761159999427114830265945918541292249572242344265820501214984986267463765544011061893328,344805887039305541485336057290086385125117593548881008508156887766088918676354331636249343587533210352970502770890963,344805887039305541485336057290086385125117593548881008508156887766088918676354331636249422837457422388039549194442965,42269383506331905562609613042522326,5538029581334500407840307158079515448383182538308501951674943086287297628707624412507635436142069747075690042186323302627,43242770778445114142980012639426788,36348465030176330114072247071152357,303084186547469613035870263197219166439,180786690887057399443330880924664699112,81344895209,1269252068551100783196499670836183197638786271361997034,303081509150559687244013751998179711211,4714380351523042100796253968620,36673023200336669751432079271696621,40242766921589124758391021220960494,2177945402042579981707936028535229224818929,2482843722555667435134981601133584575633650,303082807343622610384487175481714809076,34401264526974473574346326309705974,1481004571746467187767210688394810408147191,36997413005813602061590875504646392,36997254528934768401858196700043513,3288119873500074831258585700603,103855923787076273897337322015237026522040111770410638260639996,36997412991305459100454209546623230,24015403004543193477223899436587264,36348603698803543262541502466758913,329669233399483760924227053562556225795,1287202231928277182200142455520274339261030427176409354,4437085405367838472092169279758,38944752108731538506212998047078671,329669233399483758415451884721966323984,1595404420867097256681728889255074673556724579534215444,9171381261204932511828412091348095080017296630266249025814,334986226650931677965757549813882951959,334986226591489999765774803113902610712,40242836263157024138059985339193625,38332820853850018399379972232814625257538452283286370157964971658048274937030760274328543217641785995331916372251,265863855375867962913309200400767260956,38944762012251852897356972601284896,196739779833645886687998519554444138789,135891462873206770444535650009447341762810632712625283462080814214525248827234092768555918749711046951,16227710442316818661999646230485290,40288013329350044784939,140321106430764054521464563864473331331981589223725,13069553010992042246355860416995210182237063697913593567538,2941563158437869562961677031733,8825953877872353276677362822093706682009392899997451493393625024676553637988961511016929563638663611332794687,18824324472458768444223765541558596,5659072544369824263661649601605471248742792485589324055841236000542076541815061219185725654273808395206028534907423267144,44715231907040337172809,17201286002218911280770969779345738,20690524044321821152675001957357899,42090562382727727232096686680918748184218456243769762966502379363576724706477927645560437323690907853589053544786,163707095725272496357966734084392388259893162187092,829419474954409802416448413734490844494884033455875334750361885020,8238818232178894969704992672896372425165472262770371525716802281793501381710309400151004814042471435574810974,42090562382727727232096686680918748184218456243759888733905870088633901205609659623555699853398781214155706833248,17201266187924727652883608269265251,2783106833409340887774589131109,2297891166231496493352251136358,45600675622578395650410,281815159173344405156019659441247263083,42269215117471162128203851665414508,666203901988619735556786000460812498785329893507983863602981473475927545557944285601460254422944766097912003280607598,36348603679460730148707435671460207,36348544258338844324355649970379120,289791500822561956476607513468725762417,350923493178663382704348382329758357875,20690524044321821152705788283394423,2941594590952405942802891413882,191421813670335937805569976023244347772,12163321420428735275814719365679841826739547524187421055358,285800165773683075890510620397005117828,904041075565377921905630841241999991822377204750489990,42593733671128260689424696788294024,298441542800985743238490800279943420298,36348613544294532688310568200706443,1644360053834154582172728832856516018510222,329669314667782341296679943664056048017,290166991149275260942195091,36750111991715876575636,19473212983437327904354151263148441,270789598507612956143865488358823108634986974503562354445681491718682671472593544283321530664864994070951052964669928141647616416,165508358816966951891057419958355499427,1829385139413307590754559030408313557460708809717302225680139567950254016784384424888162687399,36348613619248819002176310619412905,38944752108731390950274806880147882,180786690877116401986188172019386980780,287035709996602106764258538849329599926239714154230336977813591065153402143650045042067701112578523336006200705297619673726163374,366252112576990185429284517867574926862636922457712824429017761811061365997547788000377025519912180016745855955007804711970642352,25111423198109535113332885581654124277511383157483258131880375,2902094853357657266989951594485163613297080,3268295909090913988742438033849,446118420186129790085994940,1486468365370321746775119793369729260951997,36997581370494353021875997641021886,13247584645229734153762334567582472138498611648,36348613544294975482219330707954113,16714508171728172569941815892154818,40891804018024022179603245971544515,4753999269073694484289868011972,38332820853848377894509385220858377384583762999148263436346045361744004691439768127243724584746941050107235244485,676029001627746633730788828445751180983720986585533492601589458608796856436985839444947038754396461878904132737276358,38944752108731095784355229017840071,1005715116232775261374211082270286994366264128976127245822724007630614534682815974096372884372879451462088,5538029581334500423521528390417830067133587526550454203677298843204233684533021788187461028338801934357470573721200728521,84326752191332343935642252135845468234069186245055394332289153109020018461530000425966156838371925819340124953034,12848960464113831284714535611809212740503681601742701697485,110356576607101797107680383093341082296983585298894,904041079178468957027499746278451503659484231619582415,1959755441898714700275739554466513759768002786911922145720852556708934419969237974083900119505,4415972265571236923769334239126186433024465363,4549891071638355204385111628441567045143861716,3000337320195551289850226261249094508150141965322874401751339202778118865516056630482133405598553014964696016421629031765483265825237,204715715834671364975213941032007899606,350926333013140101358080030046031256023,298432375498538237910987583213830314458,38944762048520955651366955906537948,44867215732343000891353458978232797,38332820853848377894533833133837046085219418080305264992372715962771373581908468267062958484571160726986891041248,170161873895381871609844383258009672161,20690355645787014686121191260035555,194748884720298308927348689736665649560902680287716,26936109643867417779956117622102502,36429743257668148644911480451045865,37484418632985982074279877377726956,11182446442734372146473777401552246012957926108352424974829,124955209249291710822658335581380364802275806446530696356508983595014929180150076843182890896326760952,72302214167530318042540963202331300807513962217864289465283982983312702475488621487820020953563820081488374897151]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 20042445776826651159552921221473930623437616109768608649949869079818098524994019032769704484971673359139467776768093033958405377569849961578604970031051498373006014543762481352653973846722674667583781179076100305429158886148834281104134302536653177911435159290511471068060521707510134136718271464508272109625075129769561483576673521571083542560184852474197792820825901466854857161213396560905637121853398851804445715642073800967543694866058003402778627494880355429761674472366791494450561971364565554767483686619413814296101895151462795377820179389119281120652726697816355602835556403952933988313739372434547651911663058089202297801332604945764581016749070210873348894211068157360799033923162934016708522973976946197620967900637210568712201582011848422607983858122196193480564640152704106861207673244041382925950893806761723677880364206127346613429124822350208229736702005723496698466785360183838994307427288928890939207074606559874526937742939569593364495002459972652780670121483525734718459004539999108051259759256039760047278669136583799610268954578808058700686604118343911666980442008377385576712984014747068635284630453369194934945180831903514871929638357739735258904698229241209935666716734807534925627332586446246400434739000662911594794076514053400769964181661218769703930360423914844365098313770850986670899356905165951490890518901153475451635117667612800693970451787503279897788881521010385290979898289842600571193291624820959964353700403515322555030973635293337508522970747302566426298751749595650002312568250735766591374671364052201521651520600424401533704078178446374188086008895257718352883312952999619727697775132137362783591919475466568476601213714471751478098874166723781676324409526643069822670997598688367805345286999743811315414376600120559223241557550916380835283245139064143623451367231629448528120461602373729525347910802035042715881036843967410813552189287071853349178235474537149421346470227291668556005900290732399506999442548824372265374010711736335842088289044605922829228902712357536506021750120146948066540147928340308826095659714726086229854877530092311926061506550710982669056460048729369462932154627818135615081666940463649266295128125986709851552465155155944086201163596672921766007022478615095539358942517749781871734672861970801740945484517270520358663653016774855784087055737566435730208367985878784139010800313429279792228813087455746983987565614540548149217594393591613185609050913197390896711615352786288570384356055539574484693542782880764802857402960426605468887364302189154557949514070109702875882065364596914754626359732765317740228783968832231872634188539232929131587107705936569164605962538397902924280363041377570135350621031752839723876378299676682240173424134284939829518043284802090550525475809488884492061724127797335272728429936670855954894725929224980557428653943232451490858507566918611729314148847795222243106460388649462436570344025996385259432762911871834878757883611476976978366737286738322761401541334478772063995129651232775513919203527730960209268147690577233930111198787830675908657959719655311790923016709396241300610922784870352129544072843413200670934573210091784259478081921824044525116161112279901094873081261087168517181354865383607829424784786658391326580708022889786395910026079812625420299327013171473464750818073813997567475374009220424090247460846916650369334690604558397951994139213497401899778935420415050077480430236422899743978582136914834071735306213963303574583932220593281007648663599899747179430531691495002949542347147705439516021641279656304143636167219705150236912546392340017997201992276011042781009089010710430838510461198735014333219742796663988362657190158725912694424836826712036838308596590539958663328054991787050457459176299277011784374301509098998358595334517329596161288015806574742385144075924850061280796633002690819134225948140050752547170390395946597530738317501857478496999460229362336784657623262186237011630955746166264318093447384638929540961071887188266739392916301702053889842970)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8032388858218151860399957738625538,8825953877872353276677363247111820547708367093167230268200843756609442581429929901126920900992530085102852613,36541956938209240966662420811063165305217582471686,1069699889406013868998261840393,180781498580257865092398186884493482506,343615579006593158382684746884321712651,2619110863585043060589382517459167066102286,1486409877147907927196495103754901710281232,36348613544294532526174381055449620,36429733317878731373643538887612950,22392612131991309025996220290669079,32291636445128713828308099138689560,66263839466624786078233,135891462873206770444357793359936990979292865690750241648668234598471132048988801941278205516185704986,372204042496676520563914927684375878173,24015393153007870083274670648597023,285804709479109633116561196507926567456,169496124003323447108306287448609430078,3288099321908715335158465960512,334986226591504508646497609736894814786,36429733326342539663833956932295237,107065778460608850265677198616495065101089477778196250826480199,6147526108626500119588033140496078706374490572538022899691370819623498,5538208122276341471248529380897298622535487050209661448741597648954773055547779145364674599167929149061089773231150307919,27748455833808976500777612638624337,121319087369427323371008308165183199401885728610902,101244698732537841961689140817086671829292559395091924025383514,3307908780684068553995091122779,36348613611995264138558119378983517,2177945404801116462586411520497713007827552,2341268976410901087159471533793017685514850,82523071487762040216949338439217631623962188442656471153284185875612583099374605067243758185928028707736525052515,30830530399282434243902862874024549,4753999269073784576075235334758,43242790587904332164017820275022622,3387302585072822131430645242657,8511596062155553586717572771615482196126492641130048043707032823745653945676267712158338451086114,106868932620058592285278143606612802948402671092047824969374499,22068687851214777970012095779478309,2572472061417237957083886566756901925046433270148244616319588967060641276569775000046986267740241091030054701963759688487,40891873363221060489675868712213289,334986226650931677818183599426451020586,36348613544294975211974764958096172,26936753373896624423361110571653934,27098557110553226147544162124634927,40242766921589124632175881371556656,3320379804352449236725863482509539437177266873431034553630075318131730292236622644,38944762048520955651369154930252597,42188273677377107017626805135153974,53011559360856856585287904925659868458708321626127177141537484621258038076,29856826164950110480574959842728765,329669314667782341148691644515498761022,175401428183101427229613827673078337083423846734658,1119553376611930238258924976790311678721527968246209347,1484751216796856746487751549816857801366677882183097157,11770990589345520778158051133832090484099959744360519998278,112498021908509621475820009055347863115289884623480265897679689,29856945013238510975154495763684170,206045106079863439670147307086117804875,34014232647260450506971616765847073281657789413167633436292456676602256206,29856826167367962137818615896120143,26936109651121710567420040023546706,4519459423361561677178187837448486507856399532227006507699135157587363715439198180500265966517776836636500009140720081759,200727545634010967032489831789606673249,121319354978374359577964099074269142554329829448547,329669314529122172874451501947819563876,7549614500735505621528542875798604100841877822919458419154095506365286,1484780446829679599098476485068340066614505056675208039,285804709479109633116561196501484116840,334986145461851585454241032296264899433,206045106109543777319896053578794769258,329669314529122175530890734953051888491,33207904660844987030381,2003732131537373706293480676285270674905970,26936258217225494326579274665302900,343615579333458902830439810956124035957,13384332785133133221665081297477740576766098189410002463779003125922753179437665222821545219562359,354245508532341465924518042068999904120,2814902813746090523622507485805807757532028,2941483367563356061683125033856,24096770410870817532915323829132163,10128661091754713866750324159287620159379868372128095198211357352190672195101086294994796336769826932215880581,679723090088780353531140713920389529298215719008959520887374385414954131009156172712904040391349801593334865869249430,9913353851761654337773171024952218390536703319626161675129247677190266428390271162738243738377124,38332820853849744926159404207410030516663170660420732682698435915320205042307948216225350833229645479480733572005,1210126202607623820528951541135156217233329705056926059121130755494691953170445516795260541870,13247339629301130561205342548239495421691698099,5449923915134967991215874215115423202898606239215473118995860004943639910947571791394275657454814758390832119,37105478598290655378413985066394649949003101590042178425847704331742224983579285412084999141995951810718613738723726728469503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1735579072373672603968158895566052237586735068407580605206093175157769050013184982103399113541710135593083449679448418741438515424129588734130330161492651833107385182572216097414796090305388829497740277329675723740128764320702916055664033768561110117582578040480806835602179420031800544614382293206296998595195056647393567354467226155067906961673899557619213953570812772517107886806101638675065622841300341797856357433790719258227573593646218720031521349459987747663028788480801873960023055255389412997990558996569312200977530511654045696490161097455994787964114561782943022353238146290177954733647594774135861639271776982716323023016766615744170102517516548646226855053334483790075052464432223452811986376309072134168509392070241765327220156312900214374654299960560520622336799360444718606450966841928292632745867037821657183088542751709974060457675393499488629645572234638185858479334547012673168446323099184809323349655800384209353172694282835242792193372069344675880139075453997937908089485189607729286141806857838008229239347015393088421807932866556764420134316646819395232696561809097344583541142765254152458437786185195318048997333947407324819866242705007073731633953385018753176717488267426659771088075296059809365383980795107899198693382148154231372743504745787244622050890387485413281276914033521378403667971841690298183901872346058722339051292753266042875539305275819616506629371446345983456696174849853073650553405658030826102724806725614369966327385982038307084078887005474389825947409556322651381257082365885141654070341766533087232245860761242654393518913315384181128834618113613633505977610651310550975745342015077065307987201174415448217510826200779627565193706192014294535210831675738380695570440970039603306497760354518753813163949780664119899892074147443145035620675164873656302514267210031075461900670654462658037695811737251778718291647348311092038043930066984358174601121259800423074825073578605400308765897724184449162696017259245248553390886505638478454185882370682599328038051692899418925924804419298382111522335612455527251203992843249363432639863537767182166094913847061897220791735532182075934182654118669996445836674095517046092329482509026830176130037102418520161517575927230853065419740153393307864224154259411486461403612522886473650001970378121034483250149735118994164544911389481618978839898306676662898769703714737896604798844261586077536478289557268938602161147618044286509513927109504001103226511451743319969521666591052697862955493843215959005861670955743488490556590917441146270440157128447120494800194622813177050600297751998083871492063108314096064600208624574515927218238738895285087559611786935447981055079489272160617302727363882126518787758672121752995255099787914828510090543738257480004700756004516847578324344623504131017458096696029324874960284938613922076651782948837442028213284385171397020270371158658604609053685095966737445317457583172027283818427885012870878604096146384859156439257902299360957441612594861345383272519997134764822994682069939949353647554496770444816323523250984864521364875553392662736765765779703510654079097480572808451018162958760904681050530899082441688626398297975685570)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [252563705030939839641123597313348869240,5449923915134967991215874215137663426105157213726385550339255684861219754341535992226539155912427895351516285,81210194753631472456691774951151359109650363929126144932317798715721636597056110785074373448685427847,592299738460408363490050382968052436804282271394077903350944866141831877709279508428105002841242682278840738569624714,5659434550903017273182482799740203534110691948302097867374301454454389273414142360568701989802051226562346459325913996427,5449923915134967991215874215115429535720198171139506427920946845804907948480319746634863023311836276597038413,44645776712785657784040452014681370615229365425603626988322704406622880665297410366270280089947918677708453813588,59663680933096409338344518968317602825498344266630917528100242,5449923915134967991215874215115429535720198171139506427920946845804907940503166870331212796166495202294472165,1829406027292823280369048866019675363012910288133999768199475623733120618064887435162009312764,379282642461150710796080217377712472259726081494272359190579850484061100496927281396361215286181967212264016803110399]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 15988456828670015465648085981483301056881479778893577480024412004221124122438211856174685919979032903808683047509048274448625451478186837303482073243293358324241860545306355942159248775457756558128437122829162820013548495735634091014305043801913721837879821730365904565502442943047969696175568637912538854585624807845379369558871771058587063866789484071483350868636046287898276019624365827315851644829077287801415012062585331346678398525493948033956693942185532769571571366615975202086785676119970307574050996836494369106106695602756516132349875138176450240005574623231359343809668073878851270303145585657887421567245338743738776395023686815124811363880248788454267771504632842467676244427915013019928321189921671223875417251159141225215325587272229747524644090702197566684755913078515872895484862042923525869994785746803114565172937740709677254656928157494008073725681170462778600459562723093365253382052064307161331062256111025022302299704617406139667429320176712621556746417981088313822478350614907751243668514087118177259625501335391278620066054168330085297920058834406426400085268227537678865710203369772324488688864819466794124315731339140698142570856592901199546326950964085286174409767703843191140641905426863492535893171892559928213332934779642031164580554716163914349720949937639259198420325332717252250732293740015785341877399889827737496157301730877087177704950526217519428850874394062049399511839034087722022283905198043460996118904242974364000320911238688716283480016125653067054377296563883154638321866333292066115721038759811563524852339033938055964304890259000745712451984787394375923810273735775107725447820074742972104527747196102853890376479251015804351449989290164652977009341141981519005683469784336869128439084707570888780297499548272537452411833940930025212023092952623152754175321130857254233796761215591183941551122875483835221915501739707306776276843577126461779949817841025232945935733427189775843056855774485731293643515337051993923888579217093977442026640285618773962812801241616722111477777213519181287352659424628613616291341347509229273049529655958350180355528683529151723521909015490457141174575761727249766394320583120678511679602914544758872483619751057122393925949275369555778101946034458646933130745261709389149163382184287947318999190521417168366514309946201173234411690880544266488309335720473513462245199822085988652460637316150448311551515753946926303543413541470121532457774707734545868933601839385343171892845856084011397102692243485069440752156214083523027962165341667397417323087476318062514208595693704277025431930796327878490349792663503123805885330383118109989569570276762934576072545788723145507347491238437306122470263118919494854613572995618220576032222415867323986580325466513558743759826664495972042670540)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10985832063390853475886201423884777994707982682161387347548,36997254528934768401858205558513515,5578428951414004773231938895201222257124271613326021985911673887783259683515245904811614762294930471768291783836296126359,9913353851761654352623507684466718641314741690567156229992962817204990140211375922355626508918702,29856826164950110480574959574228914,83125069013446640569447556557382974588079604787347388015338989722906716142320851377576541422003379200994255675318,492563410275784839898414221778520974917746479231404561670371529992986964475632192685195659903396701875631056092241850,690804753951394561520781358015847735537018137158703252739829520262287624463272853810007690344763735627076355506675643,127415866314672600573243792480064523476251192929489723632256327453802160840139745103202162221846208446,180786690887019920381739585985157636031,69726994941171829658663071003983224127068628710458440053699594395779255676801948082269522099779510208,5449923915134967991215874215115423201904687360470232074587275704938440008620027751873318894581995009411751934,7549614500735505621528543098833285986904936901082704289095193466413055]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 276602546138799206058389410209421521493200832257472802480657832587129943476055992098396369809013165286075517103620766488813268095625042391548747263905233909222048502542505245908881371012987718202224840534955990994155771091110941356984754267037573923729759360071723548960696439475291680472164597446220467394131758651786380628009021431908949330509115749084406964887749140185457627483966022719608891496032077352090742773569455010371426427056266406978576008881949391167687328409725530447398421894825130189608280523594580086689553970795373563025785208264860932099757875800123452571198494674420152151978969017372513168186625164902910656156607179313358798695954579458959265061431931518116214549974620891706797819126638720320775525659964965406877534798866303074780483187382735605470168820929734074251607860720135843987759415789395189366496792188483986906474666464051515341631537309184926078134698357945602252669691309264686136814901682511085333815309825884015743020936323252106259566303185710982554741503263638482134268001963896441866970929415833443528845116046542295990042356909769030436952907493298076487994582051219362592606787355650938662850460487087387710755153786524967338012493205579764076313373754555104010564182066413511886329153116850611484625251753185978223773880958755916776798826035720428794168778644658542956656556240937413696574549471899722076529752825571475301389340038440470453953202887646629421268622137207066763160447447375198729505540748147208566397421847846128447170093555469921747753870417060382296714578424388364832660491662861468621543246617030047232079456212063175590215278985535853259062165205068845862122785610079050591719075208224307411525901349374246727474460235048443802630538775373596936324417576722777358858525049596679207504065280036900384667051157250516109620472946446529376643802699786652840966665291524208768592806764013536828660012891640478157705957969732988702922253607490587310979769748197857711012415169969238802938752396015658282464675461939289894303451958071507461965658302145594852565440258917153897349745656420942580813960331707742763387639627919532244573381428258236830190025767448399586635394349068791067589168810569998217050708154276080367105182677889582855987926633112845471598419019818534306464369869937741203803169668476693463170759162934216886267761966992977915584250904195494866639436711357832624293196972084961316882205295990156865395335431389842443764916999993828125033684648425073170377141949392329413832040695307769657896088933859460866023931827784987387480284291480802712313502155740196345815032444185026468711495669966346372756031142625165597137936371025084598929528103114883765896002706004928667230696991860343443573696913227850934892850230994076092768008870764420317661367230899577556773320215643180)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [506646052782286946726394455970137815450218886815367313096240064156017702117428,9913353851761654352623507684466718641314741690567156229992962816069036553122482416023791734988930,45367538330292227469483878624561997530870520276764832781767173989812755852812741864016184381197680957727372989590453757255812,5013561790582493519246620787901787028213122372171696617577237196263607383340867755883881186814103128429258215290711416973,24097285315337684096490523160912091,81210194753631472456691774951372336333900227803279116858522588890174187262973323689339911582785839371,889032913913320810467634389525487981536748891818533152,488751012695681454781067330287240996717583845885168738059996471618,488751415778971184177969047232786924559708007540525898886921331022,110537589155504386054390734956925208413689932684322217893638573406833394645964106292412333102501321029253072343905819777804650629065259196798,5449923915134967991215874215115423201904687360470232025541430989460526413798152704688851438816639911813292444,6969656356431846056864068992144042046291187261849403975928188066308511,5449923915134967991215874215115423201904687360470232025541430989460526413798152704688851438870702901503828462,2241968659852104897605268552523647534834411584497378898741096302083553381972397075909413106536685683659086490932538717153117773217061926637226313328976610206582353441169918,83125069013446640569447556557868723334194724763600916226324478320651854692321512152507848568341089887009594515967]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8631552616658715365367312862305675622772482951937415099697769629775022141584495410908326578236486377188597871247811126331275462270797086878216135036008023192264185073122308419092027947365653135158400922448370264379121616469188255863112467677417570574786974282728082614033464450235003408177929816018170356748790346223587745991435111106252700830348595734705148055115337429027697418541299211638825372058335028934216341844927634353304539845726607416202379533663035795340529184013680762079070656834852755104523914436755556343279904431238224395233708114977549127323186372441661249473915059193088523351992565597324602150346272998569512188960818962069781357225729647716769537085505350715685289462415152036698433315970776515840856315895130525534924282082925665066649176500612258473656509496133563796487858123089217242329956945938888827700963358112889042321623726762739170189722883298106699802248824042910421148070097091420687306297654208574456307977292789566598925743209968281983669736361761843781868813528360224622679020301048835866496723441348135963641050404314987074396410245974054992043166627746769234398283462420652571154633182258806112656438849854700935450305756664440553548490935825423207886245660146786091469305999055761198782058108417298618005192998272337372870198335508140605738287690439345777387362332471841951364322005754296158808460192955479756755626895570247126053414656385506248521164696192979265851376437111333723893871328436739000217574956636160860832491369068087240957955567819121334358043390405670174088041884943239837841709205265844711619079558226697394035697975038538580204501777142284080991290315359274015044186712666826500152717051577831226167237977148811892672425830472784420543809625830006186886013548726914643295166434309954153928998378567713113807791880492447265859613256470525067925589591955838773178396910136080504030281113768325744105720020538113901979526771046664939096519400956704435606574624532205257444155224259744013465282734529136200542808704513993144674490579880037059423921351165855292489667768785894325122303335254415849455365960119215062814338299509712882799144214142548657792302086785867998798991216613667425386866365924135467056108497147369251299528462882886981901271942389248872552994935741721203631865146748640072136383976885571882207897251798141328990390100785793503340350861747958482801024170240710704304963807432063714709260913895541616153955055038045277725022239203278955238616553479037370663553991467995716786190304027604441031040220529045514986126711812639041162893271547909206784234538762965316803835030333151155498696677269876716036702805207450103042751094214067651671846742973591808817494455546341464394878450581597886689223958863288635753198909830093081123721697717945666668636810840129928653156461658565689910543412634)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2177973983284185192088931761632634967270215,10128663332593148254322122244840704341206188784828595257333229938829211162156610216291355667460294196383032143,5516518345920857878089835914067,204715715834672573900997509266607874900,303083537579707492335030861186820481877,24989711405599531839307121832534871,204715715280074227375363577874783806296,353595011656118440685056017081438380889,329668746621660526839036609379668763482,38332820853848377894456413829764330669874932308350163609320493909014090095020977218208887438009271254925411722077,38332820853848377894456413829764330669874932308350163609320478935198841726685540368952599224178716055628387820382,38332820853848377894456413829764330669874932308350163609320493909014090095020977218208887438304581309485243540319,4679299420635788317194386453828653646224967322796650831215880604127696544802365353366742490823523856199820128,38332820853848377894456413829764330669874932308350163609320478935198841726690192829236740966981833784601675408225,4679299420635788317194386453828653646224967322796650831215878776269389858550335172180900956343580143279776610,38332820853848377894456413829764330669874932308350163609320493909014090095020977786136168217325919580692393599843,38332820853848377894456413829764330669874932308350163609320520848874752275576427640927140229348962510809470182244,4679299420635788317194386453828653646224967322796650831215880604127696544802284302963744986593742936548156262,38332820853848377894456413829764330669874932308350163609320493909014090095020312604210994980072819351395271549799,38332820853848377894456413829764330669874932308350163609320478935198841721239028331675639796405949885016036189032,38332820853848377894456413829764330669874932308350163609320478935198841721244345730505940634366734656531412919145,4679299420635788317194386453828653646224967322796650831215880604127696544802284223728326260792320783466734442,38332820853848377894456413829764330669874932308350163609320478935198841721240357884219688931648429601827500172139,38332820853848377894456413829764330669874932308350163609320478935198841710351986756747552976608533296799406990188,4679299420635788317194386453828653646224967322796650831215878776269389858550335152369022558301569186848154477,38332820853848377894456413829764330669874932308350163609320478935198841726685540368952599222850514453523475833710,38332820853848377894456413829764330669874932308350163609320478935198841721241022498217581389584881505357371908975,38332820853848377894456413829764330669874932308350163609320493909014090095020312523081356564137936053502159725424,38332820853848377894456413829764330669874932308350163609320478935198841721244345568207046097118654149278100988785,4679299420635788317194386453828653646224967322796650831215880604127696544802121964451497047428929208140800882,38332820853848377894456413829764330669874932308350163609320478935198841726684875754954704347062423320735523119987,24957435293893301885103542560066740207678710754195794396068025758281306480318744719194722648554011680736404766891133240451956,38332820853848377894456413829764330669874932308350163609320493909014090095020312523081356564137936053504575644533,24957435293893302142006753274596012796442294349154119878770476768265806654286400219488429728077382252538137899345003954676598,38332820853848377894456413829764330669874932308350163609320493909014090095020977218208887436681069652820499735415,204451309927573929042768220652066735781303998498371947692589267011840462686771156739375515438429130330770875919150645096787059576,38332820853848377894456413829764330669874932308350163609320490915858736841331800737062350035061646999575563707257,1365925023934465614586856837162196759098012636382007560872080346017174363114359938257772154839164398770407978894714150228075347804646036350280570,38332820853848377894456413829764330669874932308350163609320493909014090095018983376215210062871713942230884524923,8141586158628462313562397142892870903499510295450670441341,200727545010089185166370624409654502270,2700651025758472931435493548140735050982271,69726994941171829658663071004204255258047389134163019514895588286693166620785773848972720796862620654,3644632099622890358545768162287,301055737132816496929022960,360820133009094493633250075275370495198711297378095321186580575218200073798168693731319658777665683633894118532090155003535270898,314022468434739350727720728451674416173043976667435680455912304442346620851383798731803216701119703857204431291524084,28198443710210575655670324955174555682462999690419919062783766370240724845115809010627006704847556342178024703571244916912297360461663453648452625191419784061969803658792117247]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 324698265497787849203690049978161932815488899464738833636013586777020666741032659734718985627244648071923373892244692251918912723756830566640966997030536886097741464164598524892144313786457268247109465741051582823017066620790938574244687848604170327007842790324558636631177400915424212882439405475455123834563797830337055621591969588636323974514370234522917104041976743868969436789695938587012009862563289923490337822459447137522250349719065450994471517404207286299912600153398381157707213827159347964746266875180486819977635092142594111783138527141170530569801290199337368947989041578795654646569068469984192591734685265949852887579799037590330038539058609320502817376258671158682184643377342573265972990698513590552519576598993911999173030670792397052533327367579492717420175101410732088158576902102416845918791325751535982997499684535407281893111302486109284420276757263807724373610644087357226358055336212577817443835307055858854270040224688787196343998608195603374357988941460740417704158185021698576012640393134275629087084892449265923447866140239140487590972955811452449673114770427447129005127863424038546455812220563856801928967491382105312034701378799088314810327984443574922982917409870048618269983725622186166016034293119979095112055002636185483235254237240827415080612302552574323693728019595126969740984893958214672626428083647320318321683704921819026400278696188814539994023463480609637497030125462808627582353795443041239455294334990275508980829027374148719723494448829465360286238282804696728615751337740153341684405884521323917854947908565591259297815499284429058512588607841288805767014278014479935701154728933181938070960420404889950841976701185637897493983365769510842327454153115913126716742051647821995754068336742292221774889127693045385098280739226860710539134154137148947543187703221403628426349196101138933589311825835636643398693976888010912326764706905592615160905045691992882531736561876997356933047006559518106191078003729674779371930869470818120329027984759718556046228801239584957582451720795552498220878738296547658927296327257041622508794785788655661625120899125037395719897502541026255796734604337136933038151276984675997757547819233519602912726079426698216538655515846336499482206156573979080187532234118377483365258611678601133864066345907741475190179757992676108635480394777282331080224789323025022129393791638286045497849015022462396137724210979526903454757288270648916767346200201527636210182712080164948436970872551657493687372133403522790227976316699733870296765025487365506885537785379683972658932969349311056953793562794657678257507005403320197009744899088592525060080412096305198485851509357996080779396801390498116411242473931407862544323819693825727441580286531847465660742050433218596225391068324244033372622070623263220457124741222930800059666903377269245669817467672954311980039125121159010958502302943682656521562953911714844993987587167266613019734788454420204235296717695250009)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [29856826167367962119804217386640402,29856974723795764439373782738969896,8141586158628819130934744450660123121291832237798642001193,329669314667782341148691582941773866389,8511596062154764362629769409665920913948807254545345729590910222439026707842470039289581306750363,2795024364603355056516183785942782283256288238272461317809285947909521592553535284532373229770857617726440529678390770409726791493023,36348613544294089822331010536088992,206045106109543777319896060175864538529,1595382863628683746732840535666752228087485845148378530,980516218044207988565208049082,26936278030309866492907713909138889,38332820853851932243764156870257355647492862795169003010196948714786457431619165534875291651856439008114222671326,38332820853848377894456413829764330669874932483599690374951698556913638576142587447498636310063892093725464176108,78319290466759069152309524245258629802283969401537631536744073692891814748412545970317944477283602345905686160895]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 315180200673502069817772196035684337037155227348869674258322687851254973790751979726717380716928718519699491134700259166182385354905990392741714020409381370466911816424810827238726181657421480708595153773486802435630526096308743234783083224245565188026743869186444088862206553594010246904626703807451718338560029761683691747336893012221855046725969668875365526656740105510659855708527421382239069048739155347795453640060772317509112623963408609471690093580152242516908409313454005016055133504191053241104055991432843365085039786487240165143856706291274981203307435568179928684223638534785252800101696280110310379190704708487884709772707628273133684158115184234219647892660923832113452719179433651256298157283615989166749964710485497947473907745010172991843427877105237993649213687854088220566978678654074941200046204513396466694324168224349572511490972761637418089818906701033878694651281144342454559775009660381792080745944669941231978748674364748643605538864019999241797557787160724707520419441241052602122434926612275463085238385301227183050451350609643164678989514361446323265039624618458698767235470519122313727095284373199171352363415716023634119393263575851552118700432094841338119575382157211218480491585954435916267059524153239818639407092020783277114591694273677220331115939647876133674575848243734495425610024325788112739932151258894097029392113204513386648326337375978984576174162880718409225197409169958986929260011899896579110475373625442025568385258829259640599883920353299897128944324235564704380197875090984724233875747961555052376195868582024618265602362432448521753295396539634905525440834453969677885818933108500127209654190970819165574843614654912695377964119211569692967118501133224912266330350261662515170299301418206650124080189758520866251361803101100416329366265739777688633317961022136587791062770884124758608059851404465616295881026231944515935933945124063019587230542409439095505011720879301241238716430131689545158102897517354504753497680968308187052313442046007355660437838975585488740762260745566263842130246982121249018218494241346513499762060557343107757035025455565099538060647925340132062737661640065547392557697784185001130413776481124459058937795870416273934572064603959334294019732397433614057494109447966008020706105253941108733326030385888584919479198880437018407273522299312356094100091741310885393963963284351691164735160795798463994482616670473163443106986160997490656732294898751325849853047798316471836234584909685822876244510470513310307715585887318504868067878276216897811293477998663656130634862987620114432321875424010374666820948057061964949447006176698753306405532024071464788259522026661899160011339732051711872694884705536416688782637797366657666737325281792840565088762881756654261290384680539328510599770805267238672288977884901241802387016990940775017614965)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4679299420636222197725116805451337359313093602925903687768182216160456228116065105482532402602590693759231545,40242836246231619959596417774167610,69726994941171829658663071003983224127068629029235472216808736551526887702355422115273534259700278972,7339766774710786916783191543551911845821534650355686633900107410473766697577498533326363555914022632642684605,7339766774710786916783191543551911845821655978343814445342117816652288704292991265803150678906248962777392830,4991224191936953688893710036055005813745374362639187222241393411675774286632276069874425778627316154393274047,4991224191936953688893710036055005813745374362639187222241393411675698050089805821811871023777793759653242560,4991224191936953688893710036055005813745374362639187222241393411675698050089805821811871023867885546094307009,4991224191936953688893710036055005813745374362639187222241393411675698050089805821811871023777809155500385986,3763492480380742175149576857283,334955385490206921682266297265050481673847658731439896367935445634640432593143457079523462047776728307420219828184772,60127369418430766422287905124777261843685324577858320862736624408077945131414834649668578250744750735973744223941,492563410275784838531382518782175329023470178941815364507940259756721858610266521450576614464155465519770911633417926,60127369418430766422287905124777261843685324577858320862785676238007066589639007679123537756411047409283011552967,334955385490206921682266297265050481673847658731439896367935445634640432593143457079523462047776728307424618948437704,60127369418430766422287904627939774180013912974937691807277968421553340191916839055478836864801270423227801380553,40888108580347524619417272615362607626202106778740221724601494828447318426335689292292750947840001435806627636938,334955385490206921682266297265050481673847658731439896367935445634640432548541966682462215764705291762123496816223947,334955385490206921682266297265050481673847658731439896367935445634640432548541966682462215764705291888237479716824780,334955385490206921682266297265050481673847658731439896367935445634640432593143457079523462047776728307420219559749325,334955385490206921682266297265050481673847658731439896367935445634640432593143457079523462041731804061446293722080974,329669233399475294901120409456166217423,690804753951394562068161439286520877053585079337049519089857476067958274710071832163447951238687088575664902383970000,551688214137298088192765067512813847504111920905029879623018147325702662256128992237280899764114198448294432189032146,4460688102808745235149595802857950492928091859,314022468434721430308091621918567129522269686297393141640574825080644686813656971422338639304887401688945562593896148,4035079456979229408448356684866477031023382084251595127822685712137843326507432428157467248340140062787145707235024414421,5376638963954068625468761850526489245872367879423374915611760342737056569322013415286949299980960037049556629641830180567,44045426392711730179840097079512999902186437668224526512033761623315438696065514371493532613970869221306030515809779152168664,1341043953006007098719740008198173119256661470361364185,2218308390974365339195726718947370280687034063454625252714422124934280413766212724651932912358976666248428881021068015270568673781466,341189414959899273343325122859448463466169319686355181642305780840840184960700246974026868254509580287804512772148738008922826459,166738894523250197093122172505150971569581620652100532333017620363424604872358390900606952495015185396778317736171160916513103969063140435676,69726994941171829658781659293459337495312132212827360470877841453563858382434582807246095091570419421,4679299420635788317194386453828653646224967322796650831215878776269389858550335172180900956343580145695696607,60127369418430766422287905124777261843685324577858320862736621414922591877725658168522040847797126480623896209121,303083537579696609788954856536368490228,1829385139413307592567344267165454701354512320698755683424949540362149556596725529653161338860,40888108580347524619417272615362607626202106778740221724601494828447318426335689292292750947101969521279548631023,5568567401268523104676451142975339235287700301300460706772753733845299433775849614690833107996997188086112257225240193013,29208918073456638319475421128959991,38332820853848377894456413829764330669874932308350163609320520849240127684909153126990106152795645783414841387000,303082807254484881893734002214568208377,42269215117471162128214846781695994,573444380992459049732363886901954687610218520873771534798055557155500022774236804331819205916661100161019,70000534789118536344282701038057121460515948157006339998708759883656548217489084678703739104053536764,573444380992459049732363886903764380716317781023347227263191491445336323155611657049675261068335065966589,69726994941171829658663076432952411077273581701253863658347308769303752115602314314567639129678522366,60127387775379220858506110803679191815745496747889904034157311023385481664086333001446029690009862314028964095999]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 90550456461594035236739845799434875815113627592187322730421177039822488201887318041646983770106273106135912168024391820585096036516969705885756739550308121026880090669499932324892691082175331302915818370194363377158941882993895696408386096609597238329279023740408479533929220002889546719888046140636894103173421687249952813281510719572761336274608577155275656636912470091096062030798966159617076716049518727885686954500216234738552720488077390063908355056510421886710092566395944105460550178585218735266934832247451159270205146645699546121686652907792371491544088552206307976874668383756210869480106757559219979248477589171967187390290610828025393078532035315360434353457754950295695266728639402186772862782067489284223969737860202800671760023364729663032357788380051703738808972632353126276909213351347638088095527933834084976223739155175095132736956331025524966587639812563717986054210301453388830790157971954197608437304859124241555359197776074881427696189166455562536383624886799125302622940224916294966594846545553393915218298555191807140193784611676450867656543418788647519861721936694078602259982297139894221912988335268690993657437018570641231832204160503111366430444851007661843602637326252779923625254484504706254871068084277652987013088519922788963588015440972879162139326911852006356928805640958370863970210787778225458083936482985850268526034395091372266536180381999590544289371747989791771963296476224308913563222508161309903002683716358383005467058420961088397099070317443193332954362064703958426086933202151303580121303201922103041040954623712627466768260913266354956764418327180390199657248192435992896584719612692678041234408138544340902722231219972475940760803017590962574441100372004042727492504840862211818158938813710909780745336562891567944655046173051709316810874063338798222711125085013072761330854918858134662730685694074352089349476185399948763127750547708186457278729891626513372320299902329285297313942141322436769286862776094651215441341110300157256248680234651742109159244104440466763020049467441990988765076445789918954413372128009061792596363744066853392582426928176776549683618319543383702881545881162678162557666801774227730839329746379551425012173469903887440087199072763155557929271204730951190203415515502642534943687893141019449625961739775046254586261759915611741955137422319238360770624293460868406767545944653885979575064491709827218768769993272996300828242809189174293490082284674199181804651457949088835760123290682710691099829475855028801704064667083345262938098345211751950267394037744950048484223864177999320493170589810842922285629829060090247272734973325478829064728525245349142625376768459935230859449314145743235653258841984163840378387915287510628120447438430626876198330276784486332151759219832435674486916108668023025414986128743557528525260790936210078101366231728833826365121049085323122353673419925747758716983201433113691772949260218297609279606498967260040260944446741579513822833333974927063168339210782801832617560287414902012960413731672)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8511596062154764362629769630643148457433192941568508205634737570618609757124426248174966780569600,70000534789118536344282701037836238605953451063920190849016023771645985558356058708930998181841446913,70000534789118536344282701037173657478333727922327762994884855000952692783438226194982735167900198915,8511596062154764362629769409773785386801576423758987105226413276846304075460786196733639813867524,70000534789118536344282701037173657473396410781342015373282176472234470687188757496585104181436721157,1110983119115132067228796997940546052722898731390363675249389163009153668062326263103776023099905262331910,63734749182519828696564724355789474019225432479602448114241675454184370644205007502748381657082978547306307102727,9101173711791161894740791744861200448247195721117855242978214148892780793859122411306348118120152036194494472,1110983119115132067228796997927880078160850422233728862549040590806881293540336705706770402375049685346313,60127387775379220858506110803254232995571118513626271742039666262557455168043677481172195725379477001640324737034,573444380992459049732363886903764380716312841898278333098912870047034973737239394342712628251484548605965,69726994941178792305626765931937162770332886266630626657538642437847399091168115407735313137613776910,8511596062154764362629769409773782094988992759217407657517067115974712808727953432682516698998799,8511596062154764362629769409773787032306133744965029260195595834196809058196651830313503162476560,8511596062154764362629770072354914652029275337392883391364366527489583976029165778576517103724561,70000534789118536344282701037725810666050306600642440797374560546964118319784068389681977657609267218,1077386947982465004070738920584100343643875817245382949512178602753458610525546738992555636195554140203027,573444380992459049732363886901049840962804138338887555119874415807711815807447109787036541840110964025364,19535299221070966480474747032043497680779903086264937890524436166287522059628839738554046494953782712853580212250086830671185898025101335,573444380992459049732363886903763718027322397840129918010679155633394170214910164572091397277421972596760,573444380992459049732363886898335963884784513342271978895398196580774692533829601838604208657834606438426,81323718504470182563084228571876525728821066099220875286836066895866261664698838394055935274772369139677404440603,42270492671591704640658542677895196,34401264526974473646414918148335646,8511596062154764362629769409692902254987540839833406612256008223953801375460331715239205868251167,13462207169725226381918853267535079741531158491879471589411,334986226591489999765774822905111914532,1110983119115132067228796997935118298539902826542467449868686365037877798402715628397259212900657449248812,492563410275784838531382514708103376347087312693735751182677898285143582004282280773297236559297043410315500339701809,7339766774710786916783191543551911846152993722883095808427554898131521032801435210368383157571778381478996045,2572472061417237957085800444544404990131081342886417744453392455608080149074539622293161400975397470143377047034053896270,74556815046993198241716565973902954077468781543876640144532740132460936837917350530036671184292213080955683973250,60127369418430766422287904627454025433898903453607051476118764628944777114219274957593048156668325552111696849027,8511596062154764362629769409773782093181064850800750638797294484778436795489689197496652645116036,69726994941178792305626765931716185546081415405447408652683445416534140220224945954592429360325699738,4714342874379803979978128140443,80569084058894210837837936778715246040741639125073801495574125371699092533967926583373066928376872121932829534364,79967857157704109531498229745937175761733464392553271608673058882986847023538586821846359984790371333956654180509,79516936981811533551743449471353623052477333343162874193497259016452662890716582000701329777100495742974522665118,78915710080621432245403742438575552773469158610642344306596192527740417380287242239174622833513994954998347311263,9853441257835905293508650334095430128234092139673331783117601561083401997679536821105033028405107642607970464,9706657346412540716765557796796096564023111980366561791198395875362638933609873793388551841006059598668474529,9780049302124223005137104065445763346128602060019946787157998718223020465644705307246792434705583620638222498,3349261682165680749125274698248852585303032754761558226471188179109904520606615044955827243417880246439991594976205187235,38332820853848377894456413829764330669874932308350163609320487923069740256997308267028450549308523144873727076516,21073691127130314086315473548323828686648653654345950773539939562257595814027172726025025730422003412269221392540076242741413,655096685835912065282033498078717343840120540303796401018249698369430808846106845898223453993922379449556145543424166,2572472061417274668739681829629373618975665729290277194035637153595903914655196860287481594884068595722319406733449078951,38332820853848377894456413829764330669874932308350163609320487922703383587641294865660748467847788606837259085992,80118163883001634858083156504131693331485508075683404080398325499682983654561426444942528052101096192671203043497,175401428183083481921464366653289968014589962922154,5376638963954068625468761850526489245872367879421939271488496291785981340259093128698939092142267964045095042012837685420,5376638963954068625468761850526489245872367879421939271488496291908622887703309799907107498417411308041396299609174812845,91052823015155026116368034973180655253739626368145599800018319118081686852919005528081036305070401710,72302214167530317808848114961607507449257443639585899645091250486259747455266898944277344107443644400893954205874,4337688096481496281369752861001027965470334500107768359129295833701492928162113845814087527473800912700261023763151300793,1633829685685196928285573481078154397893571354906825803363880057224128951819445205859555191118,11182446443465256829501446337271535702688162318627585141071,32298552723571063886619654483269459165114004944555566603837765884761462484148645112149,8511596062155614295120454825648961595958936376295485538515458912090281652064979912697271254362454,330042799737249488999393648,611520041609481721311840405666189271151336289373769781467750724157502983746201594784254050710236596119995,6920232297875578748431031235807486984176520564452833649276754257314149794025957665146735900286771004691597244696997656564059932239523613524503878109316266437119]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4079285028158867325607412377402365454117222694544909340924551201978811034864245399613837451581342672689228893407783758124359386964914673628580994363410895690468626921675799326542915499370857190207856789266362910343262837638780640101847568873553450106868727671759608229272003607868484062800334025436856661942694890561006374593974399315823908510805959713992430899288197311311898942114715431800334835056302818618402922852861090333721188180570615819051343027031442017497982954679033437086239545111599446656895133133621514656097020780848022726658543880478967521516167106854975032971575559095135020401864022622990669845323046536949005430338034851882347992946657986467763419389333432894633062444653412518690611151148876928370227027274413296641812008785561568136528393195134333495236641756380979763676102188064710032213640650291096037556097881614414822473732663651394633111504347072004401892501377850360535204671970920252032601521261371539375849877678898736587573564467152129475473837000532344648336692476110096999852588101909545815596264804006305490968953754255809257879413225684994543888379055199226637769437227152800509341471897263145999037440027737292899709111847291701491283938802527578999882441960176257974568744190628673682739055186724813859128287607501422294674565257625763314661935450388330788486867059630256147543997816586890851477648219520284361041577821714917540493698924666003140620154996461138240895003342647307068796670698842333726214523405781177187220585375902840579757312013189181538771929404252829391674960500995762977733124510085080995685789744589054039716866767417808275874062221167313752010981539115004293708862377895147779486383712631337594110855618866491293797782281008547730455064076609308601671524346019883116501977791405749615555315995696467892744894648056625353781250560800666867877191028469930667306063514643869196728562741213690128679500362865905699608574323256537914067066465986852818063099525386441537121750795887163216335962115240451681688648512829409626371402063632511050883334127790193925630217785448540786528219587680689029425055383018025123012286534990672355551224985224792821483401672018649995040054851148008480823269498408185055329173642367902158958538300302214740702321871029477986282071455924495482262792340973235281274197995957790791843977281612417637744594103249369864272803711883484668709503652105969252170857941592792627174549072199458749708481977690369825885135825734033175419610271234420720943204848913189192080186038308209322804089844621692057943776067949492769803764808530921692241089403262854665280545240965389422151514901068160815581026572451849392511810318249609262663445580723932872964606915516183932660393044560902411120441476999168099779792861414097864596204967140401538177255820075090174863684836031959333846376047291166600984712205834824698170180023978326654239377162178161993076579844611251177143147620247277812437391518061506243640500261944211634561377169117958958645176274592922620547464129363134185109837871951274260740012812651574926296040197678646877618043886287134915769876937708123483829942720096047198376687335123095231731338845882155045444147822)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [364891909147621198474514203784750836270,24168801814300757705723312441651616510273511404588907720317191951644673471407306081256540073884883147272302793979999061576034111723776875,1677026496120563267219174400007322886515643,38332820853848377894456413829764330669874932483599690374951698551797535417166882502198881254945360563881910578108,4679299420635788317201846970233942867851325805332172629975536853394088480858496997883892094671938356208839613,571203542558079628564678585233635272526685017187037939823124435613494094347147502304185961620435667889086,4679299420635788317201846970233942867851325805332172679027366782515546705031526452843397760968611665476168639,38332820853848377894517530380156459973438060997281159189243022079214086004345807858313516421932859345216733293504,38332820853848377894456413829764330669874932483599690374951698551797535417166882502198881254945360568281030831041,571203542558079628564678585233635272648013005314849381833530614135500809839879979091308953846765802597314,4679299420635788317201350132746279196439722884703117171319550328789148982862902808142506151191625610265996227,4697656369090224535407525872163914928023495836915344050662152160930621152356848775335331359783516411428711364,4679299420635788317194386453828653646224967344189415328973596014623717140585508476678783957947853426703576005,38332820853848377894517530380156452562744349809044652080650929692893486527509890498311537182802115410553185872838,571203542558079628563767877664630572048946209007496988400097169830108263733127514065407059682660450413511,571203542558079628563767877664630572048946209007496988400097169753871721262879451510652210160265710382024,38332820853848377894456413829764330669874932483599690374951698551797490815676485440952598183508815267158898617289,4697656369090224535407525447205094753645261573283051933017391332904125109701328501501366729398204022789352394,571203542558079628563767877664630572048946209007496988400097169753871721262879451510652300252052151446475,38332820853848377894517530380156437729596241189247528180102205422789196649894892205497646756584979225217654172620,172635677713451532995371632903317937884403153971992578038460442583367521712226219953387475665003770515912251945157807389347523533,38332820853848377894456413829764330669874932483599690374951698551797490815676485440952598183508941381141799218126,2572472061417274668739681829629373618975665729290277194035637153350704628116654588504967119791043790217416592680605035471,571203542558079628563767877664630572048946209007496988400097169753871721262879451510652210175661557525456,2384669249873474457296473935565034476077431909083778497140934855315411914537126859542638933715796514766219704347102236141435089955793,38332820853848377894456413829764330669874932483599690374951698551797535417166882502198881254945360563881642142674,4679299420635788317201846970233942867851325805332172752575180853683635648391373153447878667389118687345748947,38332820853848377894456413829764330669874932483599690374951698551797535417166882502198875210021114589955804474324,4679299420635788317194386453828653646224967344189415328973596014623717140585508476678783219915938899624569813,4679299420635788317201846970233942867851325805332172629972543698040834791682015851346489147047683006360824790,4679299420635788317201349646997533081430201554062786012115757720226071285298804922353798018246754494161464279,38332820853848377894513456308203783590571812917667833324230732072059860567148130618908373235597900232650460867544,571203542558079628564678585233635603985757544596212467270612093367829318283824544323787619376184504200153,2572472061417274668743783725814972617932536086996788363584165145169467005975990062285339154356544336877376769884311104502,51291132461619660937511087209833932931889705943303820232010074962369610071882133468148094358917471636705266418304152625036819276779242885711325159978895278323379199]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1201327474273630556001246537131060667820405939661603070713716759566223807720576911473281651129755765522240077038379193515674652132798426399335816248380897998298311152015441659697404208895024357917262625552129273256330558794606591392254972863580043163447417140534413910845058688157761454190351884771445652265591112122199445851483545543350268968702327147099733201373277338268074348605571514897488793131790686862037497459402239423330656680745031444547220511240972166413925966447511308889893445866305058399559435281640702279830913836192907499311265763394829961730641063500164284931628221853534769641103383147076278010206894613970987823359112389390541180916962479479335361091834643429560424856368939505322281072489479283509111023724166062804938374175245401101026196440057691761792708413746113046805188665957446941590770332668601449443176445171013426653633387970560349857663013716566634478508187937876393323244411783015369798443426143139547882587170203671291586291898089677730225004411434999805926784320580662290611157293761334188150404539465486408216360537244239905581900003378339291124752827542084185851195059957787472009242006132202665470771471121248120509197443816580295376209649099723704357160667355372098148331706574197847600749303636338280723963130210400491463522839733370535096359448548538417724364560157451734658648644063976971105994995990230581343842147102350744694340072377974180380793344128065134444901330090057353035959726404195067395876223664397005557471010912382082716944073207713114405608054284198944965549759500146208744569049156113238123429754921420683346945440571854085188236470202634934894906935593247043754382137688661575015783591015869709004486852810585852534486311279295398487923201485214231906166231637665538073541283826097941395137485131887133160986323902905040902732863887702626589690197615143611644668876528835997995681605565365486638781374938499393131273800914700588210641588340984062799276245571520910846779442657750678039219168722268479040584723450944908792488495494562217409029944373493578102847549877373215537402360601284439176801991953325922156405721036555579540276094397087168711569340951288361891539537260065419720032448337158878884975550613764530929911419831700545457251540315524751225247978347496065779501318037629552758871911017429947347681170052725975945664522358151356448175585111819957904425920310897395324811908212451670816067852771575578306507516019163376835104636207582553053794242042974522088638511023507911004895629996337021039312658800997136053384323981648703997995352797479225795067719348230481242449405277302015362144808766677666220306975086013742976669188412388241212935819329784649869820372375331236590845361571214635214057635878771614122546098592579523294146017135285798668172611550624922208584728057968849897463303564434995700172923780436963487495556351471041559771730908374669075834098624043885286200153293150703660445887456871764)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4679299420636122073332808923498794097702553716506120401472567262985478919467353196364952261545051899805412381,8511596062154764362641530758557784027751573187374945249388140090459453905293146738221978516303085,314022468434752789196173856393488638571377342989443923138278293915263163365332416764569680585958314129681766525545710,281816538684227137607647391347250867439,27436395176856734131173229066918963590208184670009293357322363932379537976240303315181053980745311540397226002951653587791090,2572472061417274668739681829657898588149986127213589420794649210150717649348063489110076249843210343845819142988613397751,38332820853848377894456413829764330669874932483599690374951698551797535417166882258770351929868309421702902820110,7780118508980880667383824597310441969673270790168164462150670480709727767646356435628132273880427934393675025,571203542558136669054432302532132920037649494831382454551803613283938097547189313741978995827665671400843,421295773395142802190216546356938808294835485081749681136590007756,8511596062155614295120454825648948431119008784517653160991017407115660488916953347166968047840717,4697656369090224592450999868856516990135995257025410054587098916015064095115427346093924379749709755688529358,38483200975587119861350442781767249238848999362803460779602202615814886070975959544370867450705268898153856347599,38483200975587119861350442781767249232516619482632792217306770208873644711948907839596386397834799455870589709776,571203542558136671043725248165851734476175997137674352073109504363588144709976039904170410390441076829649,69726994941178792305626765931716212514255605342693238645996728840525434976876797855165712332555922898,571203542558136671043725248165851734476180936262743246237388125761889494128348302611133043207291594190291,69726994941178792609183630680192006840532983546248886912652786072305631300137626955670157407367048660,571203542558136672038371720990853656541766598105702054116254557290168186090460786385447622411079867542997,4679299420636255592893909422239480455114711330934168800495532142493544679220100725010179566115371909940096470,8511596062154764362629770293237769214526368423542033084100478538052243109055135551317439315815895,655096685835912065282033498078717343840120540303796401018249698369426789225982333737374021623056552980690954449169880,38332820853848377894517530380156437729596241189247527175618802201589379630199627691954931842429401917408860548569,38332820853848377894456413829885843819180745875126884928123775505133533371744803421465511554804011283208132996570,4679299420635788317197868384342661859401360602811441848203693542632882039808902741032716509247854131072314849,4679299420636222197725117230491683307581303611868606571864767921425105785707811148565735969541220241302990306,4679299420635788317197868384342661859401360602811441848203693542632882041138536632597713272636195116203224573,38332820853850018399379975216754043718972623991877476569458486005577348675901746393213783554778442298093784378879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 10230811065309862048998174913471846463873157111619533568005718051912818467038168608341267786271603927831607526570558024231304097198851712263052039642815104533298746063622441292621920446339057389688045736728589917983797907882667006022262621055062207990556909452638588400260522705072998578129609927839522578582306089081938360615141665961777729255295496159085767870056293415249609212776445140404918204625223483050787702882554293305852683639577817227529695170164252086343926125636950415865955991649063731604527648551172428846272069345617358940449864368026445987822726980764627260685426017986740991311210798450418623382524881283980866552208949795902217166144999250679153052722731852030715024160786722268709333441506627263799987981159984403075413166461370745904101495283940086256229606078577110100162001260422451434696846554996715044226746357289526981654886159398660920263464492898921552818977058166247550756061392861803443936779207719144703577855759216458115816626191153401054354001757774768774310511999123953293479877339431415461275281209977133489130833990766367027731434711558882034981592385990466585402903192555083551420019304902181331917349816350901732647888851762648599643799312289268640447361074665469764944929855178504245350533017814551256972834605903456041788083671696998966329322925756664425714745060654015764455764998959795024049762815877598470215640331494478233138390489643245700953913691571477976177944835777528153526521102408698762694965742299266894657161022368559173276485896669422938247162137563255102342305634820235997068262272525877773823332541905243862162585672538169183048956011328546510404681306492119991197720752861734698621859800736427159632717588799299859740866005548234456112116548285674608270129345741885540326297294204848674082131598435470681581649586763635085250532645626906864274575457565349541802808865336540940360664401203732419548520876719767426071805694922308223791221400075666128105537280404042044207989029338024735076025353244279038726252322662937103055500359336389228720584227453904283562146292686864614305348670345437457082667034664727652877175398107904488979263857609634361546363672860969530206316045513065560234607064252156770501199712754078107212493956281211564893836034344509308297666758185629015624325241098306920284585394298743072877305414026720467248881359851472817195963382744446156103156963938333627631717600991132717141933133239526241012798249360244150214436609018372028009805611021311744120695134372183797975446122182371596308876174045090559358364159822793657784938593762697956744486983097808800860514050259955284654605424860923559627260182604376902499793087530188064550208135120096472004717891898947247233352777705499392353183188032400125803707987616507091149994230450579331278195867381778609603648343189494920379781618390149254111664376321837600748583814190905244041702192481475605229529271954490629641918347117233926156984280130651061459327054258968499733461)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38332820853848377894456413829885843819180745875126883923640372283934340805571571328311530494911169830871512493593,70000534789118536344282701038057094485758936521453561457161179239963549454198778245932147833888157232,1039013191181001509110852417526218851451549474786702026819765388174834240025008418195480096495,1039013191181001509110079273640859486566016505814469457472854768968903962340391873898736627538,38332820853848377894456413829764330669874932483599690374951698551797535417166882502198877628168027833978092367701,4337688096481496281372760397627571274335614792519136441068456203552510274190407968250820802149653659870071499037689884504,69726994941171829658759419974105366755340887550975551482987643630350146124682705801207949828846366553,1075147203240287192897231017039358802923962644017467549523347243059855355307621443862195522187998777159514,16020941782598006619471774421684757918914879659842339051656482498579027660678123311793124197642082,571203542558079628563767877670964387559756875670796697467926530645118086114350733682291544633666326081389,573444380992459056695678657873493588839129887489022345879742535320681865507194726114177057386089280548719,38332820853848377894456413830189393256045413474018664830561218748832150171885187884650421633048460008848873336691,571203542558136671541048484568400156319909001264144777293708361726115652171426641385290802154681288208296,2572472061417274668739681829657898588149986127213589420794649210494056521648238871096436671658724040152962578781164384219,37484418632985982056254483483537372,571203542558079628563767877670964387559756875670477920435763421579190241781857413294419300800026745352186,69726994941171829658766830667816649373053894776331373676902538566890545971455870229454943442058719228,522115065303202436682258221922627371121030580937111595259043335929997634176154097252001284774932859121264001659547647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 951869699795331311176465661224605958493661974015014929247942558804029302274397451361745629359198257449507224345084841437641675909884751275780396242021072915497680382997536380476524360227965692497301533111072965900279935679283054528027266226520792166360766790516062695284358536066676230907484864160026327761110174737975729498696277402637585005781251057984189104950138019509178033581348605814788868830850822849564721855355091579586377363254568678482588946808165722376856979321026092688969408593561018257063425729299347233013619319123171790339086407774094377907882848691435617599985823153554558056222428617645712457521327320626103006674208309458179610339458704432114240439137514615302684954456666113331301936796137045481658161213296207663320966120846964139625135683628131839046762237948209347996304479033017169773950984690414043119005811292852033835134012066598327963027024220743596564457591832476780882654898134062708212389414018844424033763300612097826655728558408284784292669929869144196803969269716827862324363989221494146442937125491739577429991614707768151641887072879671890840996021066681354140844533237132145697013410166804811981215378643220329533276047756579367070551164614343646869697679762086066593808299064217755050723059184395813155192719409016971094568113149050140395330586936904720827037099925360433704509688138376747235145643133495314763131644722465686361172439959106267243605441450383102669772211760200997526355698071501173643630928877412191890088456028073116448333398502531276254952996034135060001595488864063983712971842262070995209140065153166350027149386333357220520430074880623411791595635868547535130115185119059095311659669359634700141989160596766533766230733060696288476463683095881421303141125074710897654707066970803038836038386805084776504600008567873128661712108144503961158316071325055655859037230690261974083520972237801058117309899479319224679837301642494739823472953159663347298641183870770827412654646379413244175384919516674296697921469879375329786710880745351704721631625305221139649339334444734228518470809901795497841716120374655064105369320678900130801668583024854024015536669221667754766939180426459241073276577933994355369608046300609783795874361725907450874245209570671891183660675404711549727399606729817963436648237999232872809670425066037903510727202938965762592196990456665168729250870748727882841686128762320272277686032019587738606236894917363154592235382365802185541208025197118138496323059859092694887182546534519594146641857620718633059399303596156573064197469437931477350868551041622605117962404972946908823436514420163642528054614993731238419062414811354009239956161397011338155177421339029526316067995710031281982866856087550564339457779655478033790086369140922145997529494245481017332939543053413650429125156489525076164328384838401858404526984390396523836817046584122239652615880709138362144244348693952045)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38944752137747086576724577092153426,8511596062154764362629769409760302119847489530898301607903293095573023629529420186093669245366362,20716744867737370315180178451591608584906785098636781403953835599848831778843417868104120615906271614973097458083044076642809693375410268,4697656369090224535407524961456345923875225210655198369050048242325789315959101887012093069512560943950835805,26936277996459205673998927826137183,4679299420635788317194386453828653646224967344189415328973596014623722585103379211694199371941572334189654113,4526217096461319905216583184506,100622044936080703285497732216820248740324783496773358831865700706459300731881663668296116632926924971,46299150691058436376474635910365292023892343932406293846506329404792614806753818529789629785796863532239432036526,46299150691058436376474635910365292023892343932406293846506329404792570205263421468543352758989578453642041733295,949721497678330159592752026038872310710685184426066610510012004713614430209573959361297006151910740308146,529502941465026401534760790726021884074171727491978724703484456378405827089226672401557891179621901547675802698625203,8511596062154764362629770293210794457514732870763491536519834845053479818748702779726169150435508,172635677713451532995096359307868804601025770736402028736839184894014626765663213721590301187875978270374160119279188155306193079,1236408824677089095062174101736670154881794789522202276203742249046722394312259231279514031170709746725049,1414231471828594958295829375450061247291603113872605419412186602516968089128559841845795088341938549784725453050265134847892870246615,1039013191181001509110079273640859486566016505814469457472855823872086845984188209529069089022,38332820853848377894513456308203791003076211130882343011374913829778912702860769109909954224542982207124174647552,442312513834686918010986275069060370566783486486033571024049267176863871617231083879031312057036088457467773589411282755940927231513029419685427866487956236971318292873,38332820853848377894456413829764389959948081867011882011822265345507384942743570897218718125177582344614057193893,4679299420635788317198365707579073456730648811077162422644401524582693177649693090892038520161384419509252551,172635677713451532995096377228287899784144136301222805516145005345786001086407782435888186861786493271184332810899720530441646543,3515203827222173470948221895675702713991963322180870175250297231810031602867543148978183504030886533715711423323825516794735921265329794576083183111407268901375]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1121742815312589393349316075138213174364854412757058795315430948960292294185181811975662930032450382544437348718480621496861816352344387932253750072802067558671013784826802493892134052843928850287605818470286317965141984238446006886080598567674374703982280304595658949493044267100682525774402099854047332451175276786930585346791120954421480702582493949909434396027533035539722635335534271217371015993713448887991729577159267150340500849319970648593311038113485690968146804811132885211834700602713260217997322944035388408307208255136953252480264114477142678139722169764054527204716876588263005301850833130843053149700959357742036361006965716592371759802932151455045344273228646051212116630991689494689573744504223986732098451601558397375587998864110711735920874821386998859892341280151056539253658098974361495664113088845098906807761203921345079097929257212811069365966764631329560066981130825075074461375154740873939253505109386663953600553324981308982437621488114277758128314675954058244685997639635360792657218512190900841375866262573244986803889850206547047719582142018325835510093166735073525658940238025681470856217223498648703996976798114670622667854141407986076591945371419085242675878499753300829019596192685983589817412227480764164018644058740745906419918990773343619709723083500116470050205126796634232982636418352233850277347054469210209079050663829268994384241106155316223043907921114519495853733488583522731569677454078570137650644602049850461208337888826629565794732211172129915386389249739929171834720261506227880131773297587735149598629914084406097004636286459330226824168156890475804743784400654876821786113630804547736128994188755004671206558624331568040403930680611999877480804600623101237588380119069504853042582737325609881545009366674168943767696817594663062845499900803796735925826059060605980673645643194777187587998907513736302871820601214752913297756578241780376680473489453476067120709661968577946276301062586019686391997102376629105887490774545737674205548337414516317206993494298460596779309529569814722283995358914510712178627369144282902084957712905700383674709780593382523319242455672871364600358950762201719086439531188456472577529819579182200529059277098333365032334336683541548228273221938554434178167166575212047850738881386516940695750047166769890764219151033903477125010765664199555316191721457693061605963442597570067939380549131130238353906822872494135096740999013939569132509811128408428226347587157034425975746333228773932047456900694905030853113662006482180789346685457813748498780334521176515455345035807348838800786682913369566850715641200917416617243885695944781037258732687492134811908800513126946234218339456354918795498941598791786542229350653655533655513113666335480749740579599054199444286774525928660366809609123390708868734461521635628386268076441932339356004363303848340939992212926295319620013540094842185136049642888342246624674454334603384)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126832664939087098280038973833112730293703186744930353695416841915149409249167500470498224]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 433 s17 12800 (Replay.Compact.unpack 433 12800 4151697332058232498633761887238890004925709786176905257248637718887477859348585474547852136333080473776082417810337920615951340048740375611926611585997655847851268662023561539355016966942156590030508898870107336518504665011266886581328896074559752286653705565940051075729416671446072891656031315213205196770398804462062606746769464661091767112385444012069250254023663225133356521338723523274513173687183225066811102052022813407099815159349192866601552213055028589023862974336854671806424313146494397849780859644999812189218680695878672371954286637268230291619197589596142593956831445647875434415059374774195168544711821166583186197007178138817039649773257386680437463725392874830631867602843718884978083577580037293738447555426735787270971610685017839793833646964368746920060871990288522854296552912607384185754298445205497390955080790926157884451975988065774113365300908467387453687749165489758065640161412301986077490067698032905108306874452779093742550340576757554730607594333061617767823400062559950565436597481567140348656983505174784802209968842064745217811899995377380008354217571528624607836670184996429716560170193990232433822321035665366534891947766253063378819992712224122927689268309623191772822486105640925401963009740729963013401576213941521373686973776845014830893161395859961383320173803153208550437940613340263284838176910250850166030659461930089988710035289206484682690010990021302231344372107510502261504609423306880203973881944935600116534326196392940622938358010087116760923719379298414118321331081473371477825086244940903925213195153092856793105896972370703334253064874942517698426706357175500724484613887694120389989392629806165195806083508202886396887165345518359505162082859727746579188623261266756340343466774755716722159744860729618470854490496086950830036126335844810178137049632413335924928081080529071211091683499198892798895929036554808947645519643094691146322629627136368075111119370211578797089324958146552018488459349652910894767271716570491055577829353689507701825745111448478091414229799304085151748036613058491103926458257726711282031021595101663060231345140842816615671496415040524747108486372701203205797044265651441862565840442558926828174363632374540548013145549531159468559580566709930231367757413516893022415422741082777679423118551038264780668826338545761806717561020483083871962707453040709064346620010899616090001188319983912659851049806039094456553090817)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228279585477479987096852256450762053692300720238021240470896648 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13232
  rw [show get s18 13232 = 62419173374090228279585477479987096852256450762053692300720238021240470896648 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228279585477479987096852256450762053692300720238021240470896648)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b96 : f 96 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228279585477479987096852256450762053692300720238021240470896648 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228279585477479987096852256450762053692300720238021240470896648 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=182 ∨ z.val=193 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
