import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 21441483431939)) (.fork (leaf 21442020302851) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 18143619719177)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 663578176264681548157429039108) (leaf 4227341)))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4374799) (.fork (leaf 44532435656717) (leaf 44532435656713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 31339638366229) (leaf 48933971894293)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4342039) (leaf 48929945346069)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4292893)) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (.fork (leaf 35736342700049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078370853)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 4210983) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 34637770743847) (.fork (leaf 61027123585067) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4325683) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 4227381) (leaf 4243765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 34638441930775)) (.fork (leaf 34638307680279) (leaf 35738356228151))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569)))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 34638576050203) (.fork (leaf 35738222026797) (leaf 35738221977645)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 44535523139655) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 62129856716879) (leaf 62127843434513)) (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4309329))))) (.fork (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 50033618231379) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 47834326425623) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 48934106603545) (leaf 851768033450251791294591041608)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4342105)) (.fork (leaf 67626206978075) (leaf 50033349713947))) (.fork (.fork (leaf 68725718605909) (leaf 861672761804897222335639683100)) (.fork (leaf 4342109) (leaf 52232909938767)))) (.fork (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124802288099427))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4309347) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 61029942616163)) (.fork (leaf 57731273482279) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227497) (leaf 891386950410734484999132217384)) (.fork (leaf 891386950410734484999266435112) (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (leaf 4358505))) (.fork (.fork (leaf 61030076801067) (leaf 68727060930605)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 62129856700463)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 4227441)) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 68727329415253) (leaf 68727329300565))) (.fork (.fork (leaf 68727329169461) (leaf 926053502972490749277473914934)) (.fork (leaf 4325751) (.fork (leaf 4301323) (leaf 137997098901611)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4235779) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 107211310260227) (leaf 80823165411331))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91818818592899)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 970595771292620742025836265480) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))) (.fork (.fork (leaf 4489615) (leaf 4538767)) (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 88520417943569)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 1000319631452557349114944307220)))) (.fork (.fork (.fork (leaf 4473237) (leaf 87421577486363)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 88521357615255) (leaf 88521357615247)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 123705863954577) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072)) (.fork (leaf 4424097) (.fork (leaf 4538785) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 95119098552453)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 100616656707719) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4555175))) (.fork (.fork (leaf 4571559) (leaf 101716168335497)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 131403384938639)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371882249584611865968686) (leaf 4407727)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619585587) (leaf 101717107957911)) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 136905775063223)) (.fork (leaf 4407735) (.fork (leaf 136901614297257) (leaf 140200551866551)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4473287) (leaf 4587975))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4587981)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 122609439694991)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 114912858317001)))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 132506252353743) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132505178579089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (leaf 135804653068487))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 4407767) (leaf 4538839)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 123709890928845)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 140202833862875)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (leaf 140202833862815))) (.fork (.fork (leaf 140202699579599) (leaf 123710025212065)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606166782051) (.fork (leaf 127008828317795) (leaf 127008828055651)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705544192197)))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 128108608643239) (leaf 135805190037703))) (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (leaf 132507057627309))) (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773452495) (leaf 140203773255855))) (.fork (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 138005152948451)) (.fork (leaf 134706483716307) (leaf 138005018599603))) (.fork (.fork (leaf 133605898215603) (leaf 136905641320661)) (.fork (leaf 136905641205973) (leaf 1238016210652010589123188785268)))) (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4588021) (leaf 140204444672243))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 140204310323383) (leaf 140204310192311)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358969591) (leaf 136905775554745)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4588025) (leaf 140204578857083)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889951)) (.fork (leaf 140204578824415) (leaf 140204310388959))) (.fork (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727))))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (leaf 141303956250849))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 118209513185331) (.fork (leaf 138003138699351) (leaf 9664815120)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 42 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204363) (leaf 10200743947)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12214951990)))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9866182672)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 112159850332176)) (.fork (leaf 116557896908816) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1335443)) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13691412556) (.fork (leaf 16107331696) (leaf 16644202616)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 12080021539) (leaf 12215148598)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 95668786282536)))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274838056) (leaf 112161460944936))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 98967723868206)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 100067638165556) (leaf 12080144436)))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 136353669906516)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 136355548954736) (leaf 2236427))) (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2482315) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 3022859)) (.fork (leaf 3285131) (leaf 3481739))) (.fork (.fork (leaf 3530891) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (leaf 19932512272))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33354285072))))) (.fork (.fork (.fork (leaf 33891155984) (leaf 2433171)) (.fork (leaf 2629779) (leaf 3285139))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3596435) (.fork (leaf 4071571) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932577816) (leaf 20737884184)) (.fork (leaf 21543190552) (leaf 24764416024))) (.fork (.fork (leaf 30669996056) (leaf 30938431512)) (.fork (leaf 32280608792) (leaf 33354350616)))) (.fork (.fork (.fork (leaf 33891221528) (leaf 34293874712)) (.fork (leaf 2236451) (leaf 2433059))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 3022883) (.fork (leaf 3481763) (leaf 3530915)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940387) (leaf 3940515))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 20335362088))))) (.fork (.fork (.fork (leaf 20738015272) (leaf 21543321640)) (.fork (leaf 24764547112) (leaf 30670127144))) (.fork (.fork (leaf 30938562600) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34294005800)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (.fork (leaf 21543370798) (leaf 24764596270)) (.fork (leaf 30938611758) (leaf 32280789038)))) (.fork (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 20738129974))) (.fork (.fork (leaf 21543436342) (leaf 24764661814)) (.fork (leaf 25569968182) (leaf 30670241846)))) (.fork (.fork (.fork (leaf 30938677302) (leaf 32280854582)) (.fork (leaf 33354596406) (leaf 33891467318))) (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022915) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3743939))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3793091) (leaf 3940547)))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322391116))) (.fork (.fork (leaf 18859262028) (leaf 19933003852)) (.fork (leaf 20201439308) (.fork (leaf 20738310220) (leaf 21543616588)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩,⟨(endpointC h 37 0 21 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22483140684) (leaf 23020011596)) (.fork (leaf 26912325708) (leaf 28925591628))) (.fork (.fork (leaf 30670422092) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 28522954830) (leaf 30938873934)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 33891663950) (leaf 18859327572)) (.fork (leaf 19933069396) (.fork (leaf 20738375764) (leaf 21543682132)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 38 0 (by decide)),(endpointC h 37 0 42 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 25 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938923092) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (.fork (leaf 20738392150) (leaf 21543698518)) (.fork (leaf 30670504022) (leaf 30938939478)))) (.fork (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19127992432) (leaf 19933298800)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 26912620656)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 25 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 13 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 30670717040)) (.fork (leaf 30939152496) (leaf 31476023408))) (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 19933364344))))) (.fork (.fork (.fork (leaf 20336017528) (leaf 20738670712)) (.fork (leaf 21543977080) (leaf 22886154360))) (.fork (.fork (leaf 24765202552) (leaf 28523298936)) (.fork (leaf 29462823032) (.fork (leaf 30939218040) (leaf 32281395320)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩,⟨(endpointC h 59 0 26 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33355137144) (leaf 34294661240)) (.fork (leaf 46440415236) (leaf 7291573))) (.fork (.fork (leaf 7586683) (leaf 7881631)) (.fork (leaf 46843117578) (leaf 8176315)))) (.fork (.fork (.fork (leaf 67116753595) (leaf 8471527)) (.fork (leaf 8487913) (leaf 47111585806))) (.fork (.fork (leaf 8766475) (leaf 72083415743)) (.fork (leaf 9061423) (.fork (leaf 9094195) (leaf 47380054034)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩,⟨(missingC h 1 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 1 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 2 1 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide))⟩,⟨(missingC h 4 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide) (by decide)),(missingC h 6 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide)),(missingC h 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 76781609667) (leaf 77050077891)) (.fork (leaf 9667705) (leaf 9700477))) (.fork (.fork (leaf 47648522262) (leaf 9962653)) (.fork (leaf 9995425) (.fork (leaf 82016740039) (leaf 10257601))))) (.fork (.fork (.fork (leaf 10290373) (leaf 10306759)) (.fork (leaf 10552549) (leaf 10585321))) (.fork (.fork (leaf 10601707) (leaf 10847497)) (.fork (leaf 10880269) (.fork (leaf 10896655) (leaf 48185458718)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide))⟩⟩,⟨⟨(missingC h 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 2 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),(missingC h 14 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91413127887) (leaf 91681596111)) (.fork (leaf 91815830223) (leaf 11453779))) (.fork (.fork (leaf 11486551) (leaf 11502937)) (.fork (leaf 48453926946) (leaf 96379790035)))) (.fork (.fork (.fork (leaf 96648258259) (leaf 96782492371)) (.fork (leaf 48588161060) (leaf 98930238165))) (.fork (.fork (leaf 99198706389) (leaf 99332940501)) (.fork (leaf 12371395) (.fork (leaf 12404167) (leaf 12420553)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide))⟩,⟨(missingC h 16 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide))⟩,⟨(missingC h 17 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12666343) (leaf 12699115)) (.fork (leaf 12715501) (leaf 48990863402))) (.fork (.fork (leaf 106313114331) (leaf 106581582555)) (.fork (leaf 106715816667) (leaf 13272625)))) (.fork (.fork (.fork (leaf 13305397) (leaf 13321783)) (.fork (leaf 13567573) (leaf 13600345))) (.fork (.fork (leaf 13616731) (leaf 49393565744)) (.fork (leaf 13862521) (.fork (leaf 13911679) (leaf 113964458721)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),(missingC h 20 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 8 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(missingC h 23 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114098692833) (leaf 14157469)) (.fork (leaf 14206627) (leaf 14223013))) (.fork (.fork (leaf 14452417) (leaf 14501575)) (.fork (leaf 14517961) (leaf 14747365)))) (.fork (.fork (.fork (leaf 14796523) (leaf 14812909)) (.fork (leaf 15042313) (leaf 15091471))) (.fork (.fork (leaf 15107857) (leaf 50064736314)) (.fork (leaf 125777060587) (.fork (leaf 126179762923) (leaf 126313997035)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 10 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide) (by decide)),(missingC h 28 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 128327508717)) (.fork (leaf 128730211053) (leaf 128864445165))) (.fork (.fork (leaf 15959929) (leaf 16009087)) (.fork (leaf 16025473) (.fork (leaf 16254877) (leaf 16304035))))) (.fork (.fork (.fork (leaf 16320421) (leaf 50601672770)) (.fork (leaf 135710384883) (leaf 136113087219))) (.fork (.fork (leaf 136247321331) (leaf 16861159)) (.fork (leaf 16910317) (.fork (leaf 16926703) (leaf 17156107)))))) :=
  ⟨⟨⟨⟨(missingC h 29 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide) (by decide)),(missingC h 32 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17205265) (leaf 17221651)) (.fork (leaf 17451055) (leaf 17500213))) (.fork (.fork (leaf 17516599) (leaf 51138609226)) (.fork (leaf 145509475067) (leaf 17795161)))) (.fork (.fork (.fork (leaf 17811547) (leaf 51272843340)) (.fork (leaf 148059923197) (leaf 148328391421))) (.fork (.fork (leaf 148462625533) (leaf 18368671)) (.fork (leaf 18401443) (.fork (leaf 18417829) (leaf 18663619)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),(missingC h 36 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide)),(missingC h 37 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 37 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18696391) (leaf 18712777)) (.fork (leaf 51675545682) (leaf 155442799363))) (.fork (.fork (leaf 18991339) (leaf 19007725)) (.fork (leaf 19269901) (.fork (leaf 19286287) (leaf 19302673))))) (.fork (.fork (.fork (leaf 19564849) (leaf 19581235)) (.fork (leaf 19597621) (leaf 52078248024))) (.fork (.fork (leaf 19876183) (leaf 162825675529)) (.fork (leaf 19892569) (.fork (leaf 162959909641) (leaf 20171131)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide) (by decide))⟩,⟨(missingC h 40 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide) (by decide)),(missingC h 43 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20187517) (leaf 20466079)) (.fork (leaf 20482465) (leaf 20761027))) (.fork (.fork (leaf 20777413) (leaf 21055975)) (.fork (leaf 21072361) (leaf 21350923)))) (.fork (.fork (.fork (leaf 21367309) (leaf 21645871)) (.fork (leaf 21662257) (leaf 53017886822))) (.fork (.fork (leaf 179873407767) (leaf 180007641879)) (.fork (leaf 22252153) (.fork (leaf 22268539) (leaf 53286355050)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),(missingC h 50 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),(missingC h 52 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 184840069915) (leaf 184974304027)) (.fork (leaf 53420589164) (leaf 22874821))) (.fork (.fork (leaf 187390518045) (leaf 23169769)) (.fork (leaf 23464717) (.fork (leaf 53823291506) (leaf 194773394211))))) (.fork (.fork (.fork (leaf 24070999) (leaf 54091759734)) (.fork (leaf 199740056359) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide))⟩,⟨(missingC h 53 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),⟨(missingC h 56 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide)),(missingC h 58 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 21441483431939)) (.fork (leaf 21442020302851) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 18143619719177)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 663578176264681548157429039108) (leaf 4227341)))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4374799) (.fork (leaf 44532435656717) (leaf 44532435656713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 31339638366229) (leaf 48933971894293)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4342039) (leaf 48929945346069)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4292893)) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (.fork (leaf 35736342700049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 4210983) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 34637770743847) (.fork (leaf 61027123585067) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 26941189365801))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4325683) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 34638441930775)) (.fork (leaf 34638307680279) (leaf 35738356228151))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569)))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 34638576050203) (.fork (leaf 35738222026797) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 44535523139655) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 62129856716879) (leaf 62127843434513)) (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4309329))))) (.fork (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 50033618231379) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 47834326425623) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 48934106603545) (leaf 851768033450251791294591041608)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4342105)) (.fork (leaf 67626206978075) (leaf 50033349713947))) (.fork (.fork (leaf 68725718605909) (leaf 861672761804897222335639683100)) (.fork (leaf 4342109) (leaf 52232909938767)))) (.fork (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124802288099427))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4309347) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 61029942616163)) (.fork (leaf 57731273482279) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227497) (leaf 891386950410734484999132217384)) (.fork (leaf 891386950410734484999266435112) (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (leaf 4358505))) (.fork (.fork (leaf 61030076801067) (leaf 68727060930605)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 4227441)) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 68727329415253) (leaf 68727329300565))) (.fork (.fork (leaf 68727329169461) (leaf 926053502972490749277473914934)) (.fork (leaf 4325751) (.fork (leaf 4301323) (leaf 137997098901611)))))) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4235779) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 107211310260227) (leaf 80823165411331))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91818818592899)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 970595771292620742025836265480) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))) (.fork (.fork (leaf 4489615) (leaf 4538767)) (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 88520417943569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 1000319631452557349114944307220)))) (.fork (.fork (.fork (leaf 4473237) (leaf 87421577486363)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 88521357615255) (leaf 88521357615247)))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 123705863954577) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072)) (.fork (leaf 4424097) (.fork (leaf 4538785) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 95119098552453)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 100616656707719) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4555175))) (.fork (.fork (leaf 4571559) (leaf 101716168335497)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 131403384938639)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371882249584611865968686) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619585587) (leaf 101717107957911)) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 136905775063223)) (.fork (leaf 4407735) (.fork (leaf 136901614297257) (leaf 140200551866551)))))) (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4473287) (leaf 4587975))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4587981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 122609439694991)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 114912858317001)))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 132506252353743) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (leaf 135804653068487))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 4407767) (leaf 4538839)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 123709890928845)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 140202833862875)))))) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (leaf 140202833862815))) (.fork (.fork (leaf 140202699579599) (leaf 123710025212065)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606166782051) (.fork (leaf 127008828317795) (leaf 127008828055651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705544192197)))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 128108608643239) (leaf 135805190037703))) (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (leaf 132507057627309))) (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773452495) (leaf 140203773255855))) (.fork (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 138005152948451)) (.fork (leaf 134706483716307) (leaf 138005018599603))) (.fork (.fork (leaf 133605898215603) (leaf 136905641320661)) (.fork (leaf 136905641205973) (leaf 1238016210652010589123188785268)))) (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4588021) (leaf 140204444672243))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 140204310323383) (leaf 140204310192311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358969591) (leaf 136905775554745)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4588025) (leaf 140204578857083)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889951)) (.fork (leaf 140204578824415) (leaf 140204310388959))) (.fork (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727))))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (leaf 141303956250849))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 118209513185331) (.fork (leaf 138003138699351) (leaf 9664815120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204363) (leaf 10200743947)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12214951990)))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9866182672)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 112159850332176)) (.fork (leaf 116557896908816) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1335443)) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 13691412556) (.fork (leaf 16107331696) (leaf 16644202616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 12080021539) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 95668786282536)))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274838056) (leaf 112161460944936))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 98967723868206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 100067638165556) (leaf 12080144436)))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 136353669906516)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 136355548954736) (leaf 2236427))) (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2482315) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 3022859)) (.fork (leaf 3285131) (leaf 3481739))) (.fork (.fork (leaf 3530891) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3940491)))))) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (leaf 19932512272))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33354285072))))) (.fork (.fork (.fork (leaf 33891155984) (leaf 2433171)) (.fork (leaf 2629779) (leaf 3285139))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3596435) (.fork (leaf 4071571) (leaf 4137107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19932577816) (leaf 20737884184)) (.fork (leaf 21543190552) (leaf 24764416024))) (.fork (.fork (leaf 30669996056) (leaf 30938431512)) (.fork (leaf 32280608792) (leaf 33354350616)))) (.fork (.fork (.fork (leaf 33891221528) (leaf 34293874712)) (.fork (leaf 2236451) (leaf 2433059))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 3022883) (.fork (leaf 3481763) (leaf 3530915)))))) (.fork (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940387) (leaf 3940515))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 20335362088))))) (.fork (.fork (.fork (leaf 20738015272) (leaf 21543321640)) (.fork (leaf 24764547112) (leaf 30670127144))) (.fork (.fork (leaf 30938562600) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34294005800)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (.fork (leaf 21543370798) (leaf 24764596270)) (.fork (leaf 30938611758) (leaf 32280789038)))) (.fork (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020)))))) (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 20738129974))) (.fork (.fork (leaf 21543436342) (leaf 24764661814)) (.fork (leaf 25569968182) (leaf 30670241846)))) (.fork (.fork (.fork (leaf 30938677302) (leaf 32280854582)) (.fork (leaf 33354596406) (leaf 33891467318))) (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2531395) (.fork (leaf 2629699) (leaf 2629827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3022915) (leaf 3481795)) (.fork (leaf 3530947) (leaf 3743939))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3793091) (leaf 3940547)))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322391116))) (.fork (.fork (leaf 18859262028) (leaf 19933003852)) (.fork (leaf 20201439308) (.fork (leaf 20738310220) (leaf 21543616588)))))) (.fork (.fork (.fork (.fork (leaf 22483140684) (leaf 23020011596)) (.fork (leaf 26912325708) (leaf 28925591628))) (.fork (.fork (leaf 30670422092) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 28522954830) (leaf 30938873934)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 33891663950) (leaf 18859327572)) (.fork (leaf 19933069396) (.fork (leaf 20738375764) (leaf 21543682132)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938923092) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (.fork (leaf 20738392150) (leaf 21543698518)) (.fork (leaf 30670504022) (leaf 30938939478)))) (.fork (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19127992432) (leaf 19933298800)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 26912620656)))))) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 30670717040)) (.fork (leaf 30939152496) (leaf 31476023408))) (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 19933364344))))) (.fork (.fork (.fork (leaf 20336017528) (leaf 20738670712)) (.fork (leaf 21543977080) (leaf 22886154360))) (.fork (.fork (leaf 24765202552) (leaf 28523298936)) (.fork (leaf 29462823032) (.fork (leaf 30939218040) (leaf 32281395320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33355137144) (leaf 34294661240)) (.fork (leaf 46440415236) (leaf 7291573))) (.fork (.fork (leaf 7586683) (leaf 7881631)) (.fork (leaf 46843117578) (leaf 8176315)))) (.fork (.fork (.fork (leaf 67116753595) (leaf 8471527)) (.fork (leaf 8487913) (leaf 47111585806))) (.fork (.fork (leaf 8766475) (leaf 72083415743)) (.fork (leaf 9061423) (.fork (leaf 9094195) (leaf 47380054034)))))) (.fork (.fork (.fork (.fork (leaf 76781609667) (leaf 77050077891)) (.fork (leaf 9667705) (leaf 9700477))) (.fork (.fork (leaf 47648522262) (leaf 9962653)) (.fork (leaf 9995425) (.fork (leaf 82016740039) (leaf 10257601))))) (.fork (.fork (.fork (leaf 10290373) (leaf 10306759)) (.fork (leaf 10552549) (leaf 10585321))) (.fork (.fork (leaf 10601707) (leaf 10847497)) (.fork (leaf 10880269) (.fork (leaf 10896655) (leaf 48185458718))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91413127887) (leaf 91681596111)) (.fork (leaf 91815830223) (leaf 11453779))) (.fork (.fork (leaf 11486551) (leaf 11502937)) (.fork (leaf 48453926946) (leaf 96379790035)))) (.fork (.fork (.fork (leaf 96648258259) (leaf 96782492371)) (.fork (leaf 48588161060) (leaf 98930238165))) (.fork (.fork (leaf 99198706389) (leaf 99332940501)) (.fork (leaf 12371395) (.fork (leaf 12404167) (leaf 12420553)))))) (.fork (.fork (.fork (.fork (leaf 12666343) (leaf 12699115)) (.fork (leaf 12715501) (leaf 48990863402))) (.fork (.fork (leaf 106313114331) (leaf 106581582555)) (.fork (leaf 106715816667) (leaf 13272625)))) (.fork (.fork (.fork (leaf 13305397) (leaf 13321783)) (.fork (leaf 13567573) (leaf 13600345))) (.fork (.fork (leaf 13616731) (leaf 49393565744)) (.fork (leaf 13862521) (.fork (leaf 13911679) (leaf 113964458721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114098692833) (leaf 14157469)) (.fork (leaf 14206627) (leaf 14223013))) (.fork (.fork (leaf 14452417) (leaf 14501575)) (.fork (leaf 14517961) (leaf 14747365)))) (.fork (.fork (.fork (leaf 14796523) (leaf 14812909)) (.fork (leaf 15042313) (leaf 15091471))) (.fork (.fork (leaf 15107857) (leaf 50064736314)) (.fork (leaf 125777060587) (.fork (leaf 126179762923) (leaf 126313997035)))))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 128327508717)) (.fork (leaf 128730211053) (leaf 128864445165))) (.fork (.fork (leaf 15959929) (leaf 16009087)) (.fork (leaf 16025473) (.fork (leaf 16254877) (leaf 16304035))))) (.fork (.fork (.fork (leaf 16320421) (leaf 50601672770)) (.fork (leaf 135710384883) (leaf 136113087219))) (.fork (.fork (leaf 136247321331) (leaf 16861159)) (.fork (leaf 16910317) (.fork (leaf 16926703) (leaf 17156107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17205265) (leaf 17221651)) (.fork (leaf 17451055) (leaf 17500213))) (.fork (.fork (leaf 17516599) (leaf 51138609226)) (.fork (leaf 145509475067) (leaf 17795161)))) (.fork (.fork (.fork (leaf 17811547) (leaf 51272843340)) (.fork (leaf 148059923197) (leaf 148328391421))) (.fork (.fork (leaf 148462625533) (leaf 18368671)) (.fork (leaf 18401443) (.fork (leaf 18417829) (leaf 18663619)))))) (.fork (.fork (.fork (.fork (leaf 18696391) (leaf 18712777)) (.fork (leaf 51675545682) (leaf 155442799363))) (.fork (.fork (leaf 18991339) (leaf 19007725)) (.fork (leaf 19269901) (.fork (leaf 19286287) (leaf 19302673))))) (.fork (.fork (.fork (leaf 19564849) (leaf 19581235)) (.fork (leaf 19597621) (leaf 52078248024))) (.fork (.fork (leaf 19876183) (leaf 162825675529)) (.fork (leaf 19892569) (.fork (leaf 162959909641) (leaf 20171131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20187517) (leaf 20466079)) (.fork (leaf 20482465) (leaf 20761027))) (.fork (.fork (leaf 20777413) (leaf 21055975)) (.fork (leaf 21072361) (leaf 21350923)))) (.fork (.fork (.fork (leaf 21367309) (leaf 21645871)) (.fork (leaf 21662257) (leaf 53017886822))) (.fork (.fork (leaf 179873407767) (leaf 180007641879)) (.fork (leaf 22252153) (.fork (leaf 22268539) (leaf 53286355050)))))) (.fork (.fork (.fork (.fork (leaf 184840069915) (leaf 184974304027)) (.fork (leaf 53420589164) (leaf 22874821))) (.fork (.fork (leaf 187390518045) (leaf 23169769)) (.fork (leaf 23464717) (.fork (leaf 53823291506) (leaf 194773394211))))) (.fork (.fork (.fork (leaf 24070999) (leaf 54091759734)) (.fork (leaf 199740056359) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348550,29856974738307892275596510602104840,200727545010089187232405967261389066253,186104251976636276724538841696007622673,43974660955555465882030788471492627,788958253076,204715715923834479875035254791665913879,22717804197570936019325552790081561,42512821916204311943080085215842330,180786690887057399296261375476134842396,4536095224758256227553485590557,32886730854116157514563312765433374896712696565793,22717804196366732980586534314741798,43567269502090665129625028923592746,186104251986542214742670987781759832110,196739373710084838569004015051107209266,22717804196366732980586532435136564,3169205089899514502266808700981,139864739894,145237708855,143085244472,14603978718411887365168036513321017,281815159004971260743622292214492958780,319035490701483669729178003869753413694,147387617343,35569088025425112076353,111951056963,29856974738307892383682901658996805,2951377208353343733151826251847,139865002058,149533528139,164839849635700853642928729359142359116,272040336582231908244262989,159520016827088088620920342422063812688,3644632100508856551023087980627,1677031148742581720629928332301936687190103,217629079942496937877180504,34388352219162156208218,212692057929625910616795628322530791516,40648345780556591932503439260586078,3169281252668872079474821173343,25962752021863400093065534578921570,25962752094399687139706233443356771,196739374185455023761037313553412001898,24016036828635119678110564402597997,3169205088866370713557492830460,34401264525765547754731697400451364,24990355211806855621439434022064557,2308641084901010426155525582032168899842501,43242750948432238402841872903016929,563780948451,334986226650931677965757552016664302052,40242836255903469238386607994999271,4199373111202938668743448072680,24528084694810377816516573235425617814918833655183028166846718492117097474936251978217,77965564496825174379175221282473693920521106272677532930588868391473353194,203918009238350762680099951991091948913179083097312708008620106173856859307377124526100971,191982251564500503858442464777077518548965676461750474533482767825558485447352338299851244,1898644362062126628770070862514062972204430508325074455501007150160195636164064286156655792621,1898644362062126628769850006630965674163232596137481590686528714673086183794299085381494215150,129669632496,329669314529127012267078777397937967601,25962722349988821341376621411570164,38332655688352675795925240464584627189800956980586934388671247999162989046043055293876155069961681050738083598838,312389269503778111859021455581239775736,138792767993,2911758290802637286683556647418,571201081400404509841281778567322082121429808851697470453589650886138887244224850557922796086674663248380,148459852285,305741587853746100557093773290724790782,334986307780570092572439247797347947007]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 625153411559417072172685041267220446480904346809889933783607310516244635739872875888313717488973821898656211684831385828201209556178284498231221516085648245657258311981096781611234017010725558511567290497624797328525730412170775026647726517703019825520946597152610427438983274206569056627352934656221688411499971023846492585596304654705693295457387519380215694845872733808974650063321000939879437292555164164926553102328679627115184791874860385100611995053223156675620952138440126246606526360352137628718937451806346056015173320236088813157692413025346377567325207375253579909562957752002487745066159153150856897063693531250012194459717673025074928179244443688509558026949343315628758156093630977645491766790875004788812300967638129309334669616613530522229748092760877048888662114509500600009734639345651297855241489009538195180567696334769315890335423799162397436250620875852466170488034743923383245238955541726956473529822102307682453786312776255500339542105943380304896414553194564559233043615057551704459567954162343178502062672223270907869437463901307633314001616244415811761059607667863869445920135824196591721154369619551767003661506241461254893949567259821021912362322854910897048134689204493681349916624079663996088053503177725120562824785700060673203731920282240102978850905062615286091500324777630805374906669454376080813815971181265728055044865110203365110942203879687302809054132427199181182547936105539837866532092020808567311864925096832863224195602909949711613892602534421764806431740921575507025933432313695083195680540328970317417158637480354196907122240189498167222224009081975068966671548533496038487898550396802826123117726403610893765604573118403949702988453074932072734006311279131402326343853304587588605078640525026496341460709246711834084474579961893597887161631927887312443309743588268808695153062193593684315582034559592417106019812075539646943979839991296496412173049357108378311394357167275093981734983382814060561621226853436522324737774372041930034558360110775896399514380523689695135758562697833131223631616222782909874035554114319929981547616139488584885664155941084192505635867924389776504112713764716573717574334263697468429804614989242016386695450421357790014761879834032709659008062767219108522081589984128457308871609575850428698448512693442081963630429902689639875471461948505535677689665435481515210591371372644915870768200382266426001168226239186146362976016021115615977805147220850974949232789679561024818437805802909005082457407227226051855029948609866513157632203649653326405399324132072989177167889763539996882221329310485043899041921011784494553443282975177642511023532770494489718214589892494240994813227419257498783518674574979980457349759650565043408221357168987045974268018591354711794064034487452477293094220934320183209862188336167627814648040789920820541449578442074464744275422221165692940702950548277501726812493861078566081359271000365762229031386445115717879815047349113328433237559477481036341995124459741943278658049775815430315055486405232410774943731718462657606944281045879566276160481517454651273687304142922371708101797862727469574134170516173419614546119721620573779420189117420718421992644573750362717321826302)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [40891863459700451058728490971697664,4912455596463820795857493037577,44542568424457712653901311507501587,41945152189828673927506035142103575,30830530399281991810323858977591834,2693952182760441666778899550749,4912454387537965143628763894304,273045939099295726529769771225009315485340029041718152476278396059143483460395278511739426,24502874109260193320881697697501732,1481004570367263352856031381048371540398638,207399271893219269175187627728119694793882276152894142030703354012108975786464858154832431,2115495805456955,326455038529,346857443906,355448427076,415049552459,455856722510,473575625296,475723371089,484851290706,492905337427,532638634584,564317885020,571834995293,583647597150,611568292450,612642165347,631971877477,632508813926,651301589608,651838526058,670631301739,671168238188,699624690285,700161626734,759225815667,41864280006663542030578308029223547,272548615862901319297542702235353224847042031907346693015404134985112869895106730349662850,6383830549860999,52284005576271794824,50950777357238407817,42374876924675166859,49617549139278893708,49653582334344368781,138791064206,138790277775,138790802064,41944676733798531495709248820712081,41944914447302065171209562179834514,5120248157181329974775091892883,139867361940,42269195287456958222492404841288341,145237447318,145239020183,145240330904,145236660889,145237971610,145238626971,145238758044,145238889117,269067353208017433392526713239834748764536379835339370736754684243998207484295011507475102,269067353208032812802455026498325478966338838851765258993320887146860753416018996720931487,146312434336,271056646153656579961148242232422032124938204438528761606516540151570845472345145009607330,44218049870799285927118155486925475,2273827090666148,18665034552262857381,23313237554093560486,39816520073415627431,40501150779659653800,2667204841838222078873244329,43708105143708553898,43744138338774028971,48284320920782443180,48320354115847918253,140937826990,140938351279,140940448432,42593713841115384949275560861864625,142011306674,142012093107,142013403828,142014452405,42918232394773811676058716882440886,42918707850803954107855503203832503,143085310648,143087145657,143085048506,143087407803,143087538876,144158724797,144159576766,147385979583,147386438336,147384996545,147386045122,147387486915,147384341189,148457951942,148461097671,148458738376,148459786953,149531693770,149533987531,149532218060,277024524990589399076941142468674612407946137264522822472368310777151305368219530729460429,150605435599,150606222032,279013817936213166235634358202771165566545502851286325085563963781861397424545679018136273,19998262770759307986,1035006093915779827300321910291289676394502711693064723550409121466629149004499,1071199514325998835695753363769633176461599762449587559002790694098558141960916,27276968179891573461,27313001374957048534,36537499319772713688,36573532514838188761,37077997245754839770,42513475589652959781402306807206619,43162037289307330768059620097659612,42269611266746657269405941041074909,135590018323750283076860014856335921886,44542112777886345611356556604084959,44218069680258061298283212308615904,24610590908272808673,24646544938501083874,25187042864483209955,25943819126769259236,25979773156997534437,1782163117026353967805829862,29258793910103511783,29294747940331786984,29835245866313913065,30592101293974098666,30628055324202373867,33871042882779812588,33907076077845287661,34591785949463450351,35204271100739326704,2311737263841194171824935665,34401264526974030852492955592594162,25963197756440607443559670334100211,40242836246231619887554211526120180,2994150963721969948305245756277541237172709186423709493023281065932262875357876981,37159692081219635016118158491751158,1898644362062141456490314871375377674969406166453648785985553823551651136776998406252954489591,1898644362062141456490314844415431007818766371786633698965923149914506714236425925149344240376,2931508511770125558515583161081,2931520601028285667213412930298,37159692081219339868212979138925307,3169281252668908119266956415740,3169281252668872081673844429565,3763492480381300689683561190142,3644650234838872628229737812735,2674044787859293618926168249088,3327698894432680633322242052865,3327718239459457803828834079490,4912455596463784758257938600707,3941850147122770305940413682436,3307908780684068547398021354245,2753282622960706511864854680326,4952064842608042356492755145479,2931567749578026538715247285000,2931509719957967308410813944585,3446541139975180761164048896778,3882383085170482968103345066763,5051104882929962842485103203084,3565412399737351657696087249677,4575714142308998702820923478798,3704068939906147500674023887631,3565412400770423373424914338576,3565412400770423369019350586129,4753999269073820613670764811026,4575714142308998702820921643795,4199315081582879438439014732566,4199373110022220940639400629015,4199373111202938668743985861400,4912455596463820795851050586905,4120096588261364548656664417050,3565412400770423373417397097244,3406956073380423191238185063197,3644650234838908665829292249886,2931567749577900431328611144479,2931567749578026538715785073440,2931567749578026538715784155937,2931567748397308810611199841058,4496476307207549781085215986467,24014927634359034497631122274652965,281816538684205374286563181400411247398,25962722369331634563314672255537959,37321971173552990736608852999279400,40242836246231324739633639013782313,4199373111055364716153771660074,38944762048520955777487549300511532,40891863459700451058748290502497069,69726694506885316142734592112146353509523570571429106602832274865153522538747699136907901063699469103,116933601584033242607104381085009596091044570010416,69726427471833209240353883973970480428277443068298320745117789357464675038526276912230940079470777138,354244615838900883189965544579389297460,303082807254490927556011996220332708661,571203541923962552343289648459759914321398976761350194920110133500273497967560675154778217724065427329850,1481023850745019859579198114395175669470014,108163253709872121097190598311940256327146248868672,269067353208017433392526713241240844091151679050853101490591545401145745830025157247341378,7239232804119049745371730425634590856876680098575943128531986326590283,9927211731502073613466790678647579292478589049003980766180407906030574184376306128582434470505521191623693135,272548616055585688168236125788668736639753953873327781895822286388295394491440860290454355,36997413005813602061590891610772309,305740289611161949215212099532488086359,372203474579307724337596985681841820505,40242836263157024156074383848739674,212690516020761455292052988652118086491,329669314667782341296265610299314705244,273045939099295726529769771225009315485340029353950366650260049564594877511865623461860189,279013817936213166235634358202771165566545503163518539259545617287312791476016023968256863,37240900967143111301280301044536160,25962752094399687139712835882324833,3763633938869511260075741549414,41378651200962255605644567039120231,41378641290188386404914592797889384,69726193848242700470769122038341480017457301872392409179047533441672665810739462232726489784559702900,334986226650931676194744017943636218742,2285681196533458257802316662408620121236773290531538273317657028174114148489864009026906461048,2945653665003042088581688901435088437089145,119642852593410636267825210153010729853,228286847822430308145713682150286170078101434486382746163202841041621674660991259927221118,2177964678688214697675607771651148704387967,116933333969600480352114218839570596634801348809602,1679317275217739804563269728059338550342509913076863878,36997412994932088985341109347816328,34238985495089327422093531833013129,37159860451945310204367207345001355,69726293972641474890513271941871452496197922536527518816762699511113711901054979296930750506601649049,369546073282943220349425811689477051292,30830530399282434370021246505751457,334986145461851586930250754379193521059,303084186616800300898129499820508058532,24014927625896553688260121381278629,265862476172013705378482625205320029094,34401264547527393225536329593557928,303082807254484882779267842521732223914,180786690887019922300633359198328099756,24014927634359181999515117696553902,11240909647793338245559957897831933917141210031,4575714142308980684023291909041,305741587804222453913786439643521487809,334986226650931676047007904981048890307,24015403015424263777570506307539909,2236792333101430591731873965886795045371538049083243587421769287941149792143473614458428953542,93181434962690478668477262918785095484717140808648,29856826164950110480508988338770891,16414829489969283978913743081716961676645405645,5538277101189095128824643044760169450736257522483651680277605561991439088701709342325356198227064181805615684036264563664,571201081400404509343837036423447129112832802391765546367195051325349027859403788407958676617915590087634,36997412993724048717548217946084308,134470283546630348015702813886870229444198434116568,40242836246231619437187652528804826,329669314608361220295993045049566204892,421300393930564190109225904833646635441257364489664951288458908646,6253255340135795108324713616611389703536585459458802193389,419648862350149174853989485774756286644240228949206138308082275318,3451292827078863035416078937683573211297673475119956247687849141081080,763345603949987001347554814791921299038992383402054649,2613538739826831558470321066137852899136507,2942726710230949542260854938296925871276676118432593318911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4627759324597769960187735430340779880641193452910113277704418606657080888468032496471436611884150756439958071947094516681612356966914946942534103990606526995466406717863565903312011916629716143679996350362237303365375680523026836520585799753907354353962347002575653019491851468994502698973402142380201988412842075674951356908624632540181648331878294171820919343834998736021568665628257573962089842370010610142910557918161465391692025609525239917730937181249789609693630110523805095695596159649243228329381071994861786859582007548001429317260504714579123252885582982298653183922600423713080442627102289398289702248296749466160012709776503719347137876841156592735127685489273016717742983349524911457463362558415805272307449384613280700917993548008042896949880329490022486965600103436391387022788918373351381659402209654137784124282999943431831538068069839656561625532806275985718076887644641405058756123776899875453901031558648654157129582477119498818673245396061019871762350492974895418254842575418926750083908346918311876147450422496502932378791487305440641531682457659614583575060691067677747547201482993933873076234409226402092996593630170908530316677660007890857738212607077069689181074362031601689724149176947171860874228823116503335861694021153997086028820259764737449543841693845302562948347340361738996437614771313940488641707711621520199798838023575096470837485265056508974414086179292784122683758947384773919249380848884450869435288116112303250651624295429118641562478232017010276003386514070470068826771413108124468951388688275833112582158431673451569820095166384855149638516924702984729175698888936682115646625902140194461152477306186359511968531805684231589348377926410092214265823979083339933363376481060618124656203143913072639801847963808083054419983905295569485028920720936675460751463809342720708652647152400620934485176783524287355280020904573313475895972179939117936253823194758306192888890889716386406324516028502768408874127476094889274454047140370264233749502271180994435225751366364348260172574302046226330822651528406694705922648999284418425615917169153576883612722180635454478713320835844451381418146667427332769422595485028873308451592847103617204899773679187041420895906910471178619647002741817962296650150558357020996535368583586198372715907490680346538070275094786951826989875072273168125899919318736097277827106399142985032195858190149698885858865461049437707221734149656727523559285281444039417062437761397875828053146258174315234721522910347379831738795697620947627720711067025429925704777632564092962254820341515957526923847865117572522659291364538178990966063377206108240171753711708721755801703025321250376039489312148289162233931056187121474732048882567630662758636859873917499273006733090964062852157959534030830357209403484634883604607463028192659406945394518386136917296522173001110136746140945645183974712242808886018688957759291144089965005016415163371197133589504642279394986132398461424079220206948292486868168926574814809359482223603509260901554281566490047076959547784715159978781583990181687358924114987503161611296026067345411868934355116800527414518054792129135451590651856978710497362416917847610341626666641096721987802039443772122177121100065098727497413278032501340092157952907310384422297137614545554664957830817675018943495772561856410184648177589888531674946976724794367230164969958413538417469330710796259297291481205474416105999431290959661518035773264586444625559212029238080247594276317093933119817594850529674765429553560972279266901673412144853337518318642528523592840934644846710327887148185650225267749139864028794117591259696079749820608894508302816918163073788039583763203285044904844362907954887855968902761063773090839022766280223432872243421580527598102999889489293255213568062098521392979674699971822329890091309969164497644833659411446207822784831643517956357507394427335808585691814710091114043355835485754880048046431835691085432772765981177544600568495570400577864757411573027845954186716193888917985816622534880911363336911587710244701243954464792818765038926623766194396980122236479348435289231846046399445296594767536981396222930307149794610482248442447198395743174794947256680765302566900386264306101867496905438071956146537583869567468389966984068137224896554399262760241438393413)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2931567750906282192812317611077,40242836246230734317731287641003081,28162508941786962231481080904573021631507282318692299721174389294889014367,40242836263157024156074383580238944,25962128096456232452716146101064802,38944762012252443247225932884710499,88431287059663199562113333663126607758584455468132,2814859607507293618933214021940750292456549,446096283949101959950210152,1030085803425866628615685379179,69726427479984835136869765301345707085877620783815488999371095333657478147024180146684953747385324652,19148843016445345784024781799429231,35537218121318102842157424604058736,86177518705,41378651200962698327495732555650163,180791640716103037802978328794078909557,1742442458415038590909604812374814252602487,269408099157023010857464874322448136472502234062623867,362234832558000212017263669949102101629,269415772397458143863466829732639541073837354066744447,10073995642925438214666251114667511501757277184181226583238969582604690987598984512874886810009429651799250051,186104251986539796595883853344057595013,29856945013239396436858044321010822,1229735796255546654078354884759144635826360136936164677965983018456318331171218683561206057669055337305224,200727545634048443732645679314963469450,303083537579696611560004540344373089423,1140866979412088258335061643095230076886187040267735571791553728588497679509590379541987169426,3169205089899388377286107468948,29856974738307892383735677410907288,24014917728420868575359661779752089,80118622591684358653777895241986090470137547131999175663089291261698503690982226305241180335254932874164772639902,354244615769565360657607717522465985696,904041075565377901303083763644125965554756691874288803,1140866979412088258335061643095230076886187040267780173281950789834780750946171705062018094244,24016086405474498940258565040116902,24015403015424706445376282910921896,29856974738307892383735682780533930,24014927634359181999515119844037806,25962752021862366931282223063635120,1377018814961397298710094143134070100016189727008232625,11280538132163766671033091220603819863560642821651993859251,24014917718748576448615305640973492,3644650234838872628229469377718,29856974723800044570455812294874295,196739779833647096794409754901029819577,24014927625896258540359344638301371,22068856289649154070303106226590911,29856974738307892383735677411693761,24015016763624011405781651561878725,252563705030939839788697532302248219846,25963197680277837977869680838186184,40242836263157024156133766066607305,231768110603288752012977886281180542946626754368485558955801165761047297248270804605572298,200732819070525075807874669437497316555,24989711416483701102559725712348366,329669314667782341296247591502758712528,24015403004542750683297541253534930,76562286963456630884604518238094334278464669563892987250384251145191730028819302851912727120912159959,24014927634358739277657348667315416,24014927634359919941346655232824537,1140866979412088258335061643095230076886187040267780233174306391908132828498067155832923067612,180789044280397931634582743388680099038,11280538133259982205459231384879482356524236259778277807327,305741993452420571576293064305409397987,106266036593361150919302106088747426917494918754504456542459110,571203541923962552343289648459759914321398976761350194920110133500273497967560675154778217724065427330280,4199393661761154389335370634474,456864139227518740388127124297004482700394688747048722006638541540258627032302,25962128092829455029901055595910385,2703702151933648721566110946546,1043089252426719880095558135344572480996177105677649877234544058125065653531772158561835128055,8544987155879689257742812244742737764320486672322048045726354768432374772876667217125879631156476,4912455596463262281318677255421,24015403004542750683273349849847038,389921837637195314908875124641421573584737376708788855467227924865232184382722,25802961155332297717590621637549259193467219990775168972726267391056350582040703374596,25962752021862366931282220647486726,1140866979412088258335061643095230076886187040267735620794873589191818927414360255579641976072,2931567749135250637747737105673,40242836246231324739686423089124619,40242836255903469238423998906766604,2814859607994071457883925199271443317232909,22068687851210498055109441380160782,8511490112410475910889105780373956802475191125018341362640769673944854188726777793897694081684753,2177945402286097666895687446139895498151186,2901971893276794588750624522022908462208284,5308422302316066243667432838430,24014927624687332720740317417149728,1897368297116772512667514878095558255654217710739450436043122511054800706094503222,116933333969600480352173641170382078465030152787255,40242836263157024156111775565616440,40242836246231324739686415571916090,329669314529129429085700331937922979132,3644646608061341673967591003453,6794604315927633450776279633827627868682058909323276680563008071144767,329669233478722800228498581110063011137,5051103672675887553964964517188,40242826342710420034693485685019974,319035490701512684686790588708388574536,204715715923834481203200828098753631561,22554891260597162133749832310003019,29208918073457376189238369511019853,354244615838900884223001227105633670478,41378651200962255371417799433360719,34401264547527393171484336630306128,334986145461851586929980538401551291733,230707273426361743767289510727638389864737236706255522767179912329716830410072,170160738040838450110739253868250928474,14055027656546290584364469272475418513985488154299707080954014065186620868855918147667776203420822075687497841992710383531241601240077087457747368046778521101925159149812229706803962510945595075063827413537494382,124973288054790075676879760345791534380006599234929,21073691112354561762692186230837292403037606663417651242250212412858210080900371354870181433516769151672861770207744424515067,4941239180666474133497487047146281164953560544292869486448679120369824820758148995567275479782158790235647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 256180969567273469256691934533142645551993096385776608434339608559706522494650837535086063672288478423279009882757388026330710265083619123208412231352823222259421244661133296262763864840927231124450881147251987064633056108223156483312685889710627865287499227827566022703051993760144671418776468020533592933397945551336317626348193574643617181307207483598841441249137657637737926089552322995385510693377332805157761511472785394236823745079893177182159504462117658222219596921708106101665258435323733555473304590191690810238276675668911294463215339874422904310267845069307517868523954779666958963047664295422293115775580193477343212035100604982902251711106926968699153660186937114059393049493969807595857182742268864972284365721277329648899994935967623967180213931990327861457761212885029981761723607524401926550561652432163309703394941006079590753436647347205408637470412927003566308676450435009893738463031188943694213692214374959225773233952891166508042172849170588986690525004877839852779860168065328500697253210422704024713585770315508928495039164858990134666491520651661969461585166708770376894573038086295333952923599962537406186021808872584325756430000492135103632827363481422525079163935158608527403900345753039916004826075100344347015793388994371861075470369358759368869379010102278871209283896993084086204311766086475697021243949419233944031527401461892715980030223311266086711672463308185728551142799950642816170100394367509192790478610479854716795204511691880895765467179741437134674898124658429774956184674869446708572368719361454991882747123244027191263045379111093915383995672510258241210789580259709588739808863084174409381342015972592439709052044715263968874471614773393896894292918837563872417037654922888413112801719688627691259873244693931352576763781964534300885018050678151395341826833000308099594947067875889848422850158516856530430652187280261869133558244340948444602574331442308156922034289253512613160034449451637148401156994007209911426547480704890907575794561558892715954554543736352020424739684428263327151159609137364363979929764147088777437389102327137562156770882564782321015246145431654248204470688433200283839989396597379066939032976067154821496824009264078840603330228622710581694263214970925005494311563512320268754118402695237277452394409755530481437452172566639216923477486038659241088161307514436634255058495505017490431010860188141764285150548369821551686055819585171816110053825656843124067987716952180410139947468426436838519838075363976078662722394353782904017574206615870219789491106785369367549259146204122007449371278278133165640697825121868171674824184456639926270663438458323516644907198230250169527148747193902263121668446028939611356072622140206951351495779274253197405410441033082774513411550180768604834118804350026416847550684443231638970079020914060139198326073565135301819855256127977846307140489961825684338155798491885754416168415873841664936560902224193372460796137635246347410798181147652328026563956141383322131233474249912117850325074277133733967703925836262755470287485505619743024810201147445171345465101990929467757732724320876957786406038628536608776941587863239259942096433459582362704322821158318371180495683729213964088881029445254933493696398555057492216809)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [334986226591506929155026502343768938183,25962128094038380849515685307487944,25962128094038233131441306458691274,9913353851760318752917002620937412070292987622624641472978120095466718595185266852834649196041950,1005799587227802531683960924766967008064160680210863839,23059444264832962988433279576468724973077370593,108524258173145935311373692187889221404084943296241,10397712944839732758694814219043663098028578043409517876980,2814859606452519187860498522441508917974773,4536115777825355249546074101496,54455112777958980425465,231768110603288752012977889572189657589038838678423924070502175726519028515430531302790908,21905774902143333542426947486848765,32291636405231357677767748917237502,23853123972658047252902510973785855,36835133924361464179372770690438912,3169277632975053047279622985473,3644646608061449760358647895811,24016086405474351366305971874010884,3169281252668745956693143197445,2931508511770089520916028692230,3644646608061449813135206029063,1140866979412088258335061643095230076886187040267780173281950789834780750946135676264999130888,1140866979412088258335061643095230076886187040267244933614461543678374854067810672876504323849,5189555874714732338171133433610,5437269626206829298261298419467,5397713584015876623325587445516,40891863459698680045194426265114381,22068687852418981315028874801878799,8511526791990336320418672522136927134506545505836851684471762510054735213204018806740989996275472,2693952182761000181303219722001,2931508511032147689380639905554,4912447133983047440458673821459,13247584645229733836846057142770467518093039380,19472222525010833725941464854566678,69726293980795089837156002274800687407774868227348425429930693740217603214071502152997590762799601431,38944752137747086576750978258147096,16414829489969284127477428128339126327112668953,14274088619335996136739946431877354068587583261,13471261792859105785240637401434445707944924958,1211817838318124220393895346514597081587906999624663118936794150071249412299613099295012451283641657562911,150108592506877043637393074367439971410402226699789750208154692921749408922814795904681256334015960864,1043089252426719880095558040950202143900122719530973782997497961315801921807024718415598294818,384494083454196118248395234719139327904115346177586954027878350614861256431397,330041766593454182076880678,41945072953197184699051416328705831,1039001253966133303503396986482936824964985034533867039169552779893008330203065016492994172712,10073995642925438214667247218193875100316708793823710119304353976705276300380929651155070994361188376444507945,9780049302123488751433425800317216266436271176644834516626520602708558173906175059013819905197770728993298218,107872386159347065404812297706829627713147262336835170689193771,82523071483275988479720003119933104479176212202429021316262445638770833739820404456115978475014357089573201352492,135576196909,1617137464480142768478978712516671096788791,37159692092102476203906832300873528,2204199757480123284848324258443984179447476154647672782638126324250605390393707675849385416507,9913353851760318752917002620937412070292987622624641562230104209449814471692612833377335350761285,312388539099347892855984982154292172614,24989711405600417246976269611571017,388070205934956382462777166,25962128096456084878763556424652623,169496691999937331695806871988367791953,1211817838318124220393895346514597412939136449556914143535289398907066361186550623225182727247013594896213,5279133646005376947520297604952,40242836246231324613532849448195930,25962752021863399894898354881599323,1005799587227802531683717535851723188019073313195431775,122778269925268863730902738883275895556554373732192,1039013190695334286055414109106786875443497048207872840167029467583019745182851307010510657377,99063207778,303084186547469613035870263197219166052,2204199757480182570398013764336041047791800602856493656870275132219393592676719727371761063781,126048834534266400664125820619445470589244774034492694069548656692291811868623791751937290861489002352,145734091134719382992884901170689109957758652815854907206586923601639462187715620807045226765387667385,135618056532604915793123354305378025923623630042985722927988738848409734445039547812650798386369370045,1039013189845401813462843420655832226696275331850721634982445073416625232091973403302915315646,10385623761770341198625959405950912,126048834534264908572821913467705568001159846446986945146346775167238611955592710240000655037449738186,1039013189845401802605015744334289068075828082325909729912145119106760534732527201344303503307,1032592053072090058800915801098639285416275855813471612937363664631031459471772283061855722493631363389391,76562286963456630884604518238094334278464669563892983230674869209715695310206508719545559378689103824,1039013189845401809845003253558886348134555376226033283050454706350974808049364467588335245265,1039013189845401820701836754855863457341522693916081833181386381677434400967104172981160613842,1039013189845401820699848768817026827482629094828172651988984214087030170847681277364355045331,1039013189845401820701174187206571563217928957353303238737951075216106043857808570655675881428,1039013190695408394803544232869701898696782546730390411680386471841514430111262727738415486933,8511596058176178471365952381802798083633127818924009830015142489134940472657422979753021540505558,126832664776050025615764209328446472958227588600678937261200659384232984945226117107783639,1030352308396641478108173491089210259306260128678228070673059753012947375047451315607971399442544671692760,8511596051213531715174972684853739985727043417078968851600782492869277263210772818612387273873369,8511596055192239052905423498615145587444287840821430739003389492320614376656482941919470458869722,1039013189845401802605015744334289068075816106781493440493633358113241257509464140633046357979,8440646110385587369989714867048440174542240620393295275389568041916553072240402746636852060091553362940631004,1039013190452515497725638593112712291999518235191268682566720223716249676610887640565388777437,1039013190452559961887905722531754943257761571347884338240831829692840828323146679207170512862,1039013189845401802606893113720176696418218019129600338429806829330548076821886613252506490847,1039013189966833451469882230059706133918606220132568642225302057890863436970556434750690662368,125775428271078875213708198696937043060781248286571416518177912023532603121213892548542423710858057697,8367254154674338974356194746656013623769875392501390342248483857244182522945863716962932057508702363523848162,1021393329427950632620657133546590244750289871553497450887068785292981932153078130177385469131996765722595,1110983392654980002994553319449440211333299195175502358660229809698696879249828887179031182065792807180260,8367254154674071975976704632917950850318654740672274366546459255827167498159464929377318124881344123260475365,40888108580341509613076740267429549952079391111181527638425091309713058580830985499870204276007714291636234196966,566472684232656322357826619062923291324689608356103147469904171675872691780206187703305128534749219579020443245451239,69149497586994179975320632209829503335533399241841028214224224835079090087572140123920336226727771157978157258728,1110983392654980002994553319449440874184034509092936955064964866583576666031500162916279023039159593965545,8477342088241495263770360651222742575463201163504105932869880816780864185110232700933484570494848579921876970,1110983392654980002994249762597359256240495779549478111746125836400488296303530407385524368927372766975979,566472684232656323178112390451425291404452787953528957980924042777151000838931010157281947600945835805026102194313196,1030352308396698516110460960471884746975610105050389423272591493533574034961035027372858602304672842749933,1030352308396678145750697615606498934032893347385045666982368457858556606025928844528920808003334104520686,1021393329428019894330590179024301300129341276490001945125232350227843174369289911129098921735448590129135,68544546035092185178299124291166169151368908745863355353469608113177383097780761689709011387783113049654832502768,16554938541577748472847472753216512326513786765247722587501516506650531259886831110179838272575473,68035303358445151361010,40242766921589124758391021220960244,1021393329427950632620657118720679031037243940611017373204532581927741396399293439644538768056258079594485,1878274002845172221564238982299424971260459203951729608209253360801906805626775192613066741757,38944762048520955777494148786427902,103855629206687504108333516932805915739298648659098394993727487]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 501386295751628340481981164231317262126459144897388580867314026189596973061418909663803494693077196449818817355766921003252565736050003508399734332008140554446603316199836230324197109082916267699788641050894610249549343637901876454752148191012228125923810533794272013529617427367144027403367201508991255566215401773103350733714674782975703127469071167822962252372884459283060852963879926436572401303511591221724995175635886252908842239115279604727866190552798722507982847077761821798359183382125940084243673984028118871238828115290358343429578212878180402022458584308157686079881105797705046705930916180928112922060556338487872265419126114269829113511376387320024362122238475069672349707370869379827913058492190361660959652262374070241784653755486799825793843560447074086514174064348774466095506319633189653676210960054926669140787362259341181186235032341133642785931783724314299594501089166674241459515720213161120809027601568997583014411390764640046181784096708735395010789294578105240500116448038742021352772624776618734533217691455171804953900326636205153163107749793219698735483337580568968053349570532223374585854871393413172929804142282016922057632011296136054848693943446379286204375891709921916493810787879045664111921500895160806636293773323577779479073128358744023571496194378840739438180036182360559748528994738288453011533898626240604521068507625552698660944294650890469701937888055203194648570019602533824368704815855402124850722399932302410155863126258097553512402411570229490981418392660736484056483012146484392292844509145464400846265065491326082299057834717557209957485014933055144422395755703939747192984329240848479698365930092262918110326959362018521052711085964118127176575590554640261521196562437352014110888599252995293645744086351096714725466548478963877279045986155990028865175996453150950349403260178869446484533710917555171818705119129635391030603129218819491720935612109031111649538881327130223408288542856613819271612748118509622905086543738576476561966243612547544202642567976402880009448598283374865342342160503171144760465066972468359324900233523134435567714443670982223842338326694791084866510808703916628508723197645047369116216581641833280187557680357771949446394270002880402208435000530359788062504533027604109459092580690069660216928554315284033112685901921448547681456474542845024122171829660966034756364123084661177180425428524665343260935409997955230375735302342790584436085849080679471630128043614311846425595454663280885147202381151413892198692068521511716058690742186227288467652868996985567898114721729403865211132905338855312808824041700847222083786928441397636493425835812589365674450525950895355301783646989319584620420084166786569611309844686524208337087876167800015808819875940437654623730636654003835449073244106092750711079362430582257251617105944995388141255327311055653293276817084610642128768110430361086731458614199020613958503712507340093495751235773847979439948946037220867366200067732030952295631998354200940837039495446149401202310567910511754167774644474393977768822399291283207536653769591221051147144255351652073142450302135325040767239954114092963458376506073224008287392053066611311890417702931111519858235678683527192051126881536061037203597475752080752158482478926093215198317969205980498733389031780108502579315146661305552750984)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [168450240889361261936841997547433856839593817643019,34401264526974473574346326309705741,41378651200961074887916458428045349,1229689590450466052846632186879380628629098989338714908006137597726138149824805496928082595124760421701670,40242826342711010330506043954993191,329669233399483760924227053562556225585,23728934877907250036687133182407866278515841077,886073739766463936135585282934099888884527057478981699,7847263242607742227210763747446380634049648053007063193673,1481004569150229626816968326747570483337290,143546840409936371068512398943571488592405483384997614096214094031020505910687396368265650425020127319,1110983119115099470177266518469656788366324777312139042231199272013009635268606695800740413104056113928281,1287202231928277182200142455520274339261030427176409180,1110983392654980002994553319449440211333294256251276200099671118521407057821667544840406023645836456597597,36997412993723310739679069849524319,44708509836058371932858697249246243250472089305280106258393171496716552256820256680010808372675420883619835630849568765220978,124681802908685379958576308436809610849112076287764407013860199998554946562021799232659597332911855731,4565831178013690097371721865335,36835133924361464179372773106358393,180786690877116401986188154424785016954,265863855068840694855697824928510777467,25962722369331634455210688206870691,92604071785878580341249601290650112449529669452921874860316842,3179184781838601199931174557886,10142324025361441522929803233073345,37403298907765752996075084736895357,1032592053138819282317577266189357200749200408067495942523501790354328516931320399774172535466552755067292,15386820631307650839054245742996889364565681840678936371541537551059076281457171022318198600079832,3179077174009660196687355943385,15386820631308500771537695257655038513840432729583928103936728127372754847350543309386030881282527,13070501880338518999573702751218117539862747442581048760806,37403289010288591981384972644391401,69296079661575163436178269992251611215539392818212770941314567887701329039325476067998598256371129827625636305402,81320617685375822464446493098837439949124350734379909873998446228710406352609961698494210011896940015321864051195,1649454747563457804013312919241543075898729359478020128843951136571251717915375660118516120366942231107659685380406725494818081059965390777588223]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 113713650771915727984566163009753414909559522397076137480111556552606653593360119713703960107620925280336335056751724289133706760190199538821641723768865770039462267347760007133280369554419093809727157608879114153781249133522927932068215336348883282556890288498123808141601791531264533469334789347251020585655839435532218035668667246746367218278740866893692339530904632975067929763982479565185902662759833633577873312392598465965537631533732258330334288098785977492150210866239802769884323636652001784788561097514064929026627338293334570497769866105364335454180234921633258443723371381774236383765482654296650078776620905311910711619686868622946706970799623165214343790778659233769719417856003350649620576711874964172313722282224627481128071654828260549506460004113085073750184805780715310412508817404454667569543067264200843261973210084909722063695012997916450044642231338090921696932232074443318076573107460943514939640189219480104738336253300190276314252659681120855572928229539148156232390048809873717952793927290831075812881758897245448917336552021761743256028611263972862489521677551033573920872441233491948902218714596870009822297358999536049141555171268633452558675210523480054773377246241430237528517184429060925932153455058297249408436055128645805143128152342855670491048914585475937602071013522236472841019694984584007200946412385637660659470723491832394128005661324664726887230845970121376182277333142117412590214805091054886360993823126449777749430673162872645808273331717488242732907442871905197249390119565681681791087097701889291793464236543984169716110205109840847268527320130902432220062512513933422310147264365744619455149925948556262751372308313712020707917508485177956196936892274004100127525038470837276369429672172949418771513586719997670142431516319066204533358325850153394849007564604782805679528692657676988216944635258842635246210490649233419338487058950402084688761722378708818990226519379989300760960783618555209452143086462924767223574055949805974733443765648624925980938991095922721156958417604940001929328563808463968212236366024843188967005853251353538469838655024897246962905766210770842648824992181588323909606716439156312987169769933017937252328320856669160737550674628393137345530617747366584947784649618621889311489857738983333821304587029734799242050152852573855158121126167421512216253859754514533253997908910597816032342539958896379074086793557900165899436107314248868041063527962652505790001837128184051077176586742932573466886506573112921752722484674472630046598010947031340604222095691272623722554496950462005738946778805263851356446673335679020404809604738451324123169887379310013483190680108780380229102607752015843807279936174944586377990277955840666773009026703181842340267246008482572989724187019414121070651875330456174958212065511720431453780054071693484336694216882200835626322380950065765116243078386973571469298978027357595810004333380564205429146534954764956789627565547457809)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [13470951455340473889361958803792467935336372774,38944762048520955777487551448226422,960866084763298995719095220484887620528316991672523485,886073374391272400075502241402311030469380196482161377,34753566459996380427636555832741417969961038425321494710164200,138253991913213185178547718289151761133,20690444829461180379040253386300142,571203541823825934336344291130502105523813992769819599378567738205059895469265856778979610999391801940719,4679299417081505889435421382739823909940922400937902368695197472169084766819097059887509373237467917299325680,69726994888208894274114663823888817963057235654258062918468869782336398292266828006711070377751190257,563979546506720717335901170555640845667175163185984455863943084772895251937584412843990963511886480769894896021641970,68845159485683681315417623358842876668354576220907279168132162935655532134916868447499049328789812497754718575347,563979546506727437116940385164025499087142425298224162138727146444803061011329955822092753794566604208253005098752756,571203542291081249075293473999905092838820433515620094742586083178657907547032634734945457553369102129909,1486468370563103889895195782924636499581688,30173966162842065496535425729964033447499849635825433932269977968148511858142988049147,571203542124207261893972336759325466103141639019568583194409952958015130044062001614220286518524616219389,8511596051213531655887611424697131354061811376575516571811085041089079848264043079865205793069824,17971703118293585849656297117527537207591327932187401262053686968690772102476491496194,446097317110909466358946565,136925088326930760595301629074065332999,571203541823825934336344291130500338636309294384764056389066472656014621974913264526210630671535093947145,11062476417750070973776519648463645244236798732,82523071487760126339194430936061566796018054400965276084974883342938141380490966313552985980615641472163811269390,131243588474137588948081527177388002354666031792830830544156428016170195983108112238024850305351523088,28234065018676680795455888254737169,26505038244037629411324948559545402427540708038050593918657091619359136533,2357306247030429951114795391768,2357312293725581489278889859867,186104251976636276281600811144864602917,204720584246881338859006714030102190886,42144900574278903141192401032284055935124208751594498519288546164212948197390932442908933492843836304634272508811207445158700,335650759459724700577687205733724789552,1782784784843392458291260726066,2941563158437869562961677032245,140912771720077915987149649561845799738,69726994851541251750042026820602889796280999758480814942658594389332700976580632733672185029046934335,4697656369089657163851109684069052823271410142309095980255864772922444215512740973783792688417518823021845315,573444380992389790509168573653333360840495561292157627032334721033325632349349854236544463658811727649605,1039013190634625883173912363662560607355566889792710765910921077322745752974396784367588449097,38483200975584658903875214837287623179814864077072365914493444934945878177879908637367922041718837555736806005580,68544546035087536803253639683816636230629834779700712750606060324451982303264899639675724440696453930096741423957,18824324472458768444223765541559130,8511596051213531655887611424643198296691051527337845301883585320937765697532036866264091783699292,153389468594052557627478200353374572424427479520482836654157337049708784074142455096768695988891261792,573444380992454978147149053938437919856767589270077874407597687522380043304810218163838655260840559745891,7798468738747235598526523408025169718755984796750214753080743880143653477678882248919740987796130501151005542,4697656369089657163851109259065749489044694196251244842357215425100832665347085886404879407693682196621663097,1075147476780135128662683915109467186972023771579529595963812510346487341018819991686199148832266796505978,4697656369090224535407525872223191430462124671458773999139440460723806028053720937905416993534290056490097532,1463489348713906075744724183242669678319936403519612374441209196990210199578793309220919964457342914521277082697576156191877553224676123183520646,38483200975584932310215812713778125259433405298073774743387778184977039209647488390613950252506175502502535994254,30659633385898497764265291206669913174160451345588468812582931070583237929444290173840,5457581767096969268162317907070297806056954135987185353425631741341181767253902957649860868263455001802301908937984809873,17201286002218911280770969779346322,980096300378603354955434094892941664885652,1140866979412088258335061643095230076886187040267735620794873589191818927414360224793047964567,4697656369089657163851108955382931898261950371450259583411821766275187762096704466037835389289924002219924377,573444380992389790509168573653333360840495561292157603084899419496799096002766581048610484247741925006234,4697656369089657163851109623316166781368894993650352371767010420552114987623732898950193873828410406629120924,44495469987482117451114982464097971623413678775575040326757760585084736224623018190811450011815539246025119210402,5336291309608557018512922190438901936779108584080534136580121310224782738521705163840547976930140486818711405627439160231,9345982295343827012280824980236124789851644233873290205551604442659380643706442360981036262857640,17201266187924727652883608269265835,20122250090754181502035651380157357,2783106833409340887774589131695,2572473293030912058549782316014395894248278699330078307191251785559347407916113060932762892155082694597528976595479534512,38332820804573445952815419562155842017268277705328931620571102671605597454631448609301289723820349996160658807740,8511596051213531566940288977586491103739482630551244330026059093610148525592242720674422443842493,38483200975584932310215812713778125259433405298060609501652073652260584582865788937347397991848422473738435533758,1140866979412088258335061643095230076886187040267646368810759606095931536636535814892982213569,8511596051213531655887611424643208169718395454574098231698680665040795593947230667743271875353539,1131141095334580236413357615428965402121455450659319811706902320622883937804380052634756168421290090273733,573444380992454975660411277208093840674583112744290651117402933024412213441701265898887722668397011508168,2297891166231496493352251136969,173312929573657126721945412216867062367814244204718831075760528828383227332461501049294820391096882773329210463881653533813087198,1039013189845401807130684450293093421812223571638356694287739774988251457758133579383776058338,16714508108865358656111707921325028,134831242885678234715287371766528706132179909975018,44867007741490110965006787789560811,1211817838318193479617090719041530540092542368414389893460674040739587989961828672189374680695023830408172,147926982216576352492320644414249293059242299619401717390402684558565395204843052329827991086247812078,1039013189845401802605015744334288464811948562934337033297408437169343416139954630577132510192,20122250090760527272233927831231473,5709606073129982281463646862395991272282233846,170160332283670170573570779131881921528,573444380992369419153301613500547251355419200443106921997957284362745862656975399138226880161153181391866,108163253709872121097180694791625973284947055877116,561516920770809630640530579688378094002227415047773561223317746985017455133491227573808338870773753918177634544622591]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5610046082957767808413510030292602343214424378797385659175458567742896013699485945572444233244578080198406124757863150405509909681970704258437694813627027964680567925198884961970362191257586279380417345539134706488407503848726120746376154339188641059683490455346610407872890313625323878024455029230583515997170327642332097711755020192850642729685501235676439497522746322596587196993825610158737427843983559676500975362554318397337472130975995977194710105296334292922869532766285774967376379310165926841261322580762395212006645864641224433939247516997524116118851169545779149816440946712823335963785443890432386885441408139816964801593578207563949479585988033656294411541183434109609030824403730422873833245399740798999184004678289497641844781525614521319094099520982071966609597643348758655703965391392397568532629103919085170642559099177038596179173778372527379209196598849770546050931419440424255539463075513910030180796174825217200840019539998886085313301674614821861435651825757728440407020008820849766637685604337542393420241909465594555421927085301989726117113308074605140265646010075068811235016208465813353036970610841126580514184868640784930274375434431298677146455333967357881516256007213123515274877326090078217536933289708933291445176049587214739212931292719683151541785823520472779382571396932779104436360377623053965412263483644809587691996912864445984785830533896838967526636484173723579618665565905810914287705463760849399506327010202921623729929836573554774267872638902136395255526927239568310478121339524013867113019427044216638500277629114199947141789432760737489250395047082912333890196389588396856477394187272101514336872567505947488125138715190028427682353878617827072492342319559235527780001705685173337634679335009037964582657390620480299523705416377818491956752926058069597858168917648274389706093753903055061681875020207400856857945605287680572949220327242105115853286902751328727943688300594000779149379419517763864664788551527078807255926380825971673325091762819088679984563440688104273633141045742864909561140394640216339068660947732624742472861659396173949687468116508153450323486915162670967745098495207284640217688205930991735974520284711461163776708361764146693863331117470048729953846585410436613651416368101800074180146849826099110841337988938392826354167230403036572811797356959382244237196090199728401633690574821363027735913536356940419626447168607633417670242682437863300898218962613189437879421715061559337870489315660022284563932670734041519092323758151234184211392798041249166110270648075038739865344558664020714651482336085919328462278178044246108603078423633383878235565844481192145053582240577387507812237125225298539911422518928774472586694154470344592587700231912124556652302547486845923673550416426592123314597535649358577461491388593503292512560957068604272166014551956892699099047299439517488319775737466874513833450537210109259519325323590487614602431379854005276013521911344790341646934322235018256236796164662203126577186872790760517013764871966689705355678141422569167036694676325977713896895157003103930917265124177395121278608383430524265610535144526965614058335867146553296621974484827767348037408600452356599775891236)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8511596051213531663298305135831428219972824289631173252177831912546315087553861646377566836202522,140908309877202263239162749585537899547,7258416750035660559376935191198628066203885621645651582003,1307903929471516117409074189544799086092407448548342393347037106038879401739947641428810767421,70352098173285258839485746559302294619311568008916245520276823208228081182325056998820623779523916582334224243789,571203541823825924885502749123884253854154365965225878349609021049477729182445540807481813246355370515636,225985960004859883121437423467369733302,6794696453536731724640707978253142605519208626414625693091379973659834,314018860632946873936388927414592231416237691690219088132682223909720182436035335781508739132194802964206941657734333,117294695086869232311560892440361669062061644160196,47371563053654512606405,41378651200962698039232371055107274,16714428880702844391774112766696652,374185711217059796835608598939416287567328162147835109,272548615862901319297610107039941138446996754711492878927010912543155843517286531947666663,38332820804573445952815419562580867543639921180566572199444456246417430523569795674385009866774918141325590240523,563979546506700557172430985376752593542560015575770488119785884597937868686613683561079896286196488738934494498757903,25962128094038233149460105430834448,766335836255271984840568189924797828217555644217597206,9456506986074095400561946123639202344956632350,4697656369089957557399391200412368806083138898006153554858086453511846687594481510893600647188490018128764191,616653585807895636866553899148732839737697616410025259,9266307852980881333367359897391564470979699226430570872083705831942166411800085964924076645924489014525664557,170160738040829984087686595748960673072,487098276598393030220158592224353774706763151546809310796081896763,108163253709872121097180705671958349816611776011581,169496124042937528070308565444673871176,20690444829460147361356697590668618,170160332283670170573570653771986640203,8511596058176178471358713057144313739194729828632817313272532541094010616755504840851715065486669,8511596058176178471358713057144313739194729804685382011665220627829326630652772070848820337024335,2371579411557517847371606141781045801990449471446767717620798021259763122092219745,64482631404604398783014580887562263149635302671236708530494844,69726994908579254037452113992862086610643908721705250238370745666394320348128344641963240733469154690,69726994908579254037370577364126218151483226878759682699599695245309897144485830345756379594583285123,1747827161026359502094195381435814470262152,1121691651504742548364223573884229615885706,14767376979867085314798589668498831,314022468122810099937404789880895385349312376903945583577635243823890550942416806547225551985579665757272985863036307,11062476439684767318315009493172034025007127957,20122190606767415188096556566322583,5538381737366144334424472997395657933603927185070535762044301583887432033140384784447723854698198847091844775667732422043,7798466497908801239476711164576625567032322099575024994587290349265582399187502900868986542063524405661769117,314022468086114122081597040866400451996277133967211438723153997959331559223006405051580351574354124339821686995131807,4679299420362582233545186951016914295317674311512797003393954542373325135941628726553801637542552338771844551,134831242885678234715287371766528832235170915524040,48212383706482122600073030896266827188018997224307391591456209,4679299420635988574143063441563477072934300506563277657358620159456666882012491715653547072111020501840797144,75275095923883847416844599517807378376945230716377,2582563900555324967578702905363243763853525036546702364845096843226549026557587836472764088574204117149778953648707050974,8511596054197592580080419919901255754020163122794944873178544196348213582570517574757189307964911,204715716112049727158698142856815058416,5013511306762054370903265910203756341117521611719149662708509975891464948954118473710805862972572385154210397118454144511]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1524738044266014217204389693161422467990826933394330525690451294989073301629057247386160418467991711096713174776599191491787478773761775467364765221310094148238392298954839811617465657382301388621754565707917034019106205505978973061840477259943695329067279915465407053229035793650977997555161798679092794840040278365202918146902051784325549576140778011538805984139743329390810617838195938473877464392734848436071627666152886135627083699260296021922433635533672916256221426282838004616467853081226760529111959627082804060021857840143982102082163354296200342221597914333540884860605687774030373556834867700431975165550759010918602385021079229996484247121874745164523382994567303195908067967828158060509301068224961339518102753981688542479590869050363641759690006806803432167851698959454179015931748062384907334964340734185630908908258143942934897542935888245821042673843436869161305064661854372436236033072701431512369646706441454653987577925350934262295593066247284763611598888383896613386989065450341169586512359154811976443546925768784938619505729919880309065765295636438630221700587295748515483080993535720554856988356941909830754759053947458212923289721797114261329726005911966256194284559326141574310264087196232623043649728576967650916354782748852516020557329360036868961264669221651329594037765708936784794456936546035435830195237537486615566026789483460997901152570424246248510686319016140467077541312022388702248714105716175206407783045153819416694356192590641265769525707664545965917940819586595762256923356070155439908521597687437513339050330450284655609927510596068522747751451192241944874397118163760519824812241904539963979369705406694527336107958214065133698684140590625742301871968459474638592229468867707630761674240718342998140969298576521411398258593083493144178450530622342304267168281357479373462923201312480452449809732164007886147252124701978130702470914053350146471699587011070206665260942711271133495957173216160381766356928841809975598832144580853134310288643765545204493789674405872590175996864057825965829919035891597995832013254264296606030260353427052960521300280221197175550840094865586029154845841637042341578312792005507285528616476037413538112108820707288612728420306664922338659145309908844784366811461029995447835813373015152906673482923736527686915785534390106075276009167955812496135924991074897758346016030987335312477107623050031926144251299680995309993242195743631409116716823226327386004860879096959748705996401893149002150996256480142383151629257822396495056138513786914263403052660160835303605927722529977729880916244462743748808973145787191584518648931393861054937777012109871739947817929899386280299478791091646882574765537039256615040632645086143277499652221375158524749578941306033311906988583582337895415869648499330911688287877487495580437157167892787887468582310697825632225983937522875375728527703414468862362672221073497459899890255749577871904046410736699897647440163640816582671324875820557782801383424598346850598)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4697656369089957557399391200323425102912028242028888081054500390372384019780360230690236656366680481707695618,804561778018632480734629019086065703691210905839176192939639818477149102981175250750770871366489880502091970820567126477369542466495024830887635141911486031,10714348990230660033815135760750994113269001818508020886298927972670500059053651204707601304624746,164838876080039878362532182915415842429,20121952922279871530287079330160267,75909575574670925880587358516319549737849195053297860843992224585601992814124302908213784055030428604611573161657,1039000258894701657423796273053625482876435736317082203830631631769450321838709225389486612207,8807605888943698430510437983594628644235601065918546628496048167157304674254550624141701006123114858954202872,87699287088873276147512573420050099049219423248127,26527856818938705348034426008412288897354174341717884778951786410078460040272965632575854303665812929009288546168330698989318,315254382391991765485287937751768393309748132207423250830677723837472204621119004509857704995019413659965995587051288,4697656369089657163851109805441379046475536284342869896431016980506023071139786893999898667147393356261334810,4842033775795345597368966636950067591351581260399423312954584811280426880446958501837200452242440497493405882146718064525,1889953984792178937332434774716721430731188114488977719717476188340378419442327471,324943386143256339526832739860986659425058619676292405797211820847941003865617992216777076613862978943033032482287836902264512462,780532045046461163525432881914775623559149082226531894489017404868745249344190782546737909092999608259507603497942772171130707534767714004475870,314022468031065672800447244096706729290162894401295019435660453122222664897892614117277941160040021185975289368387554,1924952130431831963635764915526923965539250606310574255969340395575043428942294149380796220811929212080120378111954554512793431223218566852092172919566818532133572295368703]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12136033429862251204598184790942490075859290517926497877717518090656814695906149415259603708732784817619448559748278659222994885705303291591606028402708156255802329394089997457185622820847247484695166516834883305710426437609816373655493066443598348501920781239813255124587183196531969122610288547946956107568758812250741981629299973163414793012119544115108944218312903857306746929299118388944380739926196680177928900923436211669463776726838944214573582804500859330574425024303692711252137875050480336177253219395647538512831756528694889359451108370986225205573026049758129413903762159164101091243008790288680366610788133921032357353660490591076133636547328696110605696961620603592706959964802913760075625140453137864128064576327012138828555732137095878577166699818241146580040465080626135606441138003274830859320335133753178402063005716195241324859623444410311145223408131831007972431358685724173745659150282599581680994858136038952422856688960549915671383074000543540784963127440631813680064063588119310099146544353897517798971870920164554598700673210903862391961776968244414528456215992316774540747669867902344819743011867347816346714912594707480092274534136253877963545681427043437014792339112307694776540027030226511947009017576060594011280387140225951328479624246216502966490951574329110092227293006850188890180329972489303918486499791182256218301234229414411547781404801106644553353177286092097267117883207103596599126528910451154315752174912339171820167887949813020684855078116060349745209021590646633177989783190152269437626299178682295252586391642930656811452899847682161759152658177826955958807584239220042909057773189890993908659693927283884389385178774510675570763650670421422615691634587474424347450753430681760775216905677265747610100848658289550742918792271932491750197396962221146556725132989915160732120351743783677218679878345714803949825007587578129119748369300770105255041393094814246272516135684248167135635166243726800709018021274403802395277389202379080689607371330829883350464947999071258889918067220534828781841127998448335810629127545864370382327591201513491802606782847149114695389727043944671404236696187479830720358238741960852406580916159842914874855260141314482458999018405566326314458317552064765509824933389142567752226382503959552860567542586240079512949392097986418510650147021288852643868242177378057631473417132019908396123649905341331277698369514468439167438791675364269354008363290951125938644436064792290546578841604373002005942097626758574810364612572744807970692082443765169728883932700813133575510725485628078857158731161256465236082546852604493087605082810127766079090748594777675261848748612929432542439262851492138185404373125072243792850766227393925147762916668745711811601020263789745337025668525659532050969213330818812513175277037912528313988888615217502641513)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1307903929471516117410510184190156142368305743739544891286007910411724504881566746594617958513,1034831797881013383812049170127255934811559026038243884163191986320426725376545793624309057054860105588851,135618089923703613646759004222647605343793258360185581333097977707894403157649516668905410705875902659,131243555083031928993917077535310814443761126189210215635538818942863902991693473005825424167022993646,131243555083031928993917077535310814443761126189171302423604845658908776106519897188372045724968394991,69726994937097757706097865732064385065839660261264933986601936230504044644681932493297004467615539443,4679299415987880527034464579033802785332510520777367293113696276272168502566294471729211112948742270849491189,3044757559648160140029359061020835610486989961097792424344337858675326056649561915928201966737508231701847957401355926905209667821816,69726994904505182084797963207747571706838766221845825267499487374408489908441845550478616593648689402,21073691117280564107611000903040705302276871398404919187625788424381346456672485381049549829162059171518061754670280947638529,1388517564747208800237455136718298279059715,526612685599103417874712107392671298421806303784566719525696610567,315254382392007443698483182374775879008699057119493581479591114052703704793255352410667771948000225735414791821959436,38483200975586846154599997848483383668054084121031931332957899664636682714020428761067833583521608332612043120911,21156363473349372532874462417969775862069450601384887829134437731027739198334067136220779913221047027411009049318808805810453,388071239078751689385287959,34388352111407866847512,38332820815772717277515233139150623791470276721392475258061818273793892485106145494184447109966913764889309847835,395289707478397892315451587340386606673867920225309847543370875868375284628797896784485784099816153376808773760426297,45676966701299251781500068820847607351629996106068,70000534789110579172500151687683784947056044651584837029305059521628949706620012387425938384500138371,1075147476780135131646744794824541379089482649305658088848567959816143947207776699552947999850756827095432,9345982295343827012280824980236124789851644233873655580960937168388941468434935714778148633682321,571203541990708072147761789432837254001510109012954368911000464757080867476831757074655784704777021137308,526612685182243669901949474656521974675793929600009023264211870153,72153100072713472336203986788465703145306717046256723640602679828026637951064627822309771376448514732682572308947,379790540280421872297682743134652335411206948224679231042886548068642206698710569027092972157124188774886322543380967375633490422,5094205383538313009674417282729812400443900812248362043993245443817958739530104463020904000540269904244434682918761243130,65678793189429367240410580786575819274355026272109835977598149417922484588871335572293666712820818745768640367200973871368827295932819242860925019070975]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2310164179962511644721529631077110283116364890128191908190751914046021094078305015027693907380813900799189499200708890211676210983903180446506965220072879546785407829832338572161915637293835812580935345873238926413222360300081518491896012892748640469129188995822382926402503154946956413021724205255033804397434703677932239071566895962516331406358013952712593810185767601075496048213469116514989452640933257376277492946033896083908582624048289855749703159802646602831601506055266373279926926393585983650896143610119252274947755018612448434727497465082345014230714689604817949673561800816325845294347645790972038756818743959342260321834341033349315212410852030686996808056092930850672811886720447492970959245945978857898409564625121641975714586401267805223182329633342844074463152521644532987011357683803467434363129498310811282145734152422623343584777652293480980753524375536017472904654531314941677982449401151705404969864089189653030061336049099332499506957922411544591472687277082800837792415994251429735509716124995093406421494728920695282226288245308512032425278857360691680428478895811734936606752810779196178016285620446944351010547054063045027591554462966354590125956360430179223692628062662179734848708967176419630174065756422491597371868841463041802224704903956091441963634324098862708211835888161587501648620932783971751515637853262689780806174175332257622050291881822169871571208701627981467504689359580978588544418219558228652368201803042467872892138632625774916327220977708001513450786574206223700511769587111114316921219567384875238509093186445716521204962574486746561359971984658707357055345225328553925699769002331506944633534452229004458608661028870167831748241769241475608007604919696079394841196141396006956770680594570979654139219790513740701210782620988431280861782921608545655199353861022592579389103376669207040586621828395720674946690147013938485120745911365219175770432730198907368458138114340611866036983450160298979565583731043370429415061884388939697183219480324781096563115380945048729950188347545673296291309845230938794541112198420269919563076824698776974371887331847493962409110502738107493168670378277183086549188799867668558689459960663476994469645878455871758020455490054754880297604801861798001950691255389769645452808034605140824388202069140102320345682711409468304811236896197737329377098297172295655732279600622813398695331536998523636103965793972482432993605760666452866176636869228179041538235619146458184874615512868011117593694444343517724424387607987265998664075663097001117841228661875173542531068054023230374619263087408372456862901055765622975192027504373976896721259860837603236815247990185294363281371015278731305119526703204722047462148794668898793363191865043993601983928414694229429886274253000253008694909354491271604938880331326411918384735123458996215964402879621203013992073639781079810529248807093699482111518680121257485541206)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [21073691118511576206150203659588032611336411306955845611087723364848518286733793269727409576303278088828880066713764099105390,11463808176181685661929423973783196173612360308,16020941782596671019765268253822120903779434349264075002881450886097262708315417137252446987461246,69726994875986678416018799983831087136933176301936188401078634065126413662325715789637445812656120455,170161305997829789632150689120737567369,6394118513020973315328593849959322189737186775752808035599146687944803531002296916600056544657987686429382432887529379579952330171959884201735594717,19472896004294431820426746929128392,8807605888943698430510437740709131403870175444664184883007593022199689562481526756350047103290494185388483545,2661936219285555933405166693920486345943284132005227912394774266182669386750222161573984110309618437684317231917593940213452465349631]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 403639703371615288658048803675348680056745511742813539265842939249952934607555963060942623452846461369251347820110528371056845960982269113572800020746713231092021807404813902730918886332216596861449539035548697002531465544717053332902272655038802699035092965439209378217538406056171616932209778930948917632430842745615553826725490589132395738856213481619978761635774233292546698356506997988761259859641610257858666061680619465137408135376000359263438034944655610846922307468394964109794032118886818428577992358452494550271822147897016080047041479337816795037973669076258022969785368706853123069257061533604836965659431537978183150362531313029128573631996812324611555056805723148067331024183007636290374240039260155510969072976142184197726840528764838628047849164064996623544456686544874265338473143011736980903019585646907289131991900354664511862845302670932835370406842429597882533061434662505054732036498186648437264924778825128947506231006075832872799875167878656909346768798162904075819909218661263872960908508862331746380176662022268870258852957483575380192164169024058236968699907807145774896820057141853168949113114956987150994451279224967639584139155691491701087421697520329541060992985357938766236327094522627786697611779366088745531844470938105213478210023677447139489183866717451145232199395209008304223357344969714722840660689823969257265246005550502990222101883336779355080485509911953458733121674734007526371378545890380250800198433706553848079037137208863139480049053410933652329109744906125542547277465146176253567777763612387150037025794906643140568207479176321976131394174354053581987318101465274058504948056280167754459338256218260935266420710012941102525528132358852300203261135772492885526383872557684946738006839090255023340195507264886596108502630365384360228487838963604931455584056349010597147581279061696680871710461129603212181611509764181771586997287946499152453266368316769221003044118776896238122811070309300698129847093555402354034811906006612468114445884214399132715472650707502797502226838598745696062727698065998378522823410913123048412449753809978285599361884032393416693373570138861020590961050403793368773981882311238453884204638786464406075559437130931301012262768881930604119338028184096978342669663995584219373084022228675174242727623738231592171839062439353262464427788608178039250281953801067810147767944760349727166464841788592214986406950860745738528796171325935923323690408030723847064807111392278439891353885140373042180148083700950409699648712877038096856223538767773502399477082137604701287645123788598779258310282513237897254429787411786935418749991314219519038278048318157847927723611699216918980116592176161381917619535113321007843076148773560962508731265651824582739458474483001102234686658074794025524520475437834124)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25963316598693233331240442138240257,16020941782596671019765267812015975148588359742760412309365876351900151225145351061350915621627216,16020941782596671019765267812015975148588359703847200375392592396773266051569533607972473567028561,4842033775795345577211263957341681552186399536635290140295176851989146240643741296404711006100093233137932070451627009384,131243588474137589312346776711980094883219835707346611747032877481358088120578618506721737130222134688,38944762048520955687397962952910281,131243588474137588948081516318897704463937644747468345101226814340008423442881928502320233725758121449,41651368147596932546133975972647660697335500664043153544425809649306592263232418324724009308156487084754904650887392447800827,343796198174519676663472337854563083388087998724574001405543536442384302515711]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 300558186367698098836935463726492165499612538517646121836057154363054016140157454461677106968494028424458863580340653677313511750817741186837297981842533853953523163671819827721544362174473738534578598925347641995889962974484520951872534909155409828166964981541556405009261262042560547377505333594045340396430288817999032470943830858256399369698948402846008692123625120790892646891811942158175364313889819252385831249430486559268718735342879176278873715800076160191910236762829340968829763594819941850696599309623503620766098556414049382999602779776833710202815306130548131532138400500377261417213896917677299083464037344368649715516589464903055886907438511524568475698143942808011725117942309185951981390874255302116880257772564181566328168072293337832312532572912368741636924538640768112462644839706634555670341854502611662523998319409870358421794909113086209511197338215913635158175390145925571586374951440298844619092163554882586133079139773542103900716532283984375480524926010540219271982864414558182319858197609720861909777531639585489205141016266937911327151941128704246725156742971349582744139305174230901368859941797379600705273880466830393325085246493552549126845517301905649914886038256999966793785482422658413524321806792312577483233454894286341862207331129836571458915893055160303408051312200217138539880417702409252605144010969953306355004282148695016487468689643398691130337026153065975389119552038102146951475275047491303392175646052421545332864540492169909006021422468234998392795507892655603969403156007307603999075181019207383896937288098313691615330034695159336504996545264837885650866076323411384717430867443212724297102315545546217750157613545472577191728173080244625965974917508075596498394214589954744701417865639999977824200189189083832470114488115061404040674521224155033055514392880603866843152467743054119084926254263476177797026838340444920903162410027328364136599559257242766819756155718118634397232657073240682790241257977467206990086572038402107211721268095586055865620917306776193564282626080863266787123086114584191470959904611573394867643230785323279421346185014893358722597815202897886030192844952763690450367300835814390750527044247428416137864695144758910899854690226309343043739108382484575906715112042708095057558290243460949412500664447535714304263110904482995254834388752620549280992657116682404842715384207141879792354913028680221399401135194955413453595716429642948780172735899751944506860991093614936593085226243333169591243223484723180095734977785383013524113446087468112283180194439535249656546494196172787214431639232812705123365077822697478311580514850417022798578329950994644625344987187967776930105800869708875857028442770914559504362713480484702559840653024072721647599974629507852292530482733777460261625661835314802743846239217046569800458068)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126832664776050024732057585978306771005344991736401463596232679030530787930845068390409939]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 212 s11 9728 (Replay.Compact.unpack 212 9728 1158322532485883552689647013361538062330725711008278560481406485827283222603675760000854700369786240156660055984105804730728052782306753871959078785893000700369257151294328026519440768114853566965424090230145828580097478564603945223866666446293606889438557484550338792562747305530774955183038696495098849196176672390118126709677100039829793142876674449484177584672566126132302928203972259974223242148214525218942986573059919064266121824972451938731113979232602217365203685409927419991376600910918158706869809432150171406063877151373245426909195202130222445877941114356533304992858799910869182531938989164941376206508881879616398466653323524257287792650647617815877452050132381894202097803276286063346569029004208603304277398068679284714600915565012687500295985497059979616716862975413722338408671164235804490190714632029001763016819697616543280512496214890246135361897666745786956717329403502519220361770136348634827006362864150691944414884962076083166192082494434771625354420484282729337173988994134847857047587592261317383827976364312835380399607960802954334995954407120961170222025361619156272669986757279101251723591229084860435449)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923698704156116721652816099161212719885481436007708887358728568840 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 9939
  rw [show get s12 9939 = 61514547676923698704156116721652816099161212719885481436007708887358728568840 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923698704156116721652816099161212719885481436007708887358728568840)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = false)
    (b100 : f 100 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923698704156116721652816099161212719885481436007708887358728568840 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923698704156116721652816099161212719885481436007708887358728568840 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=180 ∨ z.val=201 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b32,b36,b38,b49,b60,b61,b62,b65,b76,b77,b80,b86,b90,b100,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
    exact eq.mpr (j10.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b90 : total t p u 90 = false := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b22 b32 b36 b38 b49 b60 b61 b62 b65 b76 b77 b80 b86 b90 b100 b112 b113 b125 b127
