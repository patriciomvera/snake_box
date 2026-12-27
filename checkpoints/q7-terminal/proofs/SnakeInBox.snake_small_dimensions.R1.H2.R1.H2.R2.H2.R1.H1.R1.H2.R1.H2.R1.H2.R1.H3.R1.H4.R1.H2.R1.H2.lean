import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 22541666164743) (leaf 22541666230281))) (.fork (.fork (leaf 18143619719177) (leaf 14844413698051)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 30238650343447) (leaf 47832447000599))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (.fork (leaf 85214231748627) (leaf 51129237069845)) (.fork (leaf 34636696870935) (leaf 52231030431771))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 54428443107331) (leaf 29140078370853))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (leaf 30239321546759))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983)))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 4260137))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 61027123585063)) (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4309295))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 65424633258023) (leaf 65424633258007))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 100609005248535) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406)) (.fork (leaf 66528439902263) (leaf 4325687))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 31339772715033))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 67624193450011) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (leaf 35738356228129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 802244386511778662864833232900))) (.fork (.fork (leaf 4342085) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 62127843434513) (leaf 831958574674898568059785117712))) (.fork (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264)) (.fork (leaf 4227409) (leaf 4309329)))) (.fork (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4342101)) (.fork (leaf 65426781003799) (leaf 66528440164439))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882073) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769369) (leaf 67626206978075)) (.fork (leaf 861672761804897222335639683100) (leaf 4342109)))) (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4391267) (leaf 59930430972003))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 65427989127267)) (.fork (leaf 65428391780451) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 66527500738601)) (.fork (leaf 66528037642281) (leaf 891386950115555052973120356392)))) (.fork (.fork (.fork (leaf 70926621089897) (leaf 4276585)) (.fork (leaf 68727060930605) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 61030076637231))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (.fork (leaf 4334095) (leaf 67627952005219)) (.fork (leaf 68727597867123) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528305913909) (leaf 68727329169461))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4211063) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4391289))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023808625)) (.fork (leaf 70926889590897) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4571525))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (leaf 91818818592899))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 110510650499205)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 114912455172233) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4505999) (leaf 4538767))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571535) (leaf 88520417992841)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 117110136283269))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))) (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (leaf 118208171532423)))) (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 4522391) (leaf 4571543))) (.fork (.fork (leaf 120407194820635) (leaf 120409073868827)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 88521357615255)) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (leaf 1044890913106887354177939357734)))) (.fork (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007)) (.fork (leaf 4456871) (leaf 4506023))) (.fork (.fork (leaf 4555175) (leaf 128105521160359)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 96218744414351) (leaf 131404458746027))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015105872015) (leaf 105015105871919)) (.fork (leaf 96218475782191) (leaf 131404458745999))) (.fork (.fork (leaf 105015105675311) (leaf 131404458745903)) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 101717107974323) (leaf 103916265447573))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 106115288719529)) (.fork (leaf 106115288703145) (leaf 1089462195056333738122914496568))) (.fork (.fork (leaf 1089462195056333739222426124344) (leaf 4424121)) (.fork (leaf 138001260109979) (leaf 106115557187757))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551866551) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 141304358510783))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 119311441666247) (leaf 4407751))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 128106595147973) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 128107668906181)) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (leaf 121509793849541))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130306960629957) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4587983) (leaf 114912858317001)))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4522451)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4424149) (leaf 4522453)) (.fork (leaf 135804250415303) (leaf 122609976631495))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407855771))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 123709890928845) (leaf 123709890863261))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699612367) (leaf 140202699579599)))) (.fork (.fork (.fork (leaf 141304358772959) (leaf 123710025212065)) (.fork (leaf 141302345490593) (leaf 123709890961569))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441441)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (leaf 129208120270947))) (.fork (.fork (leaf 129207851311203) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643271) (leaf 127008828350631)) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (.fork (leaf 132506789159081) (leaf 1208304440598833875863278518376)) (.fork (leaf 4424169) (leaf 4588009))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 130307900154029) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773452495) (leaf 140203773255855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (leaf 134706483716275))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995344083) (leaf 138005018599635)) (.fork (leaf 138005018599603) (leaf 134706483601589))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4588021)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 4497955)) (.fork (leaf 140204713140443) (leaf 140204713140411))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791611))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 140204578824415) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304358969569)) (.fork (leaf 141304358904033) (leaf 141304358904001))) (.fork (.fork (leaf 141304358772929) (leaf 141303419248833)) (.fork (leaf 1089541) (leaf 1105927))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1204243))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 8 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 9664815120) (leaf 11275427880)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214951990)) (.fork (leaf 12886040640) (leaf 13422911560))) (.fork (.fork (leaf 13825564750) (leaf 16107266160)) (.fork (leaf 9663832080) (leaf 10939924496))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 7 0 8 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 13087408144) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 10200743955)) (.fork (leaf 11274616851) (leaf 11677319187))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12885426195) (leaf 13422362643))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩,⟨(jointC h 8 0 19 0 (by decide)),(jointC h 8 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 25 0 (by decide)),(jointC h 8 0 26 0 (by decide))⟩,⟨(jointC h 8 0 31 0 (by decide)),(jointC h 8 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315))) (.fork (.fork (leaf 16107044883) (leaf 11275624488)) (.fork (leaf 11678277678) (leaf 12215148598)))) (.fork (.fork (.fork (leaf 12886237248) (leaf 13423108168)) (.fork (leaf 13825761358) (leaf 14228414548))) (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))))) :=
  ⟨⟨⟨(jointC h 8 0 37 0 (by decide)),⟨(jointC h 8 0 38 0 (by decide)),(jointC h 8 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 55 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 100067638165556) (leaf 105565196386356))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (leaf 13087801408))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13826023502)) (.fork (leaf 16107724912) (leaf 113263120072776))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (leaf 116562057658446)))) (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 117661971955796) (leaf 131955623329876))) (.fork (.fork (leaf 131955757547606) (leaf 2433163)) (.fork (leaf 3022987) (leaf 3285131))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3678347)) (.fork (leaf 3743883) (leaf 3793035))) (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 20737818640) (leaf 24764350480)))) (.fork (.fork (.fork (leaf 25301221392) (leaf 30133059600)) (.fork (leaf 30669930512) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 2236435)) (.fork (leaf 2301971) (leaf 2433043))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 0 7 0 (by decide))⟩,⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (leaf 2793491))) (.fork (.fork (leaf 3022867) (leaf 3088403)) (.fork (leaf 3121171) (leaf 3285011)))) (.fork (.fork (.fork (leaf 3481619) (leaf 3678227)) (.fork (leaf 3776531) (leaf 3940371))) (.fork (.fork (leaf 4071443) (leaf 4186131)) (.fork (leaf 2433187) (leaf 2629667))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩,⟨(endpointC h 8 0 31 0 (by decide)),(endpointC h 8 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 55 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩,⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 19 1 (by decide)),(endpointC h 8 0 31 1 (by decide))⟩,⟨(endpointC h 8 0 37 1 (by decide)),(endpointC h 8 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 0 62 1 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 3023011)) (.fork (leaf 3285155) (leaf 3481763))) (.fork (.fork (leaf 3514531) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3842211)))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322096168))) (.fork (.fork (leaf 18858967080) (leaf 20335362088)) (.fork (leaf 20738015272) (leaf 21543321640))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22885498920) (leaf 24764547112)) (.fork (leaf 25301418024) (leaf 25569853480))) (.fork (.fork (leaf 26912030760) (leaf 30133256232)) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (.fork (leaf 34294005800) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 25569902638) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 33354530862))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 41 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩,⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (.fork (leaf 21543419956) (leaf 22885597236)) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 31609749556) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 18859081782) (leaf 19932823606))))) :=
  ⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 41 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 42 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 21543436342) (leaf 24764661814))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (leaf 30133370934)))) (.fork (.fork (.fork (leaf 31072895030) (leaf 32280854582)) (.fork (leaf 33354596406) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 20738211904) (leaf 24764743744))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301614656) (leaf 26106921024)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30670323776) (leaf 31072976960)))) (.fork (.fork (.fork (leaf 31475630144) (leaf 31609847872)) (.fork (leaf 32280936512) (leaf 33354678336))) (.fork (.fork (leaf 34294202432) (leaf 2236611)) (.fork (leaf 2433219) (leaf 2531395))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 1 1 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 62 1 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 3023043) (leaf 3481795))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 20335624264) (leaf 20738277448))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764809288) (leaf 25301680200)) (.fork (leaf 30133518408) (leaf 32281002056))) (.fork (.fork (leaf 33354743880) (leaf 18322407502)) (.fork (leaf 18859278414) (leaf 19933020238)))) (.fork (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 24764858446) (leaf 25301729358))) (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 29328261198))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 24764907604)))) (.fork (.fork (.fork (leaf 25301778516) (leaf 25570213972)) (.fork (leaf 26912391252) (leaf 28791439444))) (.fork (.fork (leaf 28925657172) (leaf 30133616724)) (.fork (leaf 30670487636) (leaf 31073140820))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 18859343958) (leaf 20738392150))) (.fork (.fork (leaf 21543698518) (leaf 24764923990)) (.fork (leaf 25301794902) (leaf 25570230358)))) (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 32281116758) (leaf 33354858582))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (leaf 20335951984))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 11 0 (by decide)),(endpointC h 42 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 22483435632))) (.fork (.fork (leaf 22886088816) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 30133846128) (leaf 30670717040))) (.fork (.fork (leaf 31073370224) (leaf 31476023408)) (.fork (leaf 31610241136) (leaf 32281329776))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩,⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 22541666164743) (leaf 22541666230281))) (.fork (.fork (leaf 18143619719177) (leaf 14844413698051)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 30238650343447) (leaf 47832447000599))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (.fork (leaf 85214231748627) (leaf 51129237069845)) (.fork (leaf 34636696870935) (leaf 52231030431771))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 54428443107331) (leaf 29140078370853))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (leaf 30239321546759))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983)))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))))) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 61027123585063)) (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4309295))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 65424633258023) (leaf 65424633258007))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 100609005248535) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406)) (.fork (leaf 66528439902263) (leaf 4325687))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 31339772715033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 67624193450011) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (leaf 35738356228129))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 802244386511778662864833232900))) (.fork (.fork (leaf 4342085) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 62127843434513) (leaf 831958574674898568059785117712))) (.fork (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264)) (.fork (leaf 4227409) (leaf 4309329)))) (.fork (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4342101)) (.fork (leaf 65426781003799) (leaf 66528440164439))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882073) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769369) (leaf 67626206978075)) (.fork (leaf 861672761804897222335639683100) (leaf 4342109)))) (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4366867) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4391267) (leaf 59930430972003))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 65427989127267)) (.fork (leaf 65428391780451) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 66527500738601)) (.fork (leaf 66528037642281) (leaf 891386950115555052973120356392)))) (.fork (.fork (.fork (leaf 70926621089897) (leaf 4276585)) (.fork (leaf 68727060930605) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 61030076637231))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (.fork (leaf 4334095) (leaf 67627952005219)) (.fork (leaf 68727597867123) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4211063) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4391289))))) (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023808625)) (.fork (leaf 70926889590897) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4571525))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (leaf 110510650499205)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 114912455172233) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4505999) (leaf 4538767))))) (.fork (.fork (.fork (.fork (leaf 4571535) (leaf 88520417992841)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 117110136283269))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))) (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4522389) (leaf 118208171532423)))) (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 4522391) (leaf 4571543))) (.fork (.fork (leaf 120407194820635) (leaf 120409073868827)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 88521357615255)) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (leaf 1044890913106887354177939357734)))) (.fork (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 101717107876007)) (.fork (leaf 4456871) (leaf 4506023))) (.fork (.fork (leaf 4555175) (leaf 128105521160359)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 96218744414351) (leaf 131404458746027))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (leaf 105015105871919)) (.fork (leaf 96218475782191) (leaf 131404458745999))) (.fork (.fork (leaf 105015105675311) (leaf 131404458745903)) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 101717107974323) (leaf 103916265447573))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 106115288719529)) (.fork (leaf 106115288703145) (leaf 1089462195056333738122914496568))) (.fork (.fork (leaf 1089462195056333739222426124344) (leaf 4424121)) (.fork (leaf 138001260109979) (leaf 106115557187757))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551866551) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 141304358510783))))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 119311441666247) (leaf 4407751))))) (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 128106595147973) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 128107668906181)) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (leaf 121509793849541))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130306960629957) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4587983) (leaf 114912858317001)))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4522451)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4424149) (leaf 4522453)) (.fork (leaf 135804250415303) (leaf 122609976631495))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407855771))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 123709890928845) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699612367) (leaf 140202699579599)))) (.fork (.fork (.fork (leaf 141304358772959) (leaf 123710025212065)) (.fork (leaf 141302345490593) (leaf 123709890961569))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441441)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (leaf 129208120270947))) (.fork (.fork (leaf 129207851311203) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643271) (leaf 127008828350631)) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (.fork (leaf 132506789159081) (leaf 1208304440598833875863278518376)) (.fork (leaf 4424169) (leaf 4588009)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 130307900154029) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773452495) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (leaf 134706483716275)))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805995344083) (leaf 138005018599635)) (.fork (leaf 138005018599603) (leaf 134706483601589))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4588021)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 4497955)) (.fork (leaf 140204713140443) (leaf 140204713140411))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791611))))) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 140204578824415) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304358969569)) (.fork (leaf 141304358904033) (leaf 141304358904001))) (.fork (.fork (leaf 141304358772929) (leaf 141303419248833)) (.fork (leaf 1089541) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1204243))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 9664815120) (leaf 11275427880)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214951990)) (.fork (leaf 12886040640) (leaf 13422911560))) (.fork (.fork (leaf 13825564750) (leaf 16107266160)) (.fork (leaf 9663832080) (leaf 10939924496))))) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 13087408144) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 10200743955)) (.fork (leaf 11274616851) (leaf 11677319187))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12885426195) (leaf 13422362643))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315))) (.fork (.fork (leaf 16107044883) (leaf 11275624488)) (.fork (leaf 11678277678) (leaf 12215148598)))) (.fork (.fork (.fork (leaf 12886237248) (leaf 13423108168)) (.fork (leaf 13825761358) (leaf 14228414548))) (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 100067638165556) (leaf 105565196386356)))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (leaf 13087801408))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13826023502)) (.fork (leaf 16107724912) (leaf 113263120072776))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (leaf 116562057658446)))) (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 117661971955796) (leaf 131955623329876))) (.fork (.fork (leaf 131955757547606) (leaf 2433163)) (.fork (leaf 3022987) (leaf 3285131))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3678347)) (.fork (leaf 3743883) (leaf 3793035))) (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 20737818640) (leaf 24764350480)))) (.fork (.fork (.fork (leaf 25301221392) (leaf 30133059600)) (.fork (leaf 30669930512) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 2236435)) (.fork (leaf 2301971) (leaf 2433043))))) (.fork (.fork (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (leaf 2793491))) (.fork (.fork (leaf 3022867) (leaf 3088403)) (.fork (leaf 3121171) (leaf 3285011)))) (.fork (.fork (.fork (leaf 3481619) (leaf 3678227)) (.fork (leaf 3776531) (leaf 3940371))) (.fork (.fork (leaf 4071443) (leaf 4186131)) (.fork (leaf 2433187) (leaf 2629667)))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 3023011)) (.fork (leaf 3285155) (leaf 3481763))) (.fork (.fork (leaf 3514531) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3842211)))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 18322096168))) (.fork (.fork (leaf 18858967080) (leaf 20335362088)) (.fork (leaf 20738015272) (leaf 21543321640))))) (.fork (.fork (.fork (.fork (leaf 22885498920) (leaf 24764547112)) (.fork (leaf 25301418024) (leaf 25569853480))) (.fork (.fork (leaf 26912030760) (leaf 30133256232)) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (.fork (leaf 34294005800) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 25569902638) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 33354530862)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (.fork (leaf 21543419956) (leaf 22885597236)) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 31609749556) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 18859081782) (leaf 19932823606))))) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 21543436342) (leaf 24764661814))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (leaf 30133370934)))) (.fork (.fork (.fork (leaf 31072895030) (leaf 32280854582)) (.fork (leaf 33354596406) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 20738211904) (leaf 24764743744)))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301614656) (leaf 26106921024)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30670323776) (leaf 31072976960)))) (.fork (.fork (.fork (leaf 31475630144) (leaf 31609847872)) (.fork (leaf 32280936512) (leaf 33354678336))) (.fork (.fork (leaf 34294202432) (leaf 2236611)) (.fork (leaf 2433219) (leaf 2531395))))) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 3023043) (leaf 3481795))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 20335624264) (leaf 20738277448))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764809288) (leaf 25301680200)) (.fork (leaf 30133518408) (leaf 32281002056))) (.fork (.fork (leaf 33354743880) (leaf 18322407502)) (.fork (leaf 18859278414) (leaf 19933020238)))) (.fork (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 24764858446) (leaf 25301729358))) (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 29328261198))))) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 24764907604)))) (.fork (.fork (.fork (leaf 25301778516) (leaf 25570213972)) (.fork (leaf 26912391252) (leaf 28791439444))) (.fork (.fork (leaf 28925657172) (leaf 30133616724)) (.fork (leaf 30670487636) (leaf 31073140820)))))) (.fork (.fork (.fork (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 18859343958) (leaf 20738392150))) (.fork (.fork (leaf 21543698518) (leaf 24764923990)) (.fork (leaf 25301794902) (leaf 25570230358)))) (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 32281116758) (leaf 33354858582))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (leaf 20335951984))))) (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 22483435632))) (.fork (.fork (leaf 22886088816) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 30133846128) (leaf 30670717040))) (.fork (.fork (leaf 31073370224) (leaf 31476023408)) (.fork (leaf 31610241136) (leaf 32281329776)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,513829190448619188720340998,29856974738307892275596510602104840,329669314667782341886561420658827857929,249914984625692740376979467474434691082,186104251986542214890497141950568992782,186104251986539797038821883895200616464,43974660955555465882030788471492625,204715715923834479875035254791665913876,252573765135816230549585931142220648469,180786690887057399296261375476134842391,4536095224758256227553485590552,22717804196366732980586534314741789,281815159094122286975633414628268478497,36348613619248819020206102291976229,204715716399240931661029344854877540391,13738239170499473369203402596375472641592135720,196739373710084838569004015051107209258,4753999269073820604872522731563,22717804196366732980586532435136557,281811994949073091083036218040371122222,34400878286054996355003299541553201,140940972083,145237708852,281815159004971260743622292214492958778,3644650234838908665822849798203,319035490701483669729178003869753413693,24989711405599679413259709092335679,139865002051,281811264772426257750606996552715341895,3644632100508856551023087980616,307072357253233727294579514814862135370,281709381577642519368962123,3723878398533872701730916634702,2991094064391856910206391095376,28337441763843861024850,212692057929625910616795628322530791508,1687921509493019135519189357513169085173848,25962752021863400093065534578921563,25962752094399687139706233443356764,200727545010068634460472869235045371997,24016036828635119678110564402597983,265862232723678548598829126245079847009,196735561181581219780415100482062913636,34401264525765547754731697400451175,24989711368122979023220606944546922,186104251986539797038821883895201075307,119644556286174483091781704285918695538,30830530399284353119650688324735091,3208861485626584720714412200054,4199373111202938668743448072336,1782706200384914396352170004631,32778473683437399215798461236088989,32940752740710282799894853761732766,32940435828060225742544479585931423,33265310942300775141890164678824096,32778156741772532137806049237897378,31317961906845500442008207579779235,37808808416699888321852770611728548,33208048925565031911600,12332348817410587566824342495006913,1505441481507866366797620023511,297767842154862020708585894520412967130,38944762048520955705410162441326812,5934523216631897545218722287661325828012691576040091914462,312389269503778111859021455581239775456,265862395022569459364472591800288678114,329669314667782341886507307093751009509,32454242362093741088905258800255208,2911758290802637286683556647145,2341300877963929563555027474510490168103146,1505441482835941850517021495535,88431287059663199561875595973254363853903456997617,4912455596463784758257670164723,148459852025,36348465030176330186136438178844923,297767761025218770251015761027040022785,79660492936459243168279190775188774686678399422738,305741587853746100557093773290724790640,2504627776457083889428273678758212391047540,673533402790089476354681830430712396565504066694254968,149533593977,34887794776707811614253449079099773,6253300246234791412856195009404384523789618630487521202664,244597423605431251003163465779297948138,1481023850744702943302068360190755915174379,281815158995077412869076037362729095660,42594189297145527381072347183256046,35374632025900666463176820036080112,4001278522268382470111868064241,249914984625687903935524994637622907379,4912455596463820795857493037556,38944762012252738377101318684676597,329669314529129430118844100839923421687,329669314529127012267078770800868200952,44542568424457712653901311507501562,40242836246231324181125711494943228,212692057454248473050364196373801210366,41945152189828673927506035142103551]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 16250214288773940706984629565110429002654908716557613203841415094892191202902501805939341219657103020177059492819828766223395918955798536712985786586063035908405857755089918283706872668440464943449268341168458527235409133922356711523476018093652166302737234327077052938898382950733358778483641878354394933852518425587781811545764872555540877820639958814828163502186917913619240973354692433111000575462049520978116967712379156477343569591934716015795174212067045045064161486842802170439960973079505733735755240564708192150316358492418079043958592158095572518371438794840335388014837923932098713134723804351737376619618745373594798732048700050296166172778048982076629613439893321486934763460482069885296045045923095839920352724135239003740140269257028257317806243018281016700620845205437992074230743190433975018217097433589178542089751749723746696765789310166469215983302620847325092910976178875261507973944352376037275608344282735478840490598327160829745147881670614173541061262084257880404677896038557928892254523721518905961190318964027921201142388717796399451049647783462003687508704113782295387470702544716605405244569415368946346756922858484213725275316904244091821985135382955611720915618991138951631445179288413681473996004607005110657219228200824874237366664963882634585814164630762936277157406373299313084578618796340621956310165925768991175560014807348476234266609944029960699527720670811136730738499553119172305605732290289700949004723963397091605056407375695673601628603655894772954958504047501528749595374377945550281154521872241019224510119997461793724257969133328801244269741121560072267522203478449547859096255442682779324595999671084391783350580771824974054070577775833608198259288675690074207155029649909716770095537821320884577587157947784116235329125984052396570931406044092100885692780691334361522811624455991294369674333137346007899951034850054293795900488298877609936715128102384187429265405434994605653420173696882153487593850740918179542320604660154635025031890021158717804275665048850216325387189285406328216230592240029076076867229238962266561990127974784911901037577723269831681914315417584297548618034564476115751266665338646889950404627987355312859205470099850395390484918212363519662906720669340912594460519159855824146925415388811238097932052222827795025616968821433190698734500218270576352228664426993787060835018400249511336587657216524600870733163032534965964367808362766417083935532319323156528554731321718766837049466847205335889143849226871626392427385460413805076263067189548552143427548255904206544816214046032021048457171885346393393778427595749658202930591112535287605001809188099256424827437983477023207633624588812217348681065005949395955190156878425441988193082235136247135957320638939427195685778502991382764276198399581472922773195039226466510596491486455499627937299990650076214938414138861826564335871431526441191508082150252715588026282613142824128054816609048794002703984756465718017591126277863249410675432939585805723531169484119373016380602685687771642085359564806577439596458370291572010281392030112264636751768857448889466231506529934911730410355083544061810284569138120638666698457827567495136474798228101004243609845022465426209363376257728551858874958330721461074241103895915319366204869714185452509982170355299960091301367433479632521160488842696237269155187198142712718)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4021049295417508025212949074432,30830530399281991810323858977591811,30830976061325863755319076650914310,4912454387537965143628763894281,44542092968426389558421815418262031,30830530399284353119650679734309393,291121621541477460303176515840265359892,3704068939758483449699226030613,24502874146735860711267074377716246,112543655284731683325535098507178983162641644753432,200734117808355358642840545602935656993,30506011845625926320801133582651943,24015571422417713554258430401974826,40242836263157024156072184019194413,289791419692923541869961864077247124020,44217812128272677170821680373273142,4199373112531194322840518398524,44461201043516497215909047388705346,44785719597174923942692203409281603,45434994447018386152554990564086343,138791064136,138790015561,138790801994,138791588427,138792112716,138792637005,138793423438,139867361871,145238495824,145239020113,145240330834,145236660819,145237971540,145238626901,145238757974,43893055861109536104855503377109591,43893293574614250444038524352696920,146312368730,44217574414767962831638659397685851,44218049870799285927118155486925404,140937826909,140938351198,140940448351,142011306592,142012093025,142012289634,142013403747,142014452324,143085310565,143087145574,143085048423,143086752360,143087276649,143087538794,144159052395,144159969900,144159576685,147385389678,147384996463,147386045040,147384341106,148457951860,148461097589,148458738294,148459786871,148457886329,44866611522084816285204971438838394,149531693692,149534315133,150607008383,150605435520,150606221953,150606418562,150605369989,150605632134,45515648629401669738771283479990919,45515886342906384077954304455578248,44542112777886345611356556604084873,45515668438861625791706024665813642,130279922101853633253984182421229277835,45515688248320401180953658309939852,43812342201985809133755960339600013,44217990394058842542234905365320335,44867027501375695995801217406472848,156866104848038585181989455003231326865,1505413674000315851896185262738,34401264526974030852492955592594067,25963197756440607443559670334100116,4001278525810229396459773072022,4021087981043735693346539672215,26286993318058866233089087030530712,4001239836642154801978277466777,37159692081219635016118158491751066,309729758638744421663963269552419738267,32291636424574613711617968346075805,4437086614293784211702045217439,4437086614293820249297304687264,3723878398533908730527935632033,3723878398533872701730916668066,4952064843050818288247934423716,3723869935610413541557664486053,3723878398533908756920510714535,3466384448821147227396076671656,3644650234838872628229737812649,2674044787859293618926168249002,3327698894432680633322242052779,4753961791930654664802058637996,4753999269073784576075503768237,3327718239459457803828834079406,4912455596463784758257938600623,3941811461496542637806823084720,3307908780684068547398021354162,3307908778618033211142551573171,3307908780684086572792720855732,4357848780225334956889704501941,3723878398533908756920509665974,2931567749578026538715247284919,2931509719957967308410813944504,3327718239459457799429711991481,3446541139975180761164048896698,5051104882929962842485103203003,4575694797429831507103957062332,4575714142308998702820923478717,3565402728330794740662689600190,4753999269073820613670764810943,4753999269073820613670763238080,4575714142308998702820921643713,4575714142308998702819847901890,4753999269073820613668615754436,4199315081582879438439014732485,4199373110022220940639400628934,4199373111202938668743985861319,4912455596463820795851050586824,4833217762395335503453114077899,4437086614293820240499064181452,4437086614293820249297305211597,4437086614293820249295157203662,4357848780225334952491657990863,3169281252668908119269104423632,3644650234838908665829292249809,3149471793893482829642153792210,4496476307207549781085215986391,4496476307207441694694159094488,34400878289681773813847194585010905,24014927634359034497631122274652890,24015571433298488742719854550979291,34400789156790314666822143133881053,40242836263157023597555461481075422,36348603640773628055414814773613279,305740695368295163999969028906449015520,25962722379003041012127721604518625,37321971173552990736608852999279330,40242836246231324739633639013782243,4199373111055364716153771660004,37484418610013882726389100929553126,38944762048520955777487549300511463,30506011840789484866328297576567528,36348613619248818930118715507741418,75275987959132319964838033264057550741677002920683,30506011845625926320801142173078258,108163253709872121097190598311940256327146248868603,5796875657428084449431003784232917345688172809172927061581793805472514,196739779358276911602412498395521618691,196739779833647095761392091175636439812,30830976061325863755319075576910598,359572481838628352907392330193072395016,2945613117382595095982446744348872646693641,108679582387246384565439311781967595399858722047480149096108812,364226159017851684748678645383053284110,265862395022569459069324686621476655888,305740289611161948329642283204863234836,6155202574516585540812355049533258839207030161288077087511,303081428020921273522829946884962128664,36997413005813602061590891610772252,305740289611161949215212099532488086302,789934597633484797217825727015686499771841836015422750569937670947,2504635087292160627064355110713220795863846,38944762012251852933385782236812072,36348613544293942248382821322199850,38944762012252443301271329315492651,19983776343617473274592404213491803012799566639,36348613544294680244246560344675120,36348613544294975356125141701792562,30506011845625926573037897893188403,297767842768886324380384625457659941684,329669314667782341296265610299314705205,3961659608259324773984574411574,364889393821759551409513062005471810359,38944762048520955687397962955100984,36348613544293942338457013966607162,36348613619248818930129712503493437,372864761796469046646935904367153877823,27586176845448406481615040283218752,904041075565377921909525143115272847847696676619227969,25962752094399687139712835882324803,10125621908139062083067630774861919879709692742,10259399148764875065692265552726518547069113159,41378651200962255317304222540075850,24989711445502495691966087917867856,32453885830526723783090145503744850,34238985495089327422093531833013076,37159860451945310204367207345001302,366885183194205914126007423695959200600,10259508055075054223774977960131115539600347994,32453905642403350847595833979310940,265862476172013705378482625205320029021,36348613619248819002193903611188063,34401264547527393225536329593557856,303082807254484882779267842521732223842,36348613619248819020208301852234595,36348613619248819020188510105637732,4575714142308980684023291908966,41378651200962255605622576806564711,305741587804222453913786439643521487720,2931567749430452586125570872170,168821191800840131848027118312841203506587338117997,32778473660467661069167947305030510,2918332036073958453217871385927123748328304,5640263116311795688967749573707256285628876430819166098290,38944762048520955777467757552997236,16414829489969283978913743081716961676645405558,30506011845625926573037906215736184,36348613544294680244259755021210489,36997412993724048717548217946084219,3723878398533350242383841366909,163707095806940261822744491173639092439244040737665,10544766676478624438165159962418319496776630366195948196738,134470283546630348015702813886870229444198434116486,36348613544294532688325962169226120,2439425823195878592472441344927449115693964,40242836246231619437187652528804750,2931567749430542671314674815887,1365000886417707907529992382267904340492472791102591890,4912455596463820727671933408148,113561277333,40242836246230734317731287641002903,36348613544294975356125141701497752,40242836263157024156074383580238745,30506011845625926320798943149822875,38944762012251852897356984680977308,200732819238771281090624943554426344352,38944762012252443247225932884710305,88431287059663199562113333663126607758584455467938,652583508372738039732870895018889753183289364921815973,44866938387828230500183356050052006,19148842992262549350840910433325992,138253991962742876746046859520825103274,85507971509219776392542182685097958881253405594539,19148843016445345784024781799429038,3054519426182400787348346178359408170996655,1611651070329456825902422628406545120236465,180791640716103037802978328794078909363,34238985495088146722386423364817844,3644641772358171363418626855864,13462710013611808217151497037671869543427146709141792854970,204715715923878005484186006542571312059,200727545634048443732645679314963469245,6253333177157601860897260922381704842637764729232457044928,303083537579696611560004540344373089217,157129178440825475785569305188822543174088672089027,206045106109543777319787973784808133573,30506011845625926572996116450415559,29856945013238510993142506262533064,40242836263157024156074392170271689,30506011845625926320801133582128075,29856974738307892383735677410907085,24014917728420868575359661779751886,4199335634355046747838459712464,904032306555553959085484315401121974477038676600951762,22717804237470210811408946257204180,22717804197571378741176723944248277,36348613544293647100473243922863063,281815159054502161532197105640876184536,61873980822825385102004114349925699914327957525505842386047962,24016086405474498940258565040116700,29856974738307892383735682780533726,3723869935610413561348873786338,618771587533596297235370427644951485571617507766101280755446027240,1287202962679106736687261877917840783126101621098419177,186104252313358385261837534522327176171,3763488853013491957046961411052,24015571422416532836517127920325615,11280538132163766671033091220603819863560642821651993859058,30506011845625926320798934558872563,3644650234838872628229469377525,29856974723800044570455812294874102,196739779833647096794409754901029819384,92410168387665774227122023504932788791712350715015085452301305,29856974738307892383735677411693562,4437085412451604391172205089787,206045106139284562441307294615890334717,252563705030939839788697532302248219646,25962752089563983933305310782460927]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11907842914058938155326639143995549345069623143016178076139262507419936743535055998271153728595637434668111284593183513182516295934669526547938552839604916669014379734047037714256441798686211268103728808819902758816603658626358085225209604964576582679045764749227973332305126871234568845666490704506605548645054673576744268790651187188626458154078212891007872668909373453608475498147236372298162338693003772377165817446030888792000692296932888153551096595669332355740883531480078500934869475627760488664743379273497555742229573457539513445287873069918164416773684077104633972042219802737380860072425590519548591506900835447065945007159745863055614021838869102735863031556473849405578334392109358222059376331316389086960664838048218337519914129291160265147510596828146057112616822752890785558832645872814636440356225293769440809052022098367040155770764863804077366383506692833645757202208895345216978618600279907703872678792915812116715697767921881664503978363384049229516765279048362802230449907017072054951784013744660993145960407812717627380679252682482122260209960589618675386680094165165937857907543540928661844436891435934467609335962446149739114094985920926794562836675841832224864585040981902075758938721906335687314961524148250060349002818285967506030884601137944304266756211171832707509107164613032175278773050190004353213922090473015529374645427588587197489632720582507721531464635893399126727330398582228419815359605797623459906242109462296552118949173750659177776306696079196852427275737588450154975210542409428231487929851436157307359561627518008211380903940674414892744358992224644452792705212797107770864979901920578430629492276501369834547058784358083114850221480957353161489145272081098569976884446073191619951382237471975785209830596768033371298183867769063167785933746478826925599211343930788422058258607049695719835322363523113677419929953814921943551954905378208947329225197099150362688826223900733058219251769405895616108534181671901329483816093673542256158785427079984253007227228226311230421693977416974817566930203321176016105705125810668127746704973690193905165599058068405824712809593261676869287450147218428559958821412869222460496736028814980609275003563541457182013041877458838730997848754332367562075334318504751565792985798920886090229528779861655111718558758640487664066179649978335876161035593044335146247954746212000480456344512038218422404244012805933696051282416655286295060160729015898953302888647381782539799132170874768486814467581303998817871184375320926557706094641318271686459399871746447210235198096629580790516274430450496678170260532710243940275765602184026586013397830135567451012312205972110202387905126278526823433491384049223150497435718027588790999506049274146167824593048072457957794253257899213463945077495958092760488702796547981270762598935840988642068874969381563405921383507170916124879618958140282733612905803839492883424958254848686198602976245901352219612699617332609414008031904805354863264502857324488049206152248965420466275886968543380049055648984893823050399555389131673262460876700131234909324481547597567362303184136970971227122926029945022761720786405262141452798127821842372841874402478813624876678300340364167774812217151164797723203570185912220775170270582486965658619808115922719298711913606971286782534458620362571576085743329324259978036545331477269104737653150483708477418959412954761210678167893935737730959314480526833453674516734759381318251882815658961599924025151206649063957304587490336108075363897168879844079584481972319343706442014806402067159010849228781885746002642857083858115380989293380053841526490692911331551365333376634252945451290390873593104656163676316085108545387905603797243380848039722292190867878075630720209073825863897249860165323975662716769167587523729461317177108579307467482532484872298251169916818020296704053671727855026789331216024004405150028830847167065746873916615343768891611185317569525706588188991530640445997638726961693830555256533211585537021479804294212200404419936278857133809219157636427365627632064986856131065785954639653844921951099962710484337939165487251911641282986303111204216466765135527886427944194403860718686910513409805300234561431993173313640628218951974332572764360296277561718123557311333078222105412437162373313872510)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [697740538706280489872851686548603402652856782863935698281423279116,37808808427581106160151766300726288,24989711416483701102559725712348178,24015403004542750683297541253534741,1524566032273753859441949344028638220686362,22717804197571378561028340803212317,4437086614293820233901189403679,24014897915335315691232747059418146,24014917721167018437698118224188452,22717804256813466701143979221193765,25962752079892577412450068075025446,29856974733472189069193388112516142,29856974723800044570455812831876149,763346334567017546442542152883858875442926348600448054,24014917728420573355390289171452990,196739779833645886687998519554443842625,22717804196366732980586534314546242,2931567749135250637747737105475,186104252313359598467265745455904560198,9220415131473279904743260844288931987710562971142018700361,22068687851210498055109441380160588,7258737028256486555223204376569227172493001124297178354766,38944762012252443193167342312887376,4912455596463820795849171539026,36348613544294975410161736666747988,107672401642208914668847549764440535324932992090149148984906842,9188963373917519526957767732428900237021123675,196739780002075849433127916062397174883,180786691213873569667601768049503638628,10691898216637765716295054302722819947180240074889847477351,34400957517844730800042557158233192,3169277634155644630609611986033,40242826342710420034693485685019764,265862475835275876673440246468148991094,364229161408756777093303605253806593144,3723874771756197643273661879420,38944771952041270060529748760597629,4753998060147964961446329062526,34401264547527393171484336630305919,1125550649918735085047963709301205781567939051468231809,30505982130228837633523022038733954,204715716399240931513455381269547979908,297767842768886324823232579614715319429,30505942510100884917547477791118470,1005799587227802531683960924766967008064160680210863239,206045106139284562441289262626000114826,366884615009421516494486259503613973645,362235319068386079456444204658819962001,265862476172035466043487901105787507861,4536115777825355249546074100886,37159692092101738334143883918808216,21905774902143333542426947486848153,32291319492581300620417374741435546,36835133924361464179372770690438300,36835133924361464071286379633546397,2931588309728765365812755436702,4437086614293694133112160031903,4437086614293658086721343984800,24016086405474351366305971874010274,3644646608061449813135206028451,22717804158882210558498054978409636,36348613619248818930112118437975205,5556111869978225804651614344358,36348613544293942230364024766207143,5556114288125048972284382123176,36348613619248818894087720539559083,10437984803371554735417746909729934941390214316,29856905399157844589160423312757934,3723869935315211555790528484527,4437085410090421160731156124848,4912454387537965128235332670641,2439425823195492343089745482477069460214962,15903310803448929840574241018221747,10259578839124853719101545651851771107510686900,10259578825830626402348473134475019734632469685,30505982130228099313362727255839927,265862476172011286936547585587996529848,204715715923878000761675388690687988921,16414829489969284127477428128339126327112668346,19983776343620637429534239202425680615553012923,79661072799406498990828966677110565560937590920380,1611651070329456825902275018425158424859837,110356576607101797108096330946540970069349691233472,1643327064997196478836894500729042973174178612033197251,1287202963437332084736957993318950218541094544068842693,62721344070318981485768,44866938387828230500183354170774729,150883524122283533243702548859871401162,4199335635830786269336103490763,10125594672256211347094341081024692541559772364,751366040181198361233567988748171905341772066311476429,204621648596380969407063619046824943100202048361679,9220415168011133331587469989701440507932831157559008793808,4753999269073820613670762747090,37159692092102476203906832300872915,1487682986315739757719969397078522677585786827585459422,2945621759474235434965819964046242109560031,36348613582981044467807019990553826,1252389994361004062564640208081472282793189,24015878431547456274514607858029798,696981374021534851088436015905430244168939,36348465030176330114072247071151340,40242836246231324613532849448195310,35569376273392911095023,25962682755250377395092883033855217,329669233399483757381875726233933288692,31436873228929464898805,25532906195880575079670,82955769079,33207904797183890265336,35569088038618712872185,33208120996354283115770,33208120860014841271547,33208120983160143582460,35569592367010187678973,34979008379051888448766,33207904783989750732032,32322425044052719801604,34979008392246027982086,32617500755298592855303,34683608285487542408456,34979152441463406171404,34979260527854463063309,29665913599521821660430,33798056470364287505679,307072357253233727294453290862274778384,329669314667782332883919672374446363921,2177940749988112413645503076523699211867410,265865153113343558693827989165887198483,265861907927817856972708107699985323289,303082807244587407094082668942336824602,366885183194182940403309992635133433115,265862394725460220944642825349100999964,40242836246231618824566134962492701,329669314529122175530332284175172343070,329669314667782337606340260012271179039,19148843016443869053687161038673184,2482860339852874641898965727622901088752929,1481023850501630978185743650274614725317922,329669314529122172874001137560996910373,37484250253795169637294854692771110,40242836246227044068126224663811367,2177944737672099768393121896163227806045483,319034273459790959834652666715211142445,303082807254476418969193826381229298990,319035490701483669729015770895518111023,40242826342705844305330894300353840,38944762048520955777494148786427187,102286267700,36348613582981044305644446177334581,34401264526974473574346326309705015,36997413005813602061590875504645433,364889393613788043103894225241921656122,40242826342711010330506043954992443,359571913663755936890335907688634488124,30343732759337937568186120579781949,36348603698803543262541502466757950,1436883384420160010455079290629703268439586982251304257,23853123972658047252902515537188162,329669233399483753692472806723843364164,329669314529122171988503317254758831429,36997412993723310739679069849523527,30343732759337937730315707165119817,303082807343622609350298439493091956042,2902029053569712759541689754912435940660555,2052684265735050354737106734762742484866380,40242826342711010006213884897695053,38944752108731538506212998047077710,11329572003890984278688270790308470322282716351899646924112,297766625527204496146905902017716163921,2069001871613459173593639282693170227156306,32454083870705731396463146419361109,40242836263157024138059985339192662,25962722369331634455210688206869847,10142324025361441522929803233072474,38944762048520955777487551448225115,329669314529122173021575090150673323356,2177940749988112413645503184742046965011806,359572319579343057671498748664979494239,138253991913213185178547718289151759713,170161873905298689222429283449724474722,4922357907851473458932661785956,1393966071031919629795519808037466776638821,359576863403590100513184078665907541351,13266044748069700975496296356594199588895111232762143151465,17850580627670784019371763130013034,2337482280554747354984036799851,2337496788550026446072191751532,2337496787664582730534133273965,2337496788550134532463248643438,18256337764510870621719917417305455,2337502833917084354158994756976,156866754013915844637064443134728574321,1436881190784921686880278864561492281357029128970802546,17850580620416196084015860346885491,1370951390824673515656775981644890889715372583767086452,19067644053388833872621995821733237,167352598515650383520173945803895060270851409155446,19554421889920217617165332783928695,19148773691802555110586853605610872,13266170455844924885386896114501562305582447232994551371129,114991852791363937016701158514015606139,196739779833645886687998519554444137852,4763856844450421086705462908287,4922313169478949761892550808961,19148773691795766096273781121717635,3054512117051066230817012878683162127472008,923220863165660122450396013866393666301659421632167132783939523978,904032307313784759633854806460029714745058948582479243,18256278336133659118347871094150541,1481023850745009956058883831352976476476814,7258713083013303724675651048650708224424578444205553358223,93546855033419252019039353671930781261170902439315,136925088326930760595301629074065331605,136924114771264948431251200371893474711,200237143482908529048974384255157272050238021539225,10705479385620626995433536787543624029733164445,1679253699004284626604915870267971656987377222189421983,5546274849882225553863759467936,77467080656571704037645522419373141120500007212454,29938936276056856999527197572896169,1436881192167633232044825583379904459421297737021527467,9817716278360246721616934401742252,43243523477422841977710371722761645,80426731752325932217666325186945258927,1341088530902253856863361170127118591141673927380899249,27586265995277076245719598655739315,19148654842305228796392688241448373,24989711411647997950219589423764920,329669314667782337606646504786932372921,30505982130228099601593102870287805,29856945022911246256150563133101502,1679246391050132080079879364622315950503486706030319039,73926408748996565978676721271421996963345007074892901459203525,30506011845625926320794537049232839,30506011840787713978833449515783624,109485920309891782400688515126428916297719944818475863865136589,19472896056278242406129368826418640,196741971086609866008425444567721481681,16227710442316818661999646230484434,766340951287995183705614209753237778817059019989554646,19472727644450417624772373918553560,159522126326467698709087526930568746458,168821191800840131848027118312841203530778204542428,1889937698989517631994480949058040885816885196209243534937437343957382654991635939,319035490701483668695998192927736698356,30114154583264736924262328531346335214194423435915993072847552838912464091777885312511]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 656608504999958057029687848447078373771516883166528230253576508705630914507566604368777191497780844101613791675721173029051380940352386203741668469546338802717106188851816855641629162549040019476164888302649082032893873838182595210611579020716615991886625735489658910806241169305141675589942334053806036480082607171741563883171619109925797974389246114184624367953639572541879600598698671250155561647548076651530970777178965774173132341825869660758873635077230993684347279997844511460667455584615196101589506135109332591034906873425379252926197294629131985601485708337913833684565770886946542849134604785289733969063917025800846741623942139258020825246776347255718221155755336067567108696192661785841506885763199110601743813369285061260393503280818126473593916497813757223396392972587344508050623606717753677546456735148564995466698802028100609692472492917266412467020209149054296900654821346481803001941614614787810657707550701469133611995947696476725214243779583672713396595204711977476889081527123527979790421026600295934380389326121580079929928275452999917463528825817825843469248597628542672838613200563470659263472323437108058741676607767755200961877581142219769522876911396166839441068256942992320038856244546705119676443661171365677532809506649858417757745753299093126122031807717372645081322628056973442123369889924128945293844425010618533355652308808778018014481746530435674931258032064195306515566118955880322711773790786858904168543254487424862582016545855599424504615238345518129515233457692428737944180433767059742913250184570357370006992520589070210546074959719835010394233216483203041983055570460699507959633077781344796106811967196660809498146386360341685208678730565878310280232507272144673309651009802811825463725369624301759977367243263390432950014633975758552742443613928810759142876028282067672640382760996929297097854593194627720751623185716010028490436361465701645824071949265506484343761114497697626786368285268347850743676496650579022735109650379765872594725312868323436845490798266492002197479691526447303989624014031698502251284015176040566563391608897180280951613540770410743722821445968123710216764664732457687624760467594771919901082377420884353277324189797817811999644011190480970992312347762613412750597041720108686368120194016553186320022353440806423978953044840375582443833656829328651316891919396812548040337491410963413872384945395551185209805352132277981422162313355583229825180631209480138732015867150016576761898965583432715646797675984188982980531227696188529265421740350358498999203062212933252768702353377484650301801760183768856080493321790282023003090584602922651722176570731111063464136176681305222953440727198046959910827904262811470179299404101373909596922743041232767895455701173913990596443168462213409518796765491238775616109439153987327002184994233620474415669777237059872025427814152535765716859866938247708061236987128323117540671206696612661784022780797975933977043806315017461420540152920505115391263443341600354027384554432699444425004270518772888989966444583798407887346033201059321271354807125817711247361202399599984317323574990564390229179706175019661759849524039749290324876976583091913809086237381226813728409411240098149518033604439180537467066099877187007338154452732230534548930575533350655927720474788631687415991491139404516876007784963094050524680449160061044623269594129526451302366071408565553504869091698695852639035774367694374408691492302292322841623449403766868481460891608361209830841841696269554468935414830775258028840461825201267803030676319765407499582202373645245881721285670249477861397121339027590568430730259510516270156202770799766018747366431086502920207881729238104330291557226245363880329457834430586271511104439949151825197647597041593310372328072881476269719256184562197295311915682188028674205548740840826157975863616893889891329833287124536113394889134610227070645360831036948602269083121243016163648985619652480676628344332443315486672944450712175509393047793761469247568109767800915145442123363208338983828771542489291778633931861507094783497946901386223017776318520386403415468237938884234018)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [249909630465693352466323139286000244280,405300585321428013880505452507437526706815753567348859918087918052722074031697,30506011845625926320794536512362091,129132435132,140912934930180958468654495019331000132,69726994875986678416063275906232279720901925266607689502559936520853017990444897881965756451752351613,1039013190209667062998650544093693677345676234480121269214951792814441174357515551361267242902,766340950351282204969978311206607451845228256108779421,4463144892267073285137925789926160090047296138579181574070,201392078452777630903065320153860839353,789933791173124163056802414743921843774251327855612418427745408972,5051644133874994990240136027133720056542716850098651011038,571203542291105694501959354427718800082715810929075681892112668198743432363540563012734097249696741431287,5885399530145223125108325155423902933541626755184790640636,7258416750036418811924975904647993488672752239698776430591]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 474598305980710544212319691574218063313948645217932205064916869911577365050148701591337886915988918517437915477826538988907072633127189828566667193038192632517416762699394628821378247710925965085326984528574667053872817999779133015357994729642471883397820833890732802555763270755663379962049841296605354470899689193170621741705390205178798836660492506724534564349545253266250576143416620421232809938112704301431275280072502927672613223154753865525318114101543172296971603554058372170215844575198920739522078558868806821681458423125729965698072961580957749780174149396435839259113086124324401692024637779008307755967273393955075527376586742919796332636351125432926155804301772458459430356607507447117856763389300687338252320303676862054517260351879392062317422537226516951468348563700427410811287773304812276826481913633630552476763004140904674908151048794900303149306304393282980119262214322394360928870563375497631955408255067210581463503068282978171674899123542298880336592664439785835245376007079219784507887724076449816175220945392438323505402047599407417363308328167161656209554405444531079942101280407934260439567721206583549526519351633450839033895640748646488478483594536699199819784558202503978023240217975136720138646705534658200319017512709275250061485651541855518121107669727978901526518393843047591926009888622174251722486205074733422658118547544412396371016281728684363420247215488231177018492018928473521523358516995273032725793353327297362824481461130415059066759049840478414522894736892821925733438263973639498111941928153274520274993239197945755950404955487311839624876682649424144956892248041959350294766147277374283770013822096704543937935033943372606128827902896514617489000318773441589519310476725829591783811445991338910366080287202044959203053291649212530982183349578903919799520465663974507871361037891950519425183926155352987075807071112312261909923010233568938261056655466179243485588400046076036025377502619241844927271276871442424548139757572717332131210261559368549182902037460872295427785059195535134502577755292577533610533131342487856678899503656735290346470700977826957581026034709291126914872313372291248579634039373736294476051853168210020608052421723039163246793181147226661042539107079320576994837595160993926487608347056604119084195299545825967627283392550845780142304547938457466307573460327814086469710016332594333736113434029387315563616130164554339412099089738203996059266071816419907161751124224030813990500170867703022867830545977538696867482979528453261327153308698906457336682170193116775149894660186201291131833451721638386225435178369283772214191887620143380686999513974390368975456152450631123178654567629716892292024620545224835986615283526265344934983251328706350992817753667337355517972621003407564959143076882794063975952017893014870034806664132854689231467133012220122775290432347196092557919130391940844)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [49477433819485215646342893278996090121354925071147927624838615603200923666,29856945022911246148009197032609812,75533641056347204252364554155877777759383614146100385140021273,8511596054197592580073182141166563097630000012595426162503703935491998328468113171480742799185949,11181781959688009751710751286273995789454840748279859877919,204720584246881338859006714030102190166,42270324398794924303762783808034905,2941563158437869562961677031515,14767376976243259226904709573679197,140912771720077915987149649561845799007,30506011845625926320794537317668960,204621648471145757670276976315684636323324413712483,20027332450028853277756528335207060507527321708,2618967302579933246925636511798894069913711,120974352219143707451026935364485290167,231609800696036649528342710155466078028587853067105750571211613433062163585233,17201266128686773403024485774694611,421300393513686487224231548756512190906150123508207217862152853751,150885228102207156482906656400770439417,204985953417470412298690804401400174058477997103361,170160007765086287672575442036093196549,159524723336574566287133852779850340658,170161873895343182293655430615535393099,766335470879955213572967627868266910589378822551476568,1487686276389454637169330032004885035725842283152120157,421295773444209599723249032105434474367175414024742793964862151012,8511596051213531611416211378779080014426123772052554260325154537311206455378410730771791875250545,34401264578959464535507890432219509,18824324472458768444223765541558646,18256278336133068678422324312643962,1679244930395917617550144853392937194804968439681751422,22717804237470505995342922628995455,134470283181828375653503998912675338342739418323334,890309566889292531822620927005507137791729292006795555213371087322,28272680760550260237964662098270874479873355747790918849303872844840835570,12187125976182903069427709680635109462177349756123213306358,8511596051213531507648406356060730516126485243080112356031138645704536964262325799178453387418104,3105685216181053738180013396401922839559873631190994894086434354511096068398006923018288698333072324469993486105092455250710623787519]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1338383636331478437799997563301732167325554544431954872997504377642402798747224306871799885610374036392782510358264430930444109240779937519322141084531713414904373943920049525587468389514336161772627535056215997900235004268272554806899199604268921026367448452637193564125838840504732283371924167873141869731952064142959890941945703488233532990062804733928081901707874326074842763940232663375963140281743911173976332963912810594272047709250388259788227017205923392379556984880444544401791570088134939936795007196900194505138745050166074714678583837318262268468862289973513033866528661111758462911551844441015438687938526512910864073098677389486611008286484636541259435380316159082495448629372612985482825378276816018826059913349798575648766009229833890642764359131550351669802713697943613447497885424477436197507263874440421584693666450676040635656599393222809684264348477728260351585407484721166409898347224347826986866864170970849755419830662041665496865999546032738101665832333807499265182636280792676345470429202682594952988350827565781838459873266115761519345892710628480492201254265388401749791585468341514746439886861394677753963039051730453885744599494275646823141457209335403115748246053914140532635066257613420768449127016075577333518202845878471010757887595855290815742425126036774768252222631948941807385448133009862652103220156336156895306142187934095537311718452882308396555364892046166705176046880742037437578115533579521112590297480550924241035625771946944357803336249988797091076053909333247414510493622167679150507341388330501909927069864205965464203359598696139955420731663562103068802891003360941434182512422642457161464202488725207512092678701267676929392858058937324429724437602950443749585008513072293920331416828243979823571552109752457345924035690235022198857227098691310883587427144698355545760986163951532647757071343692378614232983453687350863258702904639373863698881837432937372194546314852593229538259381371956592754011395137211425709892914159466907183572940253425415767789415113681875150172480718540786375256202056816637928383399407005848924319631619482947087487861723252078744019486319863129115192628682155007192811199258249157348795142687679628127870664765568525666918708417184766438232573855637165978461932411231927575458758642340926269323435455529280440567527731834197184780957777359794070231219094180061245751031036774532154806446697640819398134665930974675955427753161526752166582238090916835181090741545286122266143385868845135944930565338884909489796020689456258818323976722394278853342214936814454589566682627974772361871265277247534661003263350571928819677873751365563492659319666335881743101018436123076434698343881108083756784392822958760746613765700750114430897421826804335807377494021730327402029757829763825940070487354789480812565194402530748739075826336865251266398443343378921009069746730488529772305589013148842588253556023968329548464775656196014620182540676216323868140326764519335100185666407570222016296538502272011537676270394935200)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1393950783611883977854961485662001073592881,28162360670307815959371274220991254677483894438177264085017849007469861523,903490676083671526872105001891379645849245758577994903668671486612,319035490404370806155455227527166532265,319035490701483669581604053445543303850,2991094064390740015298436864686,1524624528528546608330821050377145428482782,1897347488296107262439148522248502427283339942092211116582628683464787123791043346,8511596051213531507648405582984254897460960346094174930747620080960451860755392471821276932053782,249912226752828724531545746212593113879,17201286002218911280770969779346200,38944762012251705233330202360159001,434248607630735668163702771507443316197548206686327960565430216312549324397361,6780107185514613567791080272236085041657584436,1524566032273753859441801733985678874155829,520872248905605831055888397276599190698786804893948727,142244597072609840713368272935763843898,6253255337212479508871324446943279906357333283596591536957,789893615784850532079376182825975137084633037191925861163041495879,38944762012251409959220845788896072,119640661855513133598888466599236901787,17201266103293869729780190409169821,72151925799181246251046550765279204416561086002953801388111491877323074129477559335233470931666360020387150011296,6471140892631162440168228864560180292240706874474139298476266497874866,591068576146892769288573319420756394359021223944900443914873499335213249464084197996367007738011750396095137738497008,6253300246235683557016956422672682949951927818689479547889,53008863236177001812469123081165721641454235347197263501549548432028965886,7405904491031575674914070624091098834140259602030955600895]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 22729488504002404856843294193450707342049530074919234548545145201036232376574336239391796129762512163063544079816573328872816688733479939211213152709871326697102356550154525425276669958645271696743037845370662427121014109870838586484586203041393503780687218165853991966514292919200771188574168990941088346872774196899541187987640337842434386650471396424971378836337733805403374348286430061571106738847253158994841782376316286364546894418132146766375878655195596555955419121808092417348852527044047475414653303171622083555704717627750572553599322345409103995721233689622149145760082781839124111910043459786326186462189869874533612583238512414021678084951979925542907264603405810922361147470103735240786004749850461261272983042236365319556371328368207880315844026672183591287994281917426014482913423495935780254181041118814368640259391058290955115754476679435943972043994958569793260867555197284039693607903165010452896266311707633213178968284739072727228236503241122132169503541671914129376855655298702375042218262071943521678377731170976484293013657758307011049365010372367587903907623615744020779179845831647928823153140593931931482235110736150328027016434242614967159858335764299969272510743699737531087006986911454358056804435668481957725720304538725354715301969485304646462463498313284531176952305499300340741899205575651716683633117615523077572515663632874202365116927308669735940105585771034205396130509019337386185908567926837861835886950088047086422878658095192012804635776751873609581595194059298496269238671299859137054166061235055472760375620030312653743572530472731867936745544933505403927239120737285544242531410781681498888169913405219965049182193959524761332993858994502441244618148978904231634921889198871014575069817480281361101161903706949869070029166278275545908851161761827866906470340037147502366257487745523452693640157709948440506359270121392417546790908689753562723805376899787520694607923989156151472462746573825324131171827229795375653757922320781015380061971129904979844674128233628045431005924959413627573205292265562925605470089928463898340731252690594097740190257188216334353579717776532178089225339674368235292308789146030393831371151880709255986427742167540961314751032128494867552752020189093595664644951230310705131307694427552782627336805256836019758661768822037675189206455184763432052721526923431567931391924428337930022201206838533620630190760910216822055573971649878928878007659175910231536352040798793163952911744406826600006236582334790622907898156290434517695314235129663904261984229512774606374165438177879057536987007593461142741845658996845566365214817573937691625230946312399556834719531404897317785593193557836992890072832603159094992313839478186356613070462391540612538649071705296429555811363944733222047068130210667833958048920900327445998628049381177094495502142227654357984070654588133577703192601003647636833161905511252997572019170421745123618342063289298947558784)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6470808497697525659752612387196115909194171968211856349532308200070233,140912772126181487123359212096377625907,30113265197795033921207809301316004297403675334057926347029500472150158713013794282805,7347475781191328466432861872230818751589187660861839500650738136751424,11770930717468241574808851581508724953572339370543540706630,42588272134209570683554629408496547083131346939403654312074579,22717804196366732980586530824822101,1039013189845401795367236928756854555532010592716973831556142157407807264503383747790070979926,724429103503552492207179970749040585890406420615634264,75533641056347204252364554155634200642194973954386983901502815,329669314529122175530638528949833538912,1393950783611646293367418692644816489651554,1393950783611755228463360477502167948303716,1393950783611824577284814720853102765383014,1393950783611626486326790126560417566793063,1393950783611943398976847183928390371089771,319700104471595153943091194796018605422,159524722742292014902809082823841160559,1583442398240398504550888891588719260814452773706014067,2783106833409340887774589132151,1393950783611755229673024166879747115687295,413057803721021888612820618106888503997050463080145119928622620082,11500541033649839262693967023134360372142108133287235526093,51427927413588259894050189672229028860100901342830879029435854,1003475371490507827579844797439531886102885290928234303915615724368580318761488562458172497911102002273789,249905005610832220042181437648439909887]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1539277591305440144691239903896201957662143885086368677623034072847646740879119197184538653234972673050294300490675120530614846173474571755242137446419330353091926718328315629309815107110301735117342110131004324340433228009305771829993503095637440502997904477069637575168471799652649830908854364997199885601563158084535370685303368480975466341306130899023022000512758528445742212519491729061716409395009395197375056658880045550177442328248407072291910226478332748510403964851472078514326111258258129882478236741239119172913023826692814466876948728621514557845281416183321043502584891584202401194021938664137872247943757445299155901139528193788704570769240873028700055471667789600314889851107973858705367166944702060148051526906272195685844163401611875084846110376285815255767669227719896078831299961777749540191677145630469205753430731419252210419911119058016621604925707063896567969685571729893630215281899132959674792416756985084670552126970800229986653629783498767599991983088179214249388412941018966056948398665826903063521082463498266157144833451608339262689096777188825159245780750572369748670467403308688973472145696056397347154801789023764087975712259792685740737204604833978166455322977730074244606239151373480304901830097757507004171548953722036956833114239796636868750873915535948836049204586589063453133956349703497837151670955987395281287970832685440466074426666381107646413729751372989507796914593971660866138490369476558772182064059699852405406069585558120873526850213029431703863775813748259529160227748761145099529774982960751393925505494060986505784963259431694565678886173513659113488975520906604864896750656015858142260434102044949190825790530262457387163071837563523818716213361831128148314669312609321862882893466460651936609313107080238993676361477647659931718705864564826929355119217829838961086246927480377784984507270486305340041989669126202559683108498700052472641873607401177121225111291757028574346304298511793883375109336773345218061258132485392883172283180435235846011023282591064847712849741072992808360125363389800610825191934298960148676148915202822844402799706293602628952994019784500791750152256440431017288631751829658904223725631664260292882765579977777522054842738345526922018791130007690187685957831157891285388240288703746329611515668720467639018321088123063330300110016906126499533408528793808272152583930293546985718040636390586681745865994956348859006833290588467801190297358590291670447887436855738854387751026642193818080110736367464651558881700608770843399318215256738603884797158034204070916091483506438924708029430906033568379822989621502024469962122859397892166146179624710795856736234441196250779668158219234322289139442692212863560347398043105216448182653481888935084398760299643300628321714783637751505677287194280116929918418377600355487997390237671268523965866401752412220671218327525844540594611558590550334821082880167332175088016422931024260)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30505982130228099601588701602029057,22717804193944601282332836420132356,18256278336133068786508715369537048,30505982130228099601588704823254553,51428270719531099831275047353734425504101134256140130657541751,2297891166231496493352251137767,364229242419529988226137512517122498347,1393966069733776082056688361570970844634991,1039013189845401795367237009641632677912714885997824088226027841914117658488145063150123851632,30505982130228099601588705628561267,297767842768886324675622598228019945386,122494552183899881296508594398521611082140791996234010459169330079290506498208505775745886665949945840,3723878398533656491556548157425,36348603679460730148707435671461874,6253255337212479508871324446943279906357333283596591538164,3437763481376562140677587791783021190605761548059798785585473948590073,163699557986270477462513358833306847899171152306173,19554471407520608206416697035956223]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5058850808798554196270834262147128631006008494009887023131392418645869889979014173965229791749474294104195631957359327975612465848899221589075094743124497317146577381118206210844153042753620774750677514163144309866358297237096945912732567373220560366794005361194158860261309308113115530615753290644383085454475649342556707220351105086214874223029483573715824600402338700652958529712182297571120871022497843810235186044130889142806062814740085654091419147965801639019048233620812208524623224148589314129353662756590547140219569553928255856756020638404150896940761770157294422482346116270114678376815345552539571548456305971626133687553654423037736100731226645739781052327164764370009528978965912126882222891612976224344046041205402756363485859849369878812105207514294648388455031762164748934600439641542806863108085851873637383284410112208180409582688048180593309854738914863217636660021278725076599904077875724543016851861822470484805052402716160306853980422449137482911510547568621674120224870502994467124057665286547742788762956489040002196077079387903061686120336931045833851482958836640958726333359783199696372242381138874249214853545548051271540849224442654405635363212642015091071850371569802926924538060772438122466685011943103748047127332631217410029348271025068628426528585158824532917497574975192317545397953271011960254333958996414399935380335575181470396521067712720213219206426193328295762825526925655067022118552549954841424181199450360642128544287470214531446605961860326335657834568448537205037365646639135886457586012382763817168687550552116672131285970709143191521482802006175059308914567790104403928618408733110234344131194426620817978624407965394096173169798633483573834535339672847068887042953520696936352412803406896438122274443958016074772894952619173097478369477183307506352654936726871872674870472690110635678604209514299797491578699756784156809013746596611800675908411769130181424092464449448912721085843240883759549951462035617754020308661063674598619768587906014409987313362583067834879897150871709670904697472573126886980760559080821412235339640352812408195183331214254779325010196174054005360416781085934007410950999936660927499387314899464076407839895958423647415531083233810611963913022158210721361500360320137328901422401903041373446550904435476994912489556464318357818176709942978261713205959913426719881120740391921901311410694481852001682942781817494270703685392977189565560508442529796933542683674265830368564050242700351282705067650897075701466816692552715665696374056176151414777067382724417539231790518151910801421818459034175685368420935913091803809112029235701877504294060756133933871521112380737537717361507821238272365391133441530409620399685364668113749864288784130996822872470401223820620582991854728649992577595737158137241710508374849322719363593602210398582639368080655958363228496156993914272405374848640824352989709599390619070209594897971957151913402648821196942218034918692864953700363275472)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37970849813664483375029323817426947,1393946129366549720583935413966923155218552,11419206691770613081462174756345092369017315449,6277865077701895184145350604236452881977040471146432602238,319035409274733599146031150739923509413,126832664776050023848539664154889472110841136806271219672380634449194927245516266153287863,140913745711578420824692271570599321787,15578673360389326224006584719941822,21410103892202435830477389065510532179835855043,1039013189845401777274170845718455775496049404640506143671756619600001288555247470228482924743,3179279078495198955583523266762,291121621571184394468566798546025259212,364229161062061034233569065273479766225,170160738040829984087686595748960674004,1305097952986920271863353293975010547155828300413771989,170160332283670170573570653771986641111,169496123696259909355609207285909922009,30505942510100884899528681235128538,169496123696251442595227253387154694364,30505942510100884899528680966234333,789933791173124168172593428639673435257831775408306315015282434270,5199499298584370930953417957599,3179181154470630322318047224032,388386084032281579677873940892158556379466326490668712815772672226,36429733337224496290803960713224419,394444524667429006809571830871533261458836071222206191926849510065654014255332,29857747258833801269723975709630693,91601157825735335440541848921037105806478285207466935631585516,16714607144068501486533702535618800,673540711636146600263127082817504190519622879131836661,381802659683147213285575246333496950266473844217690279511316865273,1382924742943981679972452928309496989749894935338393851,96421800286085924230995525559885855511945985637752634948034820,2177940751367316266693816665352112299319557,8965841583069081484818366458791246500974829831,16815458853089688723569809985718076696085143820,319696047415149344680980220931817971983,5278692396346439946563261833490,53008863236173787715722197111013086682983869730305293963208125177685090586,25962722379003040868005932969009435,159517501897453097896885473851262935327,10393241722937196169142727336591960239665619232,10393268966797767520493662656470711136468640039,19489287263743843650638962037687516441803116118196539907577673799620939385473438687572,571198620509695170570160791532387580189709271838716447671456342514204041566388259543167590863387276910966,9456196609337557960117128061051062812632785273,1154320875163365297010624036938659954205052,204715716112049727158698142856815059325,5689243104301324414901197182671539243691273068939066319235,307072357372092896027378445256565039498,329669314529113709507766067627094024587,28162252819000807527643263246834662987441210738311845745365647789279256989,32940435831687445941297948108890526,1889953982473165119287655852763446514203418177174045996403117598192676034385650079,3723874771756359772853804769696,136926061694508275379333790115185566113,789893615784850530252186849457794531139206408911194489406955823522,1889953982473165119287655852763441764055477018990439811082307686503103794262417827,1388506261765469854277910120862906113958309,45200184201774238199316997513952914127517108126497496799748530,17201147286443001844329123433718196,19473212916945817529868936763187638,154872262983045312566622359407538512313,421295773444209595338164208180760121059218824585890254266315678143,46606769980852931309219869572408299400427219527717596894437826,231610794736273003385153999636252365228918667958439911414406064424774548431303,131243588474137589312346776711980148803113170008626201081063051521284049392759921524318602867851239922,2429129441731013763850662182019960950494574573388124101114751301573998114634508044077198386507893780353440862950855921206128619823615]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 84109677926194045668114455800161420712902892494334924484855682983546053428935018077180725895667902562376501082780159267676465741217603925751127172512712004641648349526873371656370359650017519136923180595099129961359541389259517398260444755659048366251182390367621442218769698556909869603688193713301009992554194042788194344089215519779961397307590475654393767349882315300459870080279638897478916171663339580345408919356787754794801735377646398682795268325080924063057469009789357706639457493316006029178552005878605099901685632637986450404018802740338762003063457474187255329753690000045244910652265118857814067613283525665808919044867396961929397766333604334622043045947644344540842322234810053339389625855192314846966749346885239652226893242823149133171814221267461801966024152357922462940941447269958245233290830478291368016191997422944651571538806754076858654395332804229344773635413703345147860673048138658761140407129282557258325481351508992664541021196629312744560626181125067164019210589073629963996131106014237800532184520413403410811197064419458381265173861581000040409510596038217185654750803416209640825474007722092412501409933398560770095183592743705436994461751124127495840420390103955677182963646394545744136329651450112398766084029472450762930575639503028397473168957319950997933112821205167400571986691234111681847559319737176194318322820533504919456574950545356147657419740213435733861592964549886370111688039650509258951978119444712047615907737324688058022453703662102096211981077699612964979499305231810620298396803749082105658721591001689692871595017436635296733754115269207938714489662815204582006354922516848926606117225073223028097550409841798831585537179323871710410057586467457509673808459707052491001984857655709998747705920404822771935517642000880322554421307132824278745265377502814061869126939476453132151612645419159059931822247388983134150519475002767875998185329941079208167497020462684259493170587384150699702610461581017845623506644540455316072813555212244809248376336822256682285934101903156762395226909403680538514247410455278144778821852106200679755567342182688174636798560541610059278254670365653285049552413948555917748485394881330950200159518702670706203578421884293638333034625349111146217526833801951523527025619580745564546173143914745935520887558716119807310004484853030832065621927639598293020430558409423021759568747856865325956994703711645916444812134423544312701286781275317323437583770665799488547182081149434358110358545702126978153929513556155421639143648145625927932830146041027101945316502178549502988088105646232810727123528643264314551806373561511564805756796827216402981810956856685436901077696780103000239412468430467857425424718124059612515080302245843847897613651715218444915906350257376040800951011389439525173907583624182618038042893727997005267546741605534318001267860314309328330362911951427870580914237522817001356200244043951659088004314761288678048506618037213325265401475115512436515102953196641789826564355370697408916603438129183632917379002294333761550927880540855597297525621194314849225317988959949)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [156867808887407513103613350941406372365,1238086328902671301459701244431,169495393281917706083164187352264974865,218945482863198685049659918305444986652905408127023944910144064164375938310794,338973910638288843731310175021873177227,11329404393403074652584293799739934861731461025953915347599,96422560520611636726017182893695996902468488025340302062101154,700482399175885653210298252422379993181732085902189240,3262528767366558662936972308269960930189603386815458951353677677961990,141578684861917543494212716291667534735,238730635979722008403618160690780600058800609404915207045192507975026596512027297385128943,19472896004294431820426746929128432,169492878233381225956898933133833413617,38944762048520955777485350545695730,1955681369945882692842439824079420746388204323623527416129378351919864771170640486553817818105,87771946854636271666958074662427372831377066355032079547027583777299167032120860398571976311871939579,1955681369945882692842439824079420746388165410411593448289276481771814152830728925688669250556,914786015522975078915877827781178136568831]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 27778645124183984991887322477123584160419719705672284746263037847800188734630872054380723637498165967521462912288257329635215736547868802720802476894446502475503145323768578897457232104099672316983338362324362671287390446334563397989046893938214538892361361778203092094644815941370546672925196701554961295772718398754579789755341816406786404160286682950817455592624454202536920815002191717078054630717256234328893954888027001864578902454011502456441230250204372858009474740441967040459257858108629216479230485880270080953338468140493350851289937074971419875197534644978180288685473122786830203468999288872120509252708750137327901852141302611428167834017755638404460660049429219586958104068357524644896572071914147248404885105919922051822186598265352803485574075260450259919669035993406113811304508244354114998384760288685650635637423466574678243225550974095831690175172430092736794535852948743686037256759308558724075680718349645712401932927947234619644612320812599622891451085614879208184852980520835475300908871091649652769338405192064066319554336500650301204142165976482380588267944896082587619678262068987838202985753764419642157172800713821222248011535771219180684835259227617997753266321947390787965855758066732868603388373279221329134031815989885995420025190240606277091119427347890492943175597466127019331210255355536058616170155882595616591529197282071539712785452592077529558247416641623319204340876473196236482671795713569207148161437884107906476924192478062354850912561530718635041195279436949311278965589599771008633885881715309990871176647784615245909370013174256563599478182581014074777514204962647531799238338658301647170539954718424822542769441745158423925803677721943672699475575666081394502042555182108638228063168034442857070443281512122317761797195923438248865732188026986784030515556614845994697139577978702366571393788655106760658957152084972670995036126944270525436543922483253668619941878322832924672364042903733918191296326344084907747551888176383022626110558531123328086862456347815589541960050060975813808874995988651949254157367135664778350918091696432232791034312130089194400802408115468115591626487815395476560704931731716520627483686559308740049017067897715888409781308708350768061840703836567919737659376635337327623003283960789834748143761844631008099412003862456436084160139811425803062484662442774117577618997427891780859713772195372055235608762980412089848804420882458580046104180369885132655562417344985671025728276968583108010544284063918540379409321677499188555535509720253403441326926872339364769746022196548497904488394344884534920886922918095714724630951962552889002866134509304173415238775230063126151076845152206205829482358203284875289690706442224044098987827930865168310627005203160976603804606963899258612718807506893443902733893372177689741693765448705385353609274312361700)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10385831735697383918421903109891072,571198620509682948354667086925209252599612890986164388427341861070609427283033477666328708416148804772883,169495393252201097854291286669323248661,6686488073847093040911031620083160039597643847880256550606508917367877,1142339819045469264429216549272657740527135707971546464497311169420690984696512316993596197164056607564878,1238076657496312551606000919940,238730635979722008403618142587819915330586597950633965855624570528785907327969839561155988,51227060041303093447409706428978271416168444565043086096868766,127330231023929800560812519002932047148084420172028077150015552789912031665304846381196748,127330231023929800560812519002932047148089170319969235332566825025525139883406044143134182,127330231023929800560812519002932047148084420172028077148960639704715228193833804019901927,1955681867512130572618268673392005966656557742339470828687843792019910763001249290911937045995,2662071615529654062447346041163142355868199255549926255615440486494738657024737574965059763973527807382506366884999464738319147476479]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8772591751438780542785236275553246940786780187936906283164771785508131227457700840464059487020832432255629613461540941145313521873522919593350973499979661849509839134907759909092571938533549359035563849868949547853147253564279173147437938906369413689457982972351551264073140553123870861584950561902682174401217208201050756072414603210871087949883809009088564610034604587725364547988291982656939081197984482314819379732655305563041177861646143180027043259387645876724058381591280027602256183030941928918946139588444931164544812667891350572229625701919162252032185866368686293382821873446114865618282565398683504701248226797220286739520278614542460885540404584587147061254189734478371269423433012676860514136984826906085057472910120677802418335279969780442225608347902220482667804338962146553291562280357509009184997023923800669584289588931407061723394900555403431537148197864215710956282414376933878337499049307619558268233330313671829728972516523532044134883303826750862265288142115531607719974047555972351044146503994978822308059251568105063594865766471231033382052366428448495934561388633400258037503258186605854511680363720166675993898545959551546415204530711156666982676896748339304850564627388420543791548745807431408656717439900502237331743679421691089490914720442279166601951423439691330711855639279775744762488628298924665783026991271282035289695428299462627732250031865337484960187960727545940250204191023047894077560123124842975478263324220157549603508836947030176243296176507967381586413024259178292452551108255837963461534271311931490031077940296633372505990097113424068131411782823242133331347047051210567262373789441098648325756823428361408631145801197370294788769804501445785907603670928902527910794028186497591452068029274679816658551070415326445837241641451882739993599073303014286517405137693850955633883664000186176508714889132125761526521676152530551259773073564106190100986603824415821932632979436560817900344371003079126542127595738406589554503997917012231950962421385076159622371271392075792871381727742253373728860730214915734260679697297395902620443011805071517436840471685525401128615213087763574240505736458294482974156464890945616450302718139576268497671442173180977757154938443659604573525840732362239228258941679342104095203550897836510093038146019422339497459561727826669716452875762215577784412931950985835124444173771364975134300337248922289171196922915623724019168758839502332874121004902868403454020259786494324443043101886035232639840940057375383086430576623762057678270081597890180482145571007153777125238545138409597274726548903827563840891779555110634495488957022827514725938138916041733765951218133247966307238150794781612370311451094180387244180216525764627808364589503821050518523640708427754280751329737481610945022208174950554614021639438)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [709460768663289475738041495536285934441391732812260882,1889953982473165165364194011952158492144234363654966333235061043261347488434595701,126832664820515998901135014692887821521186716778057639397499742011862619421140495846451115,1268706265331936309946288515864286535886765,3179286331607538891971055364015,126832664820515998901135014692887821482273504844089807937477587869280096736128430055204835,2183392581046237982408502998091205897398250,8511596054197592580090373674074066374558768531034355996275249684253938154027484113538955421526012,29143457536430463452846407243889814870407397883505572021451084920116223503905206151167]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 203251884189603961177230644975846180755044943301572714839302454556330013791574309353324519199818251109907686721038744933058460404408041335123886279651862662577092349062580311634608269602661428428430001145445387725104809326767520389130165255246016058117300232256663754598581428077115048342033141377055771073909008205471529379509148570557908777969328384457084713756857200913601085106841725516582990446625247117690744773190640862679890020550687057858887463423250429348924263909452532648337359569785050590632070086029298938962409526866745873421033956079785987252605780560898887884821942384863732550193582149054475463598895526129852144935104923601950470283710104461561796685279559954420405167135160861378269668482174611281108134923473058152489020113349889526305003475960354413215587159391981702547226030307028780979254225800552041030600234985437894329969923989309481685962475246573015372706398515407541167620211927679692419905465277309341347131379407044487418296943661920309876821296812532578938017648752119681174990151206091804637654600604312003642706285054537261928931039514841778379439323565463638353840202859384489750174577875607822212629362683885390479166121855541012361861544038337076794752937106282309720355202398299493815131673923381438150586038138523986654954160071486987735223061708778118099283685685101445132232160433876477124443067438363537978232236304496638307156926763443948863173919048349922447505669942849867254946645347765550647264099536272314567676424641208918660840127057428794516253774919782099532219689203553112330892914936044766578369935232942164555672003683573328524288820903695993275674945994300450394323355230710437385949838432223772905128988315113162228647188124406545561818671741301249327180213626339104517567299555135764285835354651074924750671207659931873703866566838722111587151014184139477884018461027974418122755876577376605192556371787184881765171254440641142717987622304156784409772263802505036053593969617182912502095682753349527166891552861134021159699431091103837920371118304863859909131746559532850655060555208206467031797283608692464011413825204330310356685079089235874924639715113673959954235786543359819354075132054454361400110086521338046075383052882207505851637991291847244710813408259931281791057793161783391751131143728395271196503907771769707858673320150386845481581141593110805249940763245652158535544672410962806810986684427681305082776207667126111407080296371206782899606680840523155982369677460544797917900345516545674806846261953942020472899042180167981523955759884370705471137161293653265280082347131759155555643349859594016901811002661521393552793402460872389310289706493634264996498834170640035013123756194800564312860712993292250161911327647255437975633736093377234557580226654823184863667450574227852510626276)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1306817890426992268032600041264443717855423,1154371390046411836396876146462500619561153,169495393529532312227237550997992220874,266530903510500866611869838838944344283,140914881526511388434438034954111985901,1388506263793710804966800017307621707491603,1165260425787881867227999281805496555153694,1094469065802366710125348641449952131164448,60127369418424751416024791086391930255580743357597104052831365387450058038069018645162314107576187596315056777525,3138925056327962113469850160659351575793254524898924570985,1889953982473165165364193864823599429807927073734765694502698180537342716698274186,15482503024420169034663476140634965442198472555875302439514154110350019767501659941261,1889953982473165165368010784046417440299307328426905807275414530169493080670054801,1075147203240254603305670678400301523686895538785699599072360323033872266185361693348065444110977271441909,51428270716522231595700552069547214875316202443986272921627131,6039449353835453159921866444782351226801236841337569410335222788565503]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13364486282331223468682198202861585543027679335417766372035180885575775211217682793788971767442094087324267042309891084322354650073584360796361087280596880503575095924051910440749552962662263996283087107490982375643916754293739664413912006022741203881855896976749568972605859752499379412692395412927442794223981271020417541544635062169789429865196243711411894198335500388612111673753724479920969694247463991816662701962847132252932013402410284452510298530373868660090872343681624905517219404553073813086271834727851766492453848591425939559534121909997071480418079522765833218854820258215820236428100742751374052782433916425305994930124518183434502715989420280660105342074887004601982782771777971793211109338665277484151832382813700933231409526093507605942905534595998990842533376458969838151217491882121069906790562435487550566784028265126324269113523649758957028080309164307729370415276962138104148296156022519846996409821503428013537829539047604181121834455584231580695340580121473732130468895476668716866066908304635112703723760470304000765706403317846410705393066734222632207608169160714598011099154909639034349707721032008818975653390094765298836768409659202307033765694654710407980920291198717354624803025655331804862327567308539278051360327606087230587670755332219874378313249581464024207799443960076469251361716080945033318363220542500275582332611758132400572121412079341590970221931689312551835317534632261462459331017700514247833942682582516109519088916897663816525860568617936119751321895018948289562982979831826075747931344799593627923405985836863770804521081384141169951749130773924266882974395854495885030318409104023291753223395527741370897136098102602034666891405622060176028053409276326946769120054846548056652207848227799175287149361732103457464277648755166837880730726894135250805399977552410957562248746724841842715402703552343308491664394145996452566555957598200383747037067098123053227886738919201620013045961678686516606237102128173465917997740404565115049568920505818426511403486348467702712108918299894971394556630632463833571638892914472902073364402865185324644652921387714109202690047131447324738040650078768533116417020812559037700418547524183567957772618498908485391058806550273507606323685649335335451877670083359867535158192920763025670080345668591009394065688981146926988823654530819038139031048179032366566415814165902198671799044460361579079318259629466311705735947603865955996589099131328172465073240084077566195845690835483307085330719858874511426984633709410709624681816799586487596061942844566844421025043996280618871631607937224364768209473748978651094065070415929884682494655600518075082527990188802458324426085108758539160696290098407267771592369690000579700391294575744411578277429763258192918129074133742065722073591421370403400535843552987690655237271641397383860117153966255860818949185212348)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1889953982473165165364193864823599429807927073734765694502695228734014157276424830,29141923337368409228957296613136830017076401893110519724584461560613733771158797527757,571203541823825924886291958349589828239750469405889328385809951534714510966482468207668656421261180775200,238730635979722008403766476604174767038254517612273503401431903857730578875581595086072733,238730635979722008403618142586614638213661150855282779673862312199349425232618518508317604,49475169106615612765045619644918437093339816245741694492010827998716079068,571203541823825933342244230990335532077215696615346626065654807904852728251835140790852949437643168525292,238730635979722008403766468371027255909614932286062628568655458243494471156416884865346559]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 588168297434189125591591880904297889359693156242847649099690175509864070110185240703933459519572679992558510642038023425597967378086852052842152035920262415635725686360102443804097216131119331463014255379304232950304537568152292685630503417448998633891412428735442730056472750089582207760014451845430104368415326219165410164615754420659896331272568081584857937588182666453821561117273011827903499905603469458950384318291335196797287114343443397673120146355977346021300926596255489805160365938345712322318993493271343250403957115449064673818139063945766463295952221891746644260397870977761630851851954222046957879816123950417464913440373423611647748806731038481342211173006919627658120856718767612588202307281857870433538297528264769296269705318818195876999552268637024821455313377708235239285617137488222716510858410990435078983785901353164390365064001363973073670046246989027277129334278696068749333035325072204646142385831535874753054633398432179117093788262734715019249440626482188268894124237205175938396079558623845503811190231828336650775191842781422988840545835074172576703724270476313702401079501626717202092642433172021320294180298206217718254231009159647219940185139204207595508119829073212731826703602757434595595846707507477255274002116673032155834722839440818876839757852147632098953292211052126326092937765927181316763278590468905440533171362460367953635282180447347768315011350214396002234438903481462074764191608617526252113667417390207214373982137157832835245170264053253669672062856850461194456638195676525247706681005319893921516238799730877183265195954062299927803427167946327002912538277711857717881942240047711199506970974147118856799646637714405050736739156861691942079371121332322633515936724177952086794857155218669061279249304411068079650918119065856005998194832391813641892708754190407155354131644032452461975207186025649567000810117365217819121029697679202604577168602396787066949795266598249478718609750329889052040386863125327895626437550826283605229405826068003884485384311884190177033026840409343783670338838009682513404792785759377700765000866978402315671257773685397797256537159094269364381863006664028484573155575999744307948662340573001660896344567373466130907694040123638851946034346423475609718582251811292126703708638024141262171780001387594041018603568868496148338400079805825123084963342835613934259505978623977774388933522607168197754800451484205262667283817454508132960529583291411124708494538521508356740774574037791165740484003600312734899645123750317763800544429238170079191511139005511592486474547054689085191101545403322549894690810591183497548062184778042392736425136914707981866249481373416910587751096896751978943883289503872169539912528582051339304803764896702863066397910651315579217768460759924288985578652167317632432472188417214093)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28162508941786961544848242038601683155091971050304283433281705954498423863]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 56 s14 11264 (Replay.Compact.unpack 56 11264 1468826122751146074272958133353494975674481431143775937497894470114263875346140868242812375240900561741167645839343414684278307396081899926126460715009711572132895504843474989621856159496911865262663195347580542798225026468031534814226581860866761727808922786002657939306994498391343258736330782697957111881043910)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278495705208395851718193082121541332821546862251870781448 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11319
  rw [show get s15 11319 = 61514547676923695490278495705208395851718193082121541332821546862251870781448 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278495705208395851718193082121541332821546862251870781448)
    (b1 : f 1 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278495705208395851718193082121541332821546862251870781448 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278495705208395851718193082121541332821546862251870781448 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7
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
  have b9 : total t p u 9 = true := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b86 b112 b113 b125 b127
