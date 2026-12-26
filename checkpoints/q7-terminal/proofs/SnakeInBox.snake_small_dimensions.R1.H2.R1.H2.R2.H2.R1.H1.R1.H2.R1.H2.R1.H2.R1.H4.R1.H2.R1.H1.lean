import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 8246941245443) (leaf 39033266823171)))) (.fork (.fork (leaf 21441483431939) (leaf 39035280089091)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 57729259741193))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 18143082831881) (leaf 79716807745551))))) (.fork (.fork (.fork (leaf 18143082815497) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)))) (.fork (.fork (leaf 4227349) (leaf 4325653)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47832447000599)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 688339998553290462583100424198)) (.fork (leaf 4325655) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 84114854322197)) (.fork (leaf 48929945329673) (.fork (leaf 48930482233353) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 85218258296859) (leaf 85214231748627)) (.fork (leaf 85214231748619) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 18143888236565) (leaf 34636696870935)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)) (.fork (leaf 4260127) (leaf 4325663))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4260129)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4358439))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 57727112241161) (.fork (leaf 57727112224777) (leaf 57728185999369)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4358443)) (.fork (leaf 4374827) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770711055)))) (.fork (.fork (leaf 61027123585063) (leaf 96211495673895)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 61027123585039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 63225878470707) (leaf 98414008655923))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4358453)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258023) (leaf 65425170161703)) (.fork (leaf 100609542250535) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 767558489956262898957153517590) (leaf 35738356228151)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (leaf 34638576115739))) (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 787387293610796814962434359326) (leaf 70927023349823)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 4325695)) (.fork (leaf 70922862583869) (leaf 35738356228129))) (.fork (.fork (leaf 70922862583841) (leaf 70922862567457)) (.fork (leaf 70922862534689) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4391237) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47834057990151)) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)))) (.fork (.fork (leaf 48934106505287) (leaf 52232641437767)) (.fork (leaf 4260167) (.fork (leaf 57729259987013) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 50033081294923) (leaf 58829174317131)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (leaf 4292939))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4292941) (leaf 4391245)))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 61029271330831)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4292943)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985)))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 44535388905489)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 831958574674898568059919335440) (leaf 831958574674898568059919368264))) (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 63228026216531))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 851768033450251791294456725528) (.fork (leaf 4325721) (leaf 51133398278171)))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 50033349713947)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 69825364451407)) (.fork (leaf 52232641437727) (leaf 4366867))) (.fork (.fork (leaf 124801751228515) (leaf 124801751244899)) (.fork (leaf 124801482776643) (.fork (leaf 124801751212099) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4227429)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 70926621089897))))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567723) (.fork (leaf 62129722712109) (leaf 59930564993069)))) (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 59930162339885) (.fork (leaf 62129856929871) (leaf 62129856929839)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 61030076637231)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 70927023743087) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4358511) (leaf 70926084202601)) (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 65428660183123) (.fork (leaf 67627683438643) (leaf 63228563054643))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)) (.fork (leaf 4358517) (.fork (leaf 66528440377431) (leaf 66528440377399)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 65428660084791) (leaf 926053502972486242928262037558))) (.fork (.fork (leaf 4358519) (leaf 70926621139061)) (.fork (leaf 70926621122665) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137996964618331)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552795)) (.fork (leaf 137996964552763) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4358523) (leaf 4268551)) (.fork (leaf 69827243663423) (.fork (leaf 4235779) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926084087873)) (.fork (leaf 950815326183454880137596371008) (.fork (leaf 950815326183454880137596502112) (leaf 4358529)))) (.fork (.fork (leaf 4391297) (leaf 74225961426947)) (.fork (leaf 76425118900227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4473221) (leaf 78624276406403)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767))))) (.fork (.fork (.fork (leaf 4571535) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4489617)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 99516339658901))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 4571541) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4571543)) (.fork (leaf 88520954929301) (.fork (leaf 88520954929289) (leaf 88520954929177))))) (.fork (.fork (.fork (leaf 101715094462601) (leaf 84122774085657)) (.fork (leaf 101715631349897) (.fork (leaf 101715631349785) (leaf 101715094347801)))) (.fork (.fork (leaf 119309428006937) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 136903761797273) (leaf 4424089)))) (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 87421577519247)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 94] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4489631) (leaf 88521357598865)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863938201))))) (.fork (.fork (.fork (leaf 123705863938193) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (leaf 4456871))) (.fork (.fork (leaf 4555175) (leaf 4571559)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 103915459813421)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 131404458745999))) (.fork (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213631667) (.fork (leaf 133602945163315) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 101717107974323) (leaf 4522419)) (.fork (leaf 134702322573461) (.fork (leaf 99517816021045) (leaf 134702322573365))))) (.fork (.fork (.fork (leaf 103915996749877) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 135801968418967)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 105015642611767)) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 140204309995703)) (.fork (leaf 4407735) (.fork (leaf 4522423) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 95, 123, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 138001528610971) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200551866551) (.fork (leaf 140200551866543) (leaf 140200551833775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)))) (.fork (.fork (leaf 119311307448517) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4587973))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4456903) (leaf 4587975)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 132506789224649) (leaf 136904835801289))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170440675999679115264076)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 123709890896077) (leaf 131406606491851))) (.fork (.fork (leaf 131405532717199) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 132507191877839) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573321)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 1163737993836125587323841855574) (leaf 123709622509781)))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003407790235)) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 140202833862863)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 141304358772959)) (.fork (leaf 123710025212065) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 133606166782051) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 141303956250857) (leaf 4424169)))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773452463) (leaf 140203773255855))) (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 134706483716307)) (.fork (leaf 138005287166179) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (.fork (leaf 140204444672243) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358969591) (leaf 141303956300021)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033)))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 96216998600721))) (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 99516070404121) (leaf 100615582048281))))) (.fork (.fork (.fork (leaf 137998977949721) (leaf 99517546799151)) (.fork (leaf 138000454344751) (.fork (leaf 100617461096501) (leaf 138000856997941)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12214951990)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 138548129792016) (.fork (leaf 11274616851) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12885426195)) (.fork (leaf 13825064979) (.fork (leaf 16107044883) (leaf 16912449555)))) (.fork (.fork (leaf 16912638076) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),⟨(jointC h 8 0 19 0 (by decide)),(jointC h 8 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 26 0 (by decide)),(jointC h 8 0 31 0 (by decide))⟩,⟨(jointC h 8 0 38 0 (by decide)),⟨(jointC h 8 0 55 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 109962437656616) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 131953475846196)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 13825065027) (leaf 16107044931))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 138552693194836) (leaf 138552827412566)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2433035)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2482315)) (.fork (leaf 2531339) (leaf 2629643))) (.fork (.fork (leaf 2695179) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3285131) (leaf 3350667))))) (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 2236435) (.fork (leaf 2433043) (leaf 2482195)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 1 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 8 0 7 0 (by decide)),⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 3022867)))) (.fork (.fork (leaf 3088403) (leaf 2433059)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2695203) (leaf 3022883)) (.fork (leaf 3088419) (.fork (leaf 3514531) (leaf 3596451)))) (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 21543321640)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩,⟨(endpointC h 8 0 31 0 (by decide)),⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25301418024)) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 19932758062) (.fork (leaf 24764596270) (leaf 32280789038))))) (.fork (.fork (.fork (leaf 33354530862) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 32280854582) (leaf 2236483)) (.fork (leaf 2433091) (.fork (leaf 2482243) (leaf 2531395)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2695235)) (.fork (leaf 3022915) (leaf 3088451))) (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071619))))) (.fork (.fork (.fork (leaf 33354743880) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 24764858446) (leaf 32281051214)) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 21543911536)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 18322751608) (leaf 19933364344))) (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 28925952120) (.fork (leaf 33355137144) (leaf 18322784380))))) (.fork (.fork (.fork (leaf 19933397116) (leaf 20201832572)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (.fork (leaf 22483533948) (leaf 22886187132)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23020404860) (leaf 23959928956)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26107412604)))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804))))) (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724)))) (.fork (.fork (leaf 31610339452) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 49 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 8246941245443) (leaf 39033266823171)))) (.fork (.fork (leaf 21441483431939) (leaf 39035280089091)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 57729259741193))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 18143082831881) (leaf 79716807745551))))) (.fork (.fork (.fork (leaf 18143082815497) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)))) (.fork (.fork (leaf 4227349) (leaf 4325653)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47832447000599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 688339998553290462583100424198)) (.fork (leaf 4325655) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 84114854322197)) (.fork (leaf 48929945329673) (.fork (leaf 48930482233353) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 85218258296859) (leaf 85214231748627)) (.fork (leaf 85214231748619) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 18143888236565) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)) (.fork (leaf 4260127) (leaf 4325663))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4260129)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 25841275035655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4358439))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 57727112241161) (.fork (leaf 57727112224777) (leaf 57728185999369)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))))) (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4358443)) (.fork (leaf 4374827) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770711055)))) (.fork (.fork (leaf 61027123585063) (leaf 96211495673895)) (.fork (leaf 61026049777679) (.fork (leaf 96214716899367) (leaf 61027123585039)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 63225878470707) (leaf 98414008655923))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4358453)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258023) (leaf 65425170161703)) (.fork (leaf 100609542250535) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 767558489956262898957153517590) (leaf 35738356228151)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (leaf 34638576115739))) (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 787387293610796814962434359326) (leaf 70927023349823)))))) (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 4325695)) (.fork (leaf 70922862583869) (leaf 35738356228129))) (.fork (.fork (leaf 70922862583841) (leaf 70922862567457)) (.fork (leaf 70922862534689) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 44535388905541) (leaf 48933972287557)))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4391237) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47834057990151)) (.fork (leaf 807196751205662003570263212038) (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)))) (.fork (.fork (leaf 48934106505287) (leaf 52232641437767)) (.fork (leaf 4260167) (.fork (leaf 57729259987013) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 50033081294923) (leaf 58829174317131)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (leaf 4292939))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4292941) (leaf 4391245)))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239)))))) (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 61029271330831)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4292943)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985)))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 44535388905489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 831958574674898568059919335440) (leaf 831958574674898568059919368264))) (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 63228026216531))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))))) (.fork (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 851768033450251791294456725528) (.fork (leaf 4325721) (leaf 51133398278171)))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 50033349713947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 69825364451407)) (.fork (leaf 52232641437727) (leaf 4366867))) (.fork (.fork (leaf 124801751228515) (leaf 124801751244899)) (.fork (leaf 124801482776643) (.fork (leaf 124801751212099) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4227429)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 70926621089897))))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567723) (.fork (leaf 62129722712109) (leaf 59930564993069)))) (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 59930162339885) (.fork (leaf 62129856929871) (leaf 62129856929839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 61030076637231)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 70927023743087) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4358511) (leaf 70926084202601)) (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 65428660183123) (.fork (leaf 67627683438643) (leaf 63228563054643))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)) (.fork (leaf 4358517) (.fork (leaf 66528440377431) (leaf 66528440377399))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 65428660084791) (leaf 926053502972486242928262037558))) (.fork (.fork (leaf 4358519) (leaf 70926621139061)) (.fork (leaf 70926621122665) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137996964618331)))))) (.fork (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552795)) (.fork (leaf 137996964552763) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4358523) (leaf 4268551)) (.fork (leaf 69827243663423) (.fork (leaf 4235779) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926084087873)) (.fork (leaf 950815326183454880137596371008) (.fork (leaf 950815326183454880137596502112) (leaf 4358529)))) (.fork (.fork (leaf 4391297) (leaf 74225961426947)) (.fork (leaf 76425118900227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4473221) (leaf 78624276406403)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767))))) (.fork (.fork (.fork (leaf 4571535) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 99516339658901))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 4571541) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4571543)) (.fork (leaf 88520954929301) (.fork (leaf 88520954929289) (leaf 88520954929177))))) (.fork (.fork (.fork (leaf 101715094462601) (leaf 84122774085657)) (.fork (leaf 101715631349897) (.fork (leaf 101715631349785) (leaf 101715094347801)))) (.fork (.fork (leaf 119309428006937) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)))))) (.fork (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010224360840251973481320841352)) (.fork (leaf 106115288539289) (.fork (leaf 136903761797273) (leaf 4424089)))) (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 87421577519247))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4489631) (leaf 88521357598865)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863938201))))) (.fork (.fork (.fork (leaf 123705863938193) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (leaf 4456871))) (.fork (.fork (leaf 4555175) (leaf 4571559)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 103915459813421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 131404458745999))) (.fork (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213631667) (.fork (leaf 133602945163315) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 101717107974323) (leaf 4522419)) (.fork (leaf 134702322573461) (.fork (leaf 99517816021045) (leaf 134702322573365))))) (.fork (.fork (.fork (leaf 103915996749877) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 135801968418967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 105015642611767)) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 140204309995703)) (.fork (leaf 4407735) (.fork (leaf 4522423) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 138001528610971) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200551866551) (.fork (leaf 140200551866543) (leaf 140200551833775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)))) (.fork (.fork (leaf 119311307448517) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4587973))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4456903) (leaf 4587975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 132506789224649) (leaf 136904835801289))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 121509793849541) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170440675999679115264076)))))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 123709890896077) (leaf 131406606491851))) (.fork (.fork (leaf 131405532717199) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 132507191877839) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)))))) (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 1163737993836125587323841855574) (leaf 123709622509781)))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003407790235)) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 141304358772959)) (.fork (leaf 123710025212065) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 127008962797667)) (.fork (leaf 133606166782051) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 141303956250857) (leaf 4424169)))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773452463) (leaf 140203773255855))) (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 134706483716307)) (.fork (leaf 138005287166179) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (.fork (leaf 140204444672243) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358969591) (leaf 141303956300021)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))))) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033)))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 96216998600721))) (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 99516070404121) (leaf 100615582048281))))) (.fork (.fork (.fork (leaf 137998977949721) (leaf 99517546799151)) (.fork (leaf 138000454344751) (.fork (leaf 100617461096501) (leaf 138000856997941)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 138548129792016) (.fork (leaf 11274616851) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12885426195)) (.fork (leaf 13825064979) (.fork (leaf 16107044883) (leaf 16912449555)))) (.fork (.fork (leaf 16912638076) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 95668786282536) (leaf 98967321215016))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 109962437656616) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 131953475846196)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886)))))) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 13825065027) (leaf 16107044931))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))))) (.fork (.fork (.fork (leaf 138552156323916) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 138552693194836) (leaf 138552827412566)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2433035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2482315)) (.fork (leaf 2531339) (leaf 2629643))) (.fork (.fork (leaf 2695179) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3285131) (leaf 3350667))))) (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 2236435) (.fork (leaf 2433043) (leaf 2482195)))))) (.fork (.fork (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 3022867)))) (.fork (.fork (leaf 3088403) (leaf 2433059)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667))))) (.fork (.fork (.fork (leaf 2695203) (leaf 3022883)) (.fork (leaf 3088419) (.fork (leaf 3514531) (leaf 3596451)))) (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 21543321640)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25301418024)) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 19932758062) (.fork (leaf 24764596270) (leaf 32280789038))))) (.fork (.fork (.fork (leaf 33354530862) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 32280854582) (leaf 2236483)) (.fork (leaf 2433091) (.fork (leaf 2482243) (leaf 2531395)))))) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2695235)) (.fork (leaf 3022915) (leaf 3088451))) (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071619))))) (.fork (.fork (.fork (leaf 33354743880) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (leaf 24764858446) (leaf 32281051214)) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 21543911536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 18322751608) (leaf 19933364344))) (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 28925952120) (.fork (leaf 33355137144) (leaf 18322784380))))) (.fork (.fork (.fork (leaf 19933397116) (leaf 20201832572)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (.fork (leaf 22483533948) (leaf 22886187132)))))) (.fork (.fork (.fork (.fork (leaf 23020404860) (leaf 23959928956)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26107412604)))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804))))) (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724)))) (.fork (.fork (leaf 31610339452) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,304684727966718078444015619,26611551472501694385986224773140487,180786690887054981592196098807461842954,38944762041267400733681391961640973,42512821916204311943080085215842318,38944762048520955777485351886524433,180786690887057399296261342489443831827,180786690887057399296261375476134842389,32886730854116157514563312765433374896712696565786,4496476306026850073976747790363,2177945403340812686520137377560824216293405,22068687851214777970012097658523682,43567269502090665129625028923592740,31235564463070449511865100141695013,196739373710084838569004015051107209255,4753999269073820604872522731560,3169205089899514502266808700969,271180767299607057586199107654264819755,145237708845,3644650234838908657026756775984,3644650234838908665822849798195,319035490701483669729178003869753413684,24989711405599679413259709092335671,3644632100508856551023087980606,3288099320137791868688260272191,3288099321908733349556975439936,3268289863133344097525284802625,304677643984648196863725635,310731127754063919785185349,2341300881777161219535163002824500014649414,40648345780556591932503439260586059,39674790119581311752153971198857293,3169281252668872079474821173328,196739374274607258476056057037340282962,25962752021863400093065534578921557,196739374274607258476056057037340840022,36348613611995264012430942070116441,3624840776063483376198047174747,200727545010068634460472869235045371996,1644360053834124851057981014944967000494173,196739374185455023761037313553412001887,24016036828635119678110564402597985,265862232723678548598829126245079847011,196739374353883778023159022993400926311,1611688954707015909566456712245478370316392,3169205088866370713557492830313,26936109646286007343011323707789419,2341300876828104719811334990829858818789487,43162096766047774152942870219264112,271180036964453118732863071963556089969,3644784425604849852068130197618,24989711368122979023220606944546932,2341300877964058310528334680080217579884661,220668398865760987745790957904384790647,43242750948432238402841872903016569,180786690857339584946068513693184036986,29858083935000943687662457752916094,271180037251692689122488069898568994944,1782706200384914396352170004612,1782712243390789063004150403223,3723878398533908730527130325146,289791500574972739693747890257252716699,265862476172014914599720371986606067868,22068687928586473165191941049421981,38944762048520955705410162441326754,1644360053834124907879560590187592115753123,265862395022569459364472591800288678052,40891873370475058345391996686602406,329669314667782341886507307093751009449,265862232723678548598829143839681810603,32454242362093741088905258800255150,2911758290802637286683556647087,2341300877963929563555027474510490168103088,4575694797429831507103958143155,38944454997077333360948870497734838,25962752089563983969351706162401467,271180767438245461506337321580575330493,754363580306989335672810803021516055676202065160179903,4912455596463784758257670164673,38944752137747086612768778280243395,148459851972,36348465030176330186136438178844870,297767761025218770251015761027040022729,2221506200552036980309000792616955120718026,14766237987985627079217212672807119,754354809512866131716417206616317990087034840102605009,38944752137747086360565000124240082,180786691213871151963536491380830638292,334986145461866095073265998020944335063,20203112319617323425769546481504473,4991682551232965217129942749402,311059148824479106845913790120268009691,36348603640774365979220955191316703,244597423605431251003163465779297947873,25962752089563983807211123655053539,7405832655303098032860190200639126858159774909499028279525,22068687848796335998934887491473640,41657524977320113908159717963498964063937754140908,3961659608259324773984574607599,285803329997958016003047179914728378608,35374632025900666463176820036079858,487103097633259052834498305780437666576614059545738941324945625339,4575714140242945341170752360702,249914984625687903935524994637622907136,4912455596463820795857493037313,38944762012252738377101318684676354,1644360048722908113336188652890461175058691,370210443416458358808805038768969879814,329669314529127012267078770800868200711,44542568424457712653901311507501321,196739374274643526250824648695112405260,2753282619418823563321563877645,334986226591504507170974256626002563346,24016036850396227171037260188619028,37321971173552990790660860997406998,999813279286761791826310117152228161210990778504024345,3268289863133308068728265838874,4912454387537965143628763894045,364893531433318695317189810527848501535,38944762048520955705427756506419488,38944762048520955687408959950426401,26611551472501694331934218119287074,291121621541477460303176515840265359653,4476666848432088471460024291622,3704068939758483449699226030375,29856974723799453788243500499112232,24502874109260193320881697697501485,204715715824799277322554708348766392622,1644360053834124834132871930343378427253039,1481023850745307100354381416260042962178352,1101580559825538042718301262144090851154053824177017139,196739374353872897248060642359234531637,40242836263157024156072184019194168,26936099741556029352577140663914812,1481004570367263352856031381048371540398397,92084773446028141190846690888552808509841895985473,180786690877146625427060612515202601282,25962752089563983933327306921513284,754350425007888804793213646610518458368510330698928456,180786690887057403723516010550748516681,362235075679462368285721379428263399755,134470283181828374355261384539073572209962262991180,32453915510862602248077773164024142,25962752096817538833002882751959377,42837340469862738669863241236418903,5268800961895575607762986799449,5189572799381311270169442849114,43486615319706200879726026239840604,364228917673139742095077090018683916641,366887373664709573840884704139244605794,45110475893359959425771834543509862,45434994447018386152554990564086119,138791063912,138790801769,138792112490,41944676733798531495709248820711787,41944914447302065171209562179834220,139865526637,42269195287456958222492404841288046,145240330607,145236660592,145236922737,145237971314,359576619450179031825574582286727123315,359576619687892536539913765307702710644,146310599029,146312368502,146312958327,362235075441748863571382196407287812472,44218049870799285927118155486925177,140938285434,140938350971,140939399548,42593713841115384949275560861864317,142012092798,142014452095,42918232394773811676058716882440576,5239090400952726481165407818113,143087145346,143085048195,143086948740,144158790021,144159576454,5318318563466990818758951768455,147384471944,147386044809,147385913738,147387486603,147384340877,148457951630,148461097359,148459786640,148459655569,367551987424888527062997424648409190802,44867086978116139380684467528077715,149531955604,149531693461,149534314902,149531627927,370210443654171863523144221789945467288,150606156185,150605435290,150605369755,150605566364,150605631901,372868899408028190554612652889530569118,372868899645741695268951835910506156447,42188976845453308407842385458303392,42838013952770161861408697499455905,43162037289307330768059620097659298,42513000181990477314493308056506787,167492788613715547790515867301322297764,41865151564820039224544776565166501,167501226254634700615339458422335738278,44542112777886345611356556604084647,167498630502384936122017563281205629352,44461240662433752828473741698601385,19148456740462739700920832449974698,45435014256477161523720047385776555,25963197756440607443559670334099884,40242836246231619887554211526119853,32778869862939138612074338886488494,32941129142186498798633550201360815,2363088258262086410022882507213735972114864,26286993318058866233089087030530481,26936753373896771997326899487871410,37159692081219635016118158491750835,26936753365434291260024493385879988,24016036840724377838219262232367541,37159692081219339868212979138924982,29857420399139886651724736125899191,26936753373896771997326893313593784,32291636424574613711617968346075577,22392612131991751801903780575941050,3169281252668908119266956415419,3169281252668872081673844429244,3406956073380423186836915753405,2852329912262680086762054226366,4437086614293784211702045217215,4437010451524426632295009489344,4437086614293820249297304687041,3723878398533908730527935631810,3723878398533872701730916667843,4952064843050818288247934423492,3723869935610413541557664485829,3644650234838872628229737812422,2674044787859293618926168248775,4753961791930654664802058637768,4753999269073784576075503768009,3327718239459457803828834079178,4516285764802221305012859179467,4516285765982939033117443494348,4516285765982939033116906623437,4912455596463784758257938600398,3941850147122770305940413682127,3307908780684068547398021353936,3307889435804919377075756274129,3307908778618033211142551572946,3307908780684086572792720855507,216680227991626147811965585191812043220,4991683760158784831759117455829,4991683760158820860556136419798,4952064842608042356492755145175,3723878398533908756920509665752,3248480404358026903089242706393,3248480404358026903088705835482,2753243933792595895187973280219,216680227991626146631373964474400739804,3347527697054273456135469601245,3327718239459457803827758502366,4991683760158820886948710453727,4991683760158820886944415486432,4991683760158820886948711502305,5051104882929962842485103202786,4516285765982812925730270482915,4516285765982939033117445460452,4575714142308998702820923478501,4516266421989107470946063880678,215350837716757361801984392577199215079,3288099321908733349558586053096,3288099321908679299764377227753,4555885338949590164649665761770,4555904681762703998716461060587,4555904683533645479585176228332,215350837716757361802056450171237143021,4753999269073820613670764810734,4753999269073820613670763237871,4575714142308998702820921643504,4575714142308998702819847901681,4753999269073820613668615754226,3803107770711970567280909095411,3803107770711970567276613079540,4912455596463820795851050586613,4912437462133768681051288769014,280485769175762097949789580204547707383,4714380351523042100809141457400,4833217761362263787724288037369,3684259480983130226464554357242,4437086614293820240499064181243,4437086614293820249297305211388,4437086614293820249295157203453,3169281252668908119269104423422,3644650234838908665829293298175]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 44109501083674369609401535308913929104235503242561574873871270879111711937136016277958425113828473248632380505539610390014403117991494614890088490403461490420603889901885026654356820332322176220249881582276466068896930186954403882676235929017073563161941741186145908617378956100026352517180626825370758429632737593178466348456523277502042368226119205891135669454203509723794267916947770951068588380622889043569603123434432992172035387631728781151797354656066524385228917526377574885873372284438402747868338188239366060174657321662428950988495781192858328084755083833389264912825212523359685490288509972751889627825222285463838356221477929402396472458002069637161752151394198751085975403139372965439235464900662096945782435445428059696165977273488300150568020831327414613626019019583390420398610155232330045272299562092996826865028722604801616297607902430156407687808162861912019905429906332186068277682893286250183206634517698387989177550468975536083741015740256211156110391210342725057308130679313574970162505407939430201507814521659433791254876664934490476482750844204875530580787842758120302783175656398356820219669249429388620892419786683913770185567069446232264434466298863394068160902752615479656219304245213428073561859844630585158716525618619934618236026983498457600594087328293871190674288580585436363467730081443579977836238459319071538438887275712469008128309927447494114854752353378897598219039478070926623904572127471309933644564007146295462753709665137698118517046229851619294848906152281192283321676518544605383363693353871245540519593311269471352042997810213991374895508777428263182917894602587359921488001070586906794678609220971680841098009040481918784889379280896444040178310075931142625128207652124062678776624612206333092032943879983328880515528144214470507616088420148159443695681809119339060084748820573920754868061497648259933476948417549153836749650317310331995993547310063713772326521868373337063848353873436747082650393097992716373961172795040265850172144625265326003601255098542062468951008958012833042954512630392340306457434309920365906715602583491665435469066916287683189411297946955090573747737182774076342956514797157037127763893458289328536348399519028277407943672595817964434917103604178602156186900875149016774369984153964654672323046568043469718087324084421691090740857720617612159173002350235200744460764995822460940472470531197851909676253930572116440878124346232442905619246342138408697922189927210227737070188282718274315052298608871930301420882556118034820580349170888962455605634994056729912282294411300666828670804704602294612398782644717915896253207453977172980351812368433868209877094874448739016802669070409790976049467943990800541921779408866710199163466768257488979183598008785125758808375021540710170557006224488545102155654372630875332897862641912010975580024442950099722015575461201608229540734670404786777156053539806207310481369249992647606236848671125012497666047859110561972046922430821163108787963118781039190568839905561596557869652861401015294227532307148799305984323421754964249588207003415331087991482292024998697334642385574910380681725191117747562543480429351589581408300263838233465489273619125449459442414939782268224687840688227023253866356165122512009730376107905831129230870265715040178482636507404478289724172631148206864350343613097367281183770303661406980271105886732281404598015718572713164354346904405122426752910097526898758775118646539245959405626941474058440197527311235331676221441258625810085241615756869766434975801799129846281897340943069544661477227910647967222334182683375195504992233095415388966190282107826871232346012935401830458234856465591380699762637886344593336946289437855622534502525308189133270676544711298264163139769891237649656524852559492488399628878031838315817947066515779067839658154420178913913061680467315423470566846330700921056507880655757710636277147560245905438641430694368080115459151034079269692315196346785040159521159092518380910858834433337232910747752756774546406141423796384240388673576897839280111418855697379467182125269003414033257124261838927013557195519543651108494768920290304340161061713256174001572088190042580941984271388090395815179410980852596830107616243732362290950902698113865794231765639697589999497367983749949274131823037396435996598)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3644650234838908665829292249600,3307908780684086572791647113729,3307908780684086572792722690562,3149471793893482829642153792003,3248480403177309174984658391559,3248480404357900795702069694984,4496476307207549781085215986185,4476666848432160529054062219786,3644649025913053013600563106316,36348613611995264012428742509990413,196739374353883778023249103783383536142,26936159182022499016046890506031631,196739374353883778023104979797872480784,4753998063689829875798022033937,40242836263157023597555461481075218,36348603640773628055414814773613075,4437085405367964597072870511124,4555904684271605314527447880213,40242836246231324739633639013782038,38944762048520955777487549300511255,40891863459700451058748290502496792,92084773527703884863265257419763031349792543216155,754350425007888804793213765458806858863089866888385053,16414829489969283978913743081716961672618578462,4549711394572603867728902718383357571207631394,26611551472501989533895802172477987,354244615838900883189965544579389297190,29856964820279139505146324918506024,9024219781820356246487322620116399831555454202663297126956,270518343732589668341019509247944036909,265862394982955378107340423002442961454,1101589328612267463864897248809887679241786998291305009,196739374185475575647508677245140505139,34238985495089327314007140776120884,285803330275256584802972368094839116343,36347989610424589072672802137444927,26936753373896771997313699174060609,59303795131343256102683243438141650581883735514267013359347858575783465546,2983763293578430131782427473162205243773516,91714892801540740355956259979051239932860737851984,1481023850745307100354381416260042961982033,2983765290179405879533736452543422752723543,265863855375867962913309200399693517400,37321812696675042628810070742700634,372203474579307724337596985681841820252,3288214172222996153545508917853,3479275619725248328983523385117586881175982687,244591987919657472651178308204752179808,38944762012251852933385782236811874,212690516020761455292052988652118086243,4753999269073712500876392698468,1341079759840499971006083916684386130050996685400183397,26611719851689850257485671195480678,329669314667782341296265610299314705001,3961659608259324773984574411370,2989207810069971162606565849394205813510763,38944762048520955687397962955100780,106066052055253374378616006709090222466923001871917217854329454,36348613544293942338457013966606960,3054542024518791347591533774021105310110326,2880193821469335973430541766318724724396664,37484091789007808107531414598554233,110351135219755060580946622321881564847102153233020,497001837285627270405450876123453035767810597264315552733359280765,7405904491031576252068858053320437284054703612198285415038,41378641290187205579067107781087873,3644650234838800511252675728008,26773880095735248403402004212552329,41378651200962255605644567039120010,41378641290188386404914592797889163,92084773446030799646838260720298616123962456674957,4575714142308998702786828014222,38944762048524497642419495325667984,41378651200962698327502338215842454,26936109645077081523396694264648343,26611383109028836191610010159288986,40891873370475058129241213127889564,38944762048524497642430492320993950,3644650234838314113696827478688,3288206923538307164594506207906,305078271860710985750857675836208583331,196739374185465904093413845215984358052,204715715834672574343773432228915319462,196739374185453814540087808143394017961,26611551471292768548348385963545262,8141586134879372922817173994998779313848241154857617167027,957917871879315610108922875606253559101967575605580468,96427611856398621942648690879728451308285640972216541248885431,40891873370475058345394195710841528,24016036927768807882027623903335099,4516285765982921018718397141693,60668581112232381681842144953609831217031139583101666813416127,3288099320875715681430851162816,43486476661956663344217073532375745,24989711445502495691966087917867714,37159860451945310204367207345001157,3005541365629554977841714969202030754534087,92084862659901958901055919439085961353863353995977,369546073282943220349425811689477051083,40891863459698680045196625290433229,25962752021863400093087530986476239,32453905642403350847595833979310800,196739373710076376088194644050213835473,265862476172013705378482625205320028882,4753999269073820604872520536787,180786690887019922300633359198328099541,196739373710084838716505899046529110743,36348613619248819020208301852234456,36348613619248819020188510105637593,11240909647793338245559957897831933917141209821,957917871656090382064249314435052859149450333234795230,1197370301700706506809311107352403561599478834421338847,4991683760158820886940388954851,34887794776707664004217072038154980,37321971167507623768772758745551589,341258444614200906683808091031364788934652587824747239,24016036887872780005138174390309609,40891873370475058111207019651011307,1287191268524962315863497220416181926401927144965346030,882052314252975424582828020148779294509646996584400318874365530865,36348603708474949747400941826478834,29856826164950110498593756398719731,29856826164950110480508988338770677,38944762048520955777469957113123574,16414829489969283978913743081716961676645405432,16414992826172372786782687032019830715854656252,196739374353872897543190533140078793477,37484250253796350409202527539335942,6179746449874856632377844199900909518799882481691428524808,2901980534962489597410538748409165874565897,3723878398533350242383841366795,10544766676478624438165159962418319496776630366195948196620,134470283546630348015702813886870229444198434116368,36348613544294532688325962169226002,14274088619341188512830270403691151051837149976,886073374391403111043590286479992213703827217709568793,24016036887872780095223363494253338,24016036850396079687169859078361885,107672989922924603427946649144337168615704443799778809363174177,180786690877146625427060645501893612322,180786690877146625427060665297129739043,40891873363221060201438896029602597,4912455596463820727671933408040,24016036887874255834744861137048361,265862475864986437616253205729169937195,110356576607101801813674838146710059484302823166764,3248480404210543035688134415149,196739374185465904093431864012539433775,36348613611995263976402144514282289,22068687851214777970012093631697714,4516285765982939033082811159347,113561277236,200727545010072261828227523482348884790,3248480403915305045320213467960,40891873370475057840984440107078457,212690516020761456177640825977469834042,14274088619341189057571037272107088029225882430,40891873363216485354801648857944895,14274088619341189057533560571699034524809990980,40242836246230734317731287641002822,40242836263157024156074383580238663,38944762012251852897356984680977224,200727545010089187232423986059018801993,40891873363220765053538114991788875,23366871025125746707152700604683085,1611692281590058821290277942656384956109646,341258444614200919313745958197302217302307576102359888,200732819238771281090624943554426344276,26937228840794848972137423902774101,862311080207371770828475226045567417779263266879826537581291836248,26449272401930183902095358774317913,13070008007877329390585916222886971994437736606207309878107,38944762012252443247225932884710236,3248480404358008888690196353886,4437086614293658086717048525667,265862476172014912385984982352971141989,397739251164516792961962857,19148842992262549350840910433325930,446096283949101959950209903,271182714529760371142984030935738749809,2744207168724462022502828124154242825655154,353583896776798888393265819896591225716,13630809339457348391521168549581687,11683460271360928952060639893885818,196739374185475574466917056527728808828,9024219817992745001124991616551930683035602480209349612413,2989207809501746770173929643641646029345665,754360656991438892249641469608227899271229415108776834,2337505251030925999026462626695,116933333942393845466827308889964501684876515513224,50623894319344840063404282119353595254617918167043626877457289,265862476172049973448723401007897777034,41378651200962698327495732555649932,271182714559505990934475874395163988879,2384862342304002177180300377999120342389648,354245183993966258135752028319805182866,13202955910313004274641874648840216295363580820,34888101785837554388561591849423765,289791500535351403996074101564446774167,40323926213732910561814697805222810,34238985495088146722386423364817819,14274088619341188819839400146465459226819957661,36348603640774365979214356245156767,40242836255903469112283620210807713,180786690877151461277913056608269046691,269408099157023010857464874322448136472502234062623653,3307889435804919377075757355943,285803329829580036330057194135986017193,36997502145959058812132676432303018,29856826164950110480566163481203628,196739374185451395950524763944235340718,121319087369427989526499044688662689905019254313904,3054542024518791347592714365641822721414066,7405832655303098032862185503273322958962461807224272720819,200727545634048443732645679314963469238,3644650234838908665820970750904,196739374185455022727911539239114937273,36348613544293647100473241506714554,993845963730354090201080174089524756296421469681980347,51227329934146511072095737753639636445397044492077889541215165,36997502145959059028320866741261246,206045106109543777319787973784808133568,196739374185451395950524763940745122753,26611551471292030570492455897830339,3169205089899388377286107468741,180786690857339584946068513695331816390,196739374353835420547598536856754721736,40242836263157024156074392170271689,329669314667782341296247521126498341835,25962752021863695313034909334672332,271180037132861326126063841157587932110,1644360053833817841928238240636792017687503,7405904491031576252048251611940966137172410672213540475857,196739780467530425495439910442933425107,329669314529129430118826156826532680660,196739374185465904240951760211743478741,30506021744310094819754814138487771,329669314529122173022133540928552866780,196739780467606594905823523565910365149,196739373710084838716505899048676594655,25962752021862366931282223063634913,26936109645077081469344695127151586,11240925983341441521007394059237973753093755876,265862475865004573717246933364547752934,27098388727737259745465289083917288,22124778551110341348603389448624623423514383339,3644650234838872628229469377517,29856974723800044570455812294874094,1611692281590009245660119557938603012363248,196739374353871688765088992885726122994,196739373710076375793046743273470858228,11280538133259982205459231384879490819300824061891489928181,40242836263157024156127160138372087,196739373878445893723133114597585916920,34888101768912445249923405085905913,10544383546380598585363662058332964922263126089649898132474,4152127990820226573958276153550868164364326363594021326639509989856252,25963197680277837977869680838185982,40891873363221060705846460394771455]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4636879919259312429399981858825632186454681832077933552683632815456918487958489942106760616763467896093270056025495113805174056952080213025396916781402328309953593636802603729169827764751046309949271417337290715832486811507383367809289950634894553927332909123795420127973520753999848868998640221869478465431038210097310589772800852698929798710138978209083674253370822156520600639751523039730870022982697268635259853947582662377870082088684154986053251938248255280024875627257964825741759625532728526951763461458203928668592771573724823843658176167831570747017970444676073578131923628611016062295227461094054964194875656538028560445138320081703562733851605859990931641745978837915158597646048351599958971951047508165905333370213740924507828511232850805027916054142561719829359769005786114303574670669745981759990829224970409390966799622287566606202256150705455944617995652354736460267288598105429718966546492031191556297931261187406660870598513092602672515833049746974737039039211338767040134143571596817241381149372709834822918652995331873986351426452289565309424040591067689909858419070222835655269515711353454123538609934605498635290215882644846869196450171014363896476992604784675124201142667358836980940596477853811486355183971322671385280977416155988632385090618341010077226226359989135240206988908403624019826952009458249033358926980800422312968343764402580699693942151794025547608609015324317143341555938609991153245611238175756476384610957546526144088593762351978291781039400987847818804247841806593111414699563153723722791008628992453873004757119370181545919833174530946488238026837190243436908760857082729754424928347216124363291864457759345043190408796323648723147695354574153112196970145337202042356132715681243857141152658210906783341890465904666857089869000150059823494357294801015346315655908425340962761185201713247630394505722117516680558135369984596643949116174321677990851448040966601322037658030258593967987213199777826228828115162176580069391187410402318696320062568262941983439216551653787060775870032934395463422018286066777864926523554024354402003423466395960997890657477978429614922055383229865966619877245987093012087546142765415338266745364316139663838746319046813671788334530957924892209175186831467402270804209844333116044976822356486429240033130524872991101983948023512124842686955805142330413398740015917299279211651510593569803685584708519450758692962407433053580705433999225816206525861315673812013615492077118886367186625729755314475870643099980046736293972224974757311724274226570386844848270111248221739426823985373773845466359920566741082801788531963866781193071617602250179331541271774966393715876335322074781801999789002821536026205287249838252797976889764057526930564196731041617568208399235810009295528377702986267423392651766763463974732610893525447636451321028253683913942150218159759526894129804502214868313567684698797975856392212271821257361324754641417335335599649559649298353040731016570929544189685347344674945189000859891249598546949505898352474235441590869907750054293277978887059556037098998755446521778083180859828273375529270628781263373105715265712404109448557945978179127762055366342769499827803936983982400290232698373989489813832387588020690221523716932030804275388140958436977380504192980824754700390917085703504395344778346467826289582884259537064094652699519800244831163067693519304058687437258056359429571860021573270032502669622236365679108280217892223588627694546022844876699213001007971298983945329411805282074760574488828498184231199610011189995369179238972860282583494176555709772370581322008979508101566092012674329048708752819820036834929065547166422668288869250283204337246234273686459393992590432642455997037540005089750718905524180360036753050791530047045036882614973872365593659882701648604553843230891567447892373685191653443709135604088816399434067867990291455765914112463915716288977327698455530038859525583852643119699929969587775332794028577623541182898210320110162461137776933851849708761824756319627082736729069921308851905628010)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [40891873370475058345392004472247296,40242836263157024156133766066607105,317041323822775228606991939378731684868,265201431749450004849404281006822659077,200732819070525075807874669437497316358,329669314667782341296247591502758712331,196739374185455022285189681470086091789,3990348575811658160820210120964239717735922709887695020043773210104846,196739373710084838273784041277499872271,180789044280397931634582743388680098834,196739373700171646552944082047056745491,212690516010915964745421141548668556309,27098200556015585089220392424805401,25962752079892577412450068075025434,3723869935315211557992236618785,29856826167367962083766625080087589,2983763293578430131783608064782922655077415,29856974733472189069193388112516137,870531371773006124158287298337878373037490820576924459120059323436,267788312660004747052239346827295634908432711954641750857768318102170457183284,3307908780684068547398826660918,29856826167367962137818616701555767,351586159847331051444157930458828608569,269853730259646659025986634395913425979,353583896776796470836774495817057768511,212690515951494842859830994535776785472,6253336173601333798580968969486533119197025778808425124929,3054544022498634303661103000930409452016708,25962128092829455029901055595910215,196739374185455022285189657278682403913,22123733203014302838835930418744620411677742155,167502038204720104756529083238304879693,40891873370475058345429388673913934,25962752021862366931282220647486544,1611692281590009244450013146703256426386515,24016036887872484803189796556543060,206045106109574001498440136028421133397,196739374353883777875675155592828458071,29857420400348812579478538015904856,341261002554293024030921568975839101802558325117785177,26367786158194048610117759833052250,22068687851210498055109441380160606,40891873363218994166102640828257375,38944762012252443193167342312887392,26449272401929003310474641363014754,36348465030176330186136438178616419,24016036908427175359814274518652004,196739374185475575499934724654927221862,4912455596463820795849171539048,40891873363221060489673670495343721,2700778631646068291820592621434194481288300,271179956122054274515806374113321948270,2700778631646068291820592459300206359778417,34888101768912445249659520416191602,92084148927149294768312501627401088519120910947443,36348613544294975410161736666748021,92083792115220801366359102228858259138560774771832,40891873363218994328232227413595258,196739374185475575204822857070028821628,38944762031595994230822947792098429,196739373710075166867227124246249706623,92083792142456683973587307149743086726520095249537,30506011840789780482614431218177155,890269192840706615316910423501282210260344936968121248753152562313,29856974723800044570442618959860875,267788533515882907434751362647323995795622298844649954136032512185691560580239,24503517952926508528652766669116563,3169272790188170816862733472917,212690516020814649356425727430185981078,34888101768912445249696905691370649,271180036964461581656105927390750479515,27748455833809861944499745350948007,1125538956478426860066823263979586331579035883639280809,38944762048520955543267370710373546,1611688953327415915705866931619878406755499,196739374185475576975818374537202406572,40242836246231324739686415571915950,119857585710319015125355296985217002404918193132719,38944762048523317050800976669185201,271180036964461581656322212317681587378,329669314667782341886867595063940650163,271180767418438420582623331999615292596,5051103672675887553964964517047,40242826342710420034693485685019833,13070008007874876047265256033473607220590652797292856317114,4753998062509238274873430643899,38944752108732128964166139625084093,200236965076940294096053308242132148095163031229631,14274088616014873644859870485899556370529162434,271180036964489387983389212711083316422,271180036964461581655187122689432392903,107673186375685981794653739320515434490625904960670790137779402,4991682551232749028945806791884,196739374274607259804365754329939350733,265862394982954168886372903193915430102,4912447133983083493446827644120,63945647937712214577762813497737342270672702903513,38944752137747086360564989118158044,6794577987854740831413374264273098843541893816443281488652557768987871,265862475835275876673440246468148991201,271180036974392908297564157524103140578,271180036954558061341822885191557485797,33103021987555305858152680596968679,26611551471292030678585444024489192,134471353617613855778234573203020751582615065335022,354244615838900884223001227105633670383,4753998060147964961446329062642,4753998063689829862592607720693,3248491284542811467755845096700,41378651200962255371417799433360637,35537218121317955232211248051066112,4753999269073820598275452966148,40891873363221060687869446086890757,37484418617267437644061476641084680,25962128094038380849515685307487497,297767842768886324823232579614715319562,36348465030176330186129841108849931,36348544277686380020871756803511564,37321971167507623768772767603922189,1508674537098369861804282191085180410490778077088060687,271182714648602611815201425556213863696,36997581370494795833821169830860050,36997581374122901314107782398743828,4516285765982884989921915049238,37971087498152025915734948577940760,22068687892318255800852101250422041,305742886036893412206410317690699126044,271182714549567408672370972777689912606,927990703253169466154378442547320940739615716728247585,4536115777825355249546074101026,1426203646406363384273394832678,4179584210807202645549156242728,21905774902143333542426947486848297,32291636405231357677767748917237034,23853123972658047252902510973785388,22554891218279445370613413905012013,36835133924361464179372770690438446,36835133924360283479665662222243119,36672854840491327065958419338990896,24016036908433078317917861574874418,3288105366537777359709937374515,3644649025912980896623501022516,196739780467530425347865957849767318841,22554663466326436531393932659103034,24016036828635119642072964848129339,3644632100508784434046025897276,23853846944154740722340325673243965,36672854840491326993900826643240254,4991682551232965217132359685439,5546266388730122256313482351936,5427397541800995218319548552513,5149944211604387308210647143746,5229172374118651645804191094083,4753998063689829893392087127365,4991682551232749028954397742406,5051103673118555368540612793672,4753998063689829904389082453321,196739374185465904093413845215983441226,22068687852418981315028874801878347,92085041136650255401567562208035560173265143862604,32453905642403350847580440816522573,25962752021863695313028312264906062,24016036908431602614427358900393295,24502874146737336648951355551454544,24016036828634381700241429459342673,4912447133983047440458673821010,196739374353835420990320394630884529492,29856905399157844589160423312758101,196739374185475576975674250551691613526,196739374353835422318485967937972507991,4912454387537965128235332670808,265863855375866753692341680591165986138,20445897057251189820467763135780187,20446610168748161147707222080230748,92084862730686008700551246006777682009431264335197,265862475855098635551324661907005347166,180786690887050145741343654714395563359,92084773527703885187783811078189758132948563793248,180786690877146625427060645501893743969,14274088619341188819839401179447089757147403618,16414829489969284127477428128339126327112668516,41657524977319446616675792362226858838780171883877,754363580306989335007061059558211771195289048732013926,13202955910313004274641874501230234908668204391,168093117077052328071880808247320090990790454646120,116933333969643018812124374463653944861820362954089,110356576607101801813367781867384436560106065499499,163706025371154781616953599482190788302644208735596,904041075565377960457624274086967294291218753441437037,1101589328835492705870034499525927713758869661829076334,1101589333251067505020140578154893813589636011853911407,32886730854128785505061630166314469766647735489905,32886730854130114733037608041558843518106111939954,112692709998329668448637718838053950148885878452369658799986036,122047519106602082881585457265569086092315010897269,1287202963437332084736957993318950218541094544068842870,904032306555553959089378686600246694100966922827076983,9024291662490232913635358551379015227388464197112521823610,107672401642208914133645998553317784974322143137744179550033277,7405832655301804404521746210157450099587636540951109178752,506851561379422189203891132025252461470254683055766689086645048705,5926750304832951684,6647326245212231045,40288301559726196495750,27422946905149825990960751887619463,37159692092101738298115086899844488,26773830569670458128924066040616329,42512980422099431470921939364713866,43162017529416284924488251405866379,42918628614172464879400884390434188,43567665721489318332967196431586701,3169281252668782003083959244175,3644649025912494499067652773264,91714892801540740355956259979051239862490114397585,2003795266946437167717275608908047674512786,14274088616014873714212317979731992635019400595,993845969037969559076463646693601009167681156938831252,134472424723062409663727261887516329565473482249621,110355506171332270396682402819027104447519955096982,105262583033126436868710354741890553928132723007791325388051864,1604372926958157698836743419768482128931013011853153689,204621648596380969407063619046824943100202048361882,883690587417443010141411715751191153053456997543196120488156960155,862311481966456641026256861575338835238032302225819112693119128988,5797046794722860128326353770934429125824163870228904842043767285880221,1200648651203151507954205361484465960949274998606703745976685143509220106264135518072443617429169650111902,4753999269073820613670762747296,303084186705935610504135723500771120546,37484250253795317373506799905510820,13247584645229734153762334567582469939475355053,38944762041267400859782167568881071,24130778460904966055121558346784808895374038448,981873342138933371906910622617085846730924689570502071,6277856098601701557695272303404493075366227874503344002489,24989711405600417246976269611570620,26773880087272767395863820668868029,54778729941688971598433092279447962776218235443151136603957144788069291462,36348603708474949585266953704740295,196739374353883777875567064802651149768,999834471996949269997412914947550249691740590290834890,36348613582981044467807019990554059,1252389994361004062564640208081472282793422,47371851284030664316370,26936159162678652884555691091957204,265865153430275555696502343447651554774,200727544980378624075911516424575161817,30506011840789337598651277476894171,44542201954304300019425623144568284,38944613459447138651717396495078879,297767842154864438412470994213272983008,2901971893439123215611988925883110001841633,36348465030176330114072247071151586,244591987919674398055284643804702348772,25962752021863399894898354881598949,196739374353835422318485967937972245990,1005799587227802531683717535851723188019073313195431399,304684875919159957823821288,4753990808954320580500775769577,2221506864029813853147691788967612498318826,38944762048520955777485337659217388,30505942510102508519258547728160237,25962752089563983933311912147686894,304680153228277177519576559,2700650360901086132196217806466628549219824,304680743416115494377625073,304674839449082445487805938,212690516020814649356227553649929000437,2896563935017990779398043879188531699062262,2613538739583402997709335349766056466322935,304682514447683748802991608,304684875630925183625598457,304682514663882919195842042,304682514663746579753997819,304682514663869725056308732,304682514663860928963286525,304682514447547409361147390,304684876135253575100405247]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 169978991635515310990867481231770679991584375278676434624125903773149565858677989244165255984200496675495917446050259034515427202474912853291193401129759906097124589987335528062210193372656446063433706182907756887693548092987720827005240631767757845726183683490967854945980978905820568784578492233473356763464951099836335275030391680237473473388311596793292105762554985029817529162924535566518487445991732483584976884201858390203836906710306971010450983182629737059252285967218437130723294626357837743418192892341938505659277820160371046319058932478268913059708673919047122333990178883686631335440743575438339162701796843741014801256507941325023753128466734925373451179161246834099509876368554835011850252203328289069622195200885750623789256576148364829143734772455351836825799967324692740090826833431180251061561435604568197531583052858203414836829271146606670053836605603031813941641990842474115308885646527138583276992261448266928949022489765632118264805849185493937803845937226768083718808351719601260437861427261555489069328025428557908204214699737323811985003613426427746753809917008381164847712749917544542674592544587232307913393601705873197990568522024785000760205751465436666852145123150734026377796505403209204529943586437101598189487971654462385572165751751768590334502519775356754467397205185475164585876535257268992524371995006790832183784743703290314281915700965277956292685192854988629200282285212524839412277430420813671664437789525929333615779045074567205318204964374781166807184205349902255749232996844976809639861311873933980132545581883475118776523130255091803794493771775642238262585195731482394220299862507010324163330394464503944115257361284171636777063330130389789809211460107230015555248756251045774042975590061067887521343573905478266242646141228949666359729158057343012317661313575528010155185737326157522471907800756330888496632194460423066613240100157232120606871294689186007925825190467195577304619041582861223039920953069071148644519100682843943905824659965096166398052102766589056229522866066608852516813091405422099831332191625629547122349715695281347006716104818511912638631403600782553640655540712680663362279076456151290932719279581792915392504363365807428421773831053529545083937737122200010209067042998013627827880565374556716472228585369801724152573895768085767676612938453014775899799493526875882905051470918405694201200282735703444265328119746196316373660495705607703909604727937074142582065118636735646472224017454478946358922443677465937487059594356161346519105999847907083345454542536392249155061642299132403211220784159521526060365739655253396494060584778351996568631794456157310618243834246354683928920895162072610019638085182142617130554519415800098240868335726414002714156288828977054995574760880420780302113385402085599556274198886240573958897093953457332934661958811685268787291365721518087378567236874337612273148271882529974998464074130677970495634712726855353373057562973820202077605097332169048507766117493826639435422309968661994925767537781412303879773135916156390915670755620811736893282843130213907403604473243215723557914356000704522201294904884172846831943789858495958337907857331087651944135695857077702674073935046342977402689826667285257413231814264742946498774527504102209334428131311373057150024608936534277488916310889207564280562430999640729523194114682540496338795035320016312606162592000446324209643842694891986370217518482188998934231656617539613526792262289779694772892314403254828958492712553676517456340498072601705533504625498196012276617027729170867432399920252182533406514935962541832023105068869790692687394907938875187997340834844557073716812502425459058018324035508955592003055116697574163164832245721499335120671124098848843443913806958021552854169513724983926564006282785658554331262528284826959972459820160665684775357585232446450252424463362626002982306078542070221118421015401135356703969945320863718063623930207334731580557648745438487290271072508025185664184665560147824335217902419773806196240992034885195385696933357347003089892301521867615341041390209244847654321169753156177285556392005687324385544498125068895953276831508620389876886828842024995007603547908157225650881420)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [304682514447670554663458305,37159692092101738279995128829875716,4714380351523042100796253967877,304684726525533203746690566,304674839377007259263833607,304684285695328028318897672,36672854840491326939714692990801417,304678972456486086734386698,304683104599356929200231947,2700651025758581889497926816581279633774092,17841968310929617843360738850124920045288560141,17841968310929617843360740030878670349285201422,2177974650575431425949696433935590112105999,2177974647817043542611947248771773325907474,329669314638071781238229558939368166931,2700651025515084024657696033232310923302420,2177974647817043542610914231103645591016981,167501876311915843854933376769248859670,92084773527703884619529689950133077192996951594520,22123733203014302838835930271170667830054393369,2482867651986213782816719768465545846199836,20339651805071793386457079898316813857680922141,6277856098601701557695269707127309580205152920558855788062,17841968337514177759059056308309174043118278175,2613536080234747709949040603737836002612768,319035166123528232967682417963460597282,303084430005719170462489519218013640227,40242766921589124758391021220959781,2221528798401352623796457001004328005932583,197395712336280810187316311466308638248,2177945402042579981707936028535229224818218,3054542026466140383046218087987725807261228,29856974733472188510672266453358126,4437010450491282843585693619759,99393352226359819826099106269130049815196421330481,40242826342711010330506043954992690,4516285765540217175348414256692,36348603640773775629360802011059765,4912455596463784703273764951606,196739374185455022727983607828269143608,36348603698803543262541502466758201,329669233399483760924227053562556225083,13462195179564098612079821026119834153533687295335450678844,957917871879315626062822910633974637382914666137916989,271179956122074826550266030353585804862,883743013771136959699151272264453783483364284415868284104408667711,960911027232569299284673786063610997258817632374724163,29856905399157253806930513155888708,64284780483442625395964152784056235250158006090193306229413449,2700650360901086132192528403547118459295307,1287202231928277182200142455520274339261030427176408654,2700651025515084024650464855450648599467600,4516285765835365080527230211666,213346448285699800662161996189672773204,38944752108732571758101295780599381,303084430005730052565807525152231396950,38944762048520955777467745472910935,38944752108731538506212998047077976,329669233399483758415451884721966323289,10005346203930181704189386881977505616066681549155897972314,13070693440453224485407330405444037269443691081322505279067,25962752021863252519119547878774365,297766625527204496146905902017716164190,2221512845718281976917255872349210439063137,10986125387133502929497466014357589055571282667445030491750,107069505600510984579191535567044435820739812610088184703981159,32454083870705731396463146419361385,40891873370475057822970041866032746,40891873370475058345429388405020267,40891873363218994112033057020745324,40242836263157024138059985339192941,38944752137747086342447234636355182,47489704082791322520486437807077098260496990444993519132972255645437204080,110287305129099290934127115014823524523188285487110333007271537,29856826167368552865978945466013298,204715715834702798374653448307358865011,19180029382984576428919929237935317034586248820,388070944092969498205853301,2439314167963033696482458480210975667951223,13470951455340473889361958803792467935336371835,3675935693090362384715450758629729544844263155065864707240892176515101116992853639,38944762048520955777487551448225416,24621411218735829223481280173464315253313902217,2482867650606851451682711781003713915000459,2482867650606851451682711780999315868489356,11062487347334487942603347811156493484757685902,2945653665084260771625838496511064713041555,108675438579187818717323767465488035768119790342804965926246037,167500578049527070769899166919892047510,20447006362761438534693826219873943,20447006383314800871693001177831064,1370957237054382751711597798307469018393708814160762521,2613538739583165305968680361026623908484764,40323926242752000407230225827370655,40891873363220765215667701577127596,167500983747235533644998143027856185006,16815703892950562350283254057313397214787245744,304680891188065929563772594,134469391516822406790737527496549814809278850569908,4516266421989107466531909113525,20446332821815833616573721490265783,1611688954706926798435662228205162447017656,10741033854918517768612084730862527613207647232101650667197,6147282553463826259956853740865220216606338645717607504496106978285246,23728613641384072687314607539654005158759700159,19960139378827648578792758921860803,40891873370475058327346811852461765,2357306247030429951114795390664,129132435146,517877265604886044936765464453419881684497317377447634,38944762012252443229196140943808215,1372169388653326091840809323926851637647065,170161630427217908075752695060433868507,1393964076459937462801909159894836071241437,2297891170954439507351533885152,249905330129385878468601969436488537829,11419353724994200054318148001636590095641745128,12187158904180390562352179928714469308978790740460582639350,2613538739826821623514983831916300311336695,44715231907040337172216,16414829489969284058152785928357830932761712377,20446451717255293780304226616088316,2989207810069971162607746441014923224815358,60630440154038951740570321726279170277537298277236111116337335533617026817,754345674726148625252232894812721878862451365730883335,12261329297853726383852948163681502295496661388139709208331,184525822644445711374027347826063240754615304984342,319035409542134692260915478464971937559,2236895293036542549394193729053789206908713747491567430102606077479239316919423264179673110302,20446788490147275818915402715272995,304677791648736567675852627,319035490671773107753040889792034117464,33184518062266612418000793374693241,231612009564958026451668146430517432187252366291736210297427807130532728018843,2332311860401816176752270936613295024599142016700706691628967307351993,5051103673118429267748898936763,319035490671773109081476679076764063677,36601943491407890388931,92083212246844314605985460792568588728322287507396,297767842768886324823232579614715320293,1611744787232410490595353775695535633897451,2613536080234747706319311071351610974541818,6277865082086399992668955647608576465628423794094525421563,304684727318199735325857789,38944454999495922869927883089680382,290166991311534606006917119]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 18121031577476177921275973074295366549432410755161850185173010545334586801342838004749103671026607128125031762647873883144197705822116568810868108575546667140081432809343090662249707258110307378534084866444819874726413881745798050859116177807371891700533661745958073535493023284686067088641579579640637149182444766889442206170238248850104816946710275242329242102127508680277170738707217753353462429679085310171519082175667348703461979168237183637606119440424647925000068185905207343978249352863452327018154182631695194525733038630035627634899328683989770500308471845160423126497955202786596914682728478131798636642699925677596341909160228284604874139603548385633785312150654390954547533091025717685982008931147609942399631698457630045851850210591653478007133008492959017413307750726983940085478229880122972493968030916956189140610314976740970993846956899277034158327047851589908670419700500886272514137760011163682082706360981347687790473402636587701387758513808014517251838241639560482820324352240555022085367403726851133400223109323893764442611104528462498237039812352122050791664427080763372084109657447668901001029026184706297665924174870011670479437269044221798345384517910713782988382249357826790692927177438892598404860847855608272924115640470681894414656318427264306489209174397512747466193572949369798545309619121472535992082261107969842844019851580561991404001794991306209441410053391866374032587027052826690547728157554864491123349579731608529566755737826344006992948923116775120786328147123860290311175899130884262585347295446083198473287912793877255498193857439785378411764985398679082574600374965569458152243708861874228624066056298054528070429534984916546190841533665572657623792243880823239069974500784309916816006843939848782749816195296565654855778663635543788105406979453265724118248661568469498687950854126969755429576984749517949797904902115056373398788860200782131721216341992857917249456504176080900225182644303779309604214386771720989998098359128963447765863250393397785218572484611346761922693796280287026848427855694424014434252823671960059766183545212556708139465251458499730456662032690612308622476668017145501442230593707444942014077381421016280519942028381153832985954428007308614491756963465412332721734973138893796910348559084846811147153372204048971830705699770993490690646153476964767451650947834395680156995957335446097014438201524319794035656736388939742432395182109025353972979207876173631476175648371648143943035357119492080974277235907510315158631439426202230588947006742986213744748423920646165874970205389394760618269537269656894414982889672463463597135995900619172306453504757903623161345494159408603671387399728585690428601743435978124881325793996513432526265857386602012737592818152241842283848637997122790667711737149883490024193161701835996174347921903471920929994986373489094275534012952290892723613979727883933252695352918734049105773882289668010158043951664594563228405432060374281208278947052146149472249534551095292070918279872104492336876190535687844336630295754351731621756093299688398335840789222216243861906149559593376311526047644315326788443361501454488945652160388037279111328910433486011550389057987769442474147371317546319188289825887248054669098358243260155192781730740335317766695675613427742510473638511660169653827048843734312541416488583229850813259553418384058740679697840183696424386975376749878097140719672224222210335689643889684450071868399281641223514204769983289426873230329326859597310977287846246805137361132514117218730218484618467345504257137694379202115666334)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [299849024616298727953700865,44461240662437147047417496931342340,36348603708474949729382141777057799,2618983257453969653273945664938644559239183,51428197159743677436087449944251438931047268237659556204156946,2052698229119941693149811286293139039557651,2749651686351610023243881514192443552438293,74124259742005761284211008263568474283419409263350233081944089,45600675622578395650077,308313276691513118114387998,36997254528935653899748888864331811,1370957237054382751712814762690728747185230047623911608,85079760449081400455464666460317653247,696973397598874790217730329880121982425347,20446451717255293473909913005103385,341258444614200906684619427034428554374291904668997932,36348603679460730148707435671460162,310731128330676405767248195,36348544258338844324355649970379088,310731128330676405766986070,319035409542163709137169577758471625068,297767842768886324823088464426639464813,7293080288424445786190983499832544456056889573339525875972266555545969,467728372034412142299383083891574059357408842347590411868089913249254212737396,3437807912812536085280834361893233068646758544965202627731238177315189,271180037053621070811828468729099590007,112697712195487776347434613635464533429690358426190230942259577,754350425007823467920065455850023458304138645323258234,2482867650606851451682712087248488576194939,134470283181828375572295121454336536024563126409599,92084862730686008700551246008696215450691095632256,7258416758806454470223422759089239553942824079066598054282,1611692281590009251704896229964338562636171,186357873496673804788804269283377441332107205417357,40891863459698680045196625021933966,1677079001518416738743609779890046857157007,3049097510542655390854740217764165666085266,1643334372505383131357400027602518817533994791449532819,55662153678120528003822703126166439424174209800042702141200135444716984737,3437807912812536025415899839942515730257665793725796894633958844766626,3479275619725654016804185228305548730739825059,2341312181026748590427299748861601165777317,124681802912768901356293908687276675075347960915750029959239843018274626829365128896201729722950261166,2613538074969167414717455254639002085890480,763346700789876974786433787746336321807857978135222709,334986145491582700645213059201501960630,230707383679060337624736165796324055959722379844698739304199625570027919481277,13757323309186106541754864606425895152558054572258964675007,21454689053697858249261569383228367247388318147,33332292827695081850920054618373516747090373170989777796720737200811321808746290354645,419654286771458428745107129285106537895762955528686018570985675236,456886335648253153442237974050778769129784312874348680076566534156651741321701,763346700031624414116350537109978193092434903592999401,93181970322164613733816980663471348912754183412209,16822853689209326318823150014443863042598010165891145135393260208545883843308397021042683826018815]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 225593639645420794257501470368138521826476265357124515207088427886285667617929082367141177917454203440633276892805744511030010991611009166757441353927170085120963737048355400404190475068947790981416639525675383615754682615675682203640721182025433270252953470312737292028110422397540325558361729983681749436314570030609911501155545788295985038147194007538946352623720138960230023532687639380223454487336860173418036653771328952967920654281220430767853763364134016050870723773705099295413159851127471279530047568822801296576421337308072641066197875442864284917685877244693836277893224799768125759166330206783342188723186910994481684987531966859439366331736855204826942878523492651690273454369547477472358114118387640073429860863073795258042765698817802197910422277051853885195768890746647879640784978942409847210717262215036419723388454977197202468936544032888926804205108664237798780489538509690814698644859051080518546728706002960255620768345647078959309903303748756456309432037815292169478480786838546802360781287553839935309150375425753183714205444306614860401930038567313825781269590233400294782103205965943038549423599300297755636689045971222087346969996727956320235870334837489988211856411243979580433628760040601753760831857619310166836613911064132662126839990250786943960498461047124567968810173305159248296449814204157889170936667534640731979483861923310309492777909226530368466536075792628959375980550105233539591790846041678583791557816617158609672501580555704990399713952999333593963634791157143223673128541480913213276276152543240464680257025551821666066751415146525614985571222579177600641276135518864815387165671205867596602846451154062194930105683057624408909468383437141258678355837439553665378402518635438926532331556281910698055441674851588362418012803684023048429167254212473964390893617765779947540881263826162992680426523442895705045330621270964550050678137331316140123360004312971495226873965015518252472556155111656759817895567846963670652994309761039811266096722219960800755047159387070810634750920574838102747594376206976784208397679360441560730920913429303923938681562458681140164016811838891184484924701956666424813814197341649388941603258683963982925865987931896260597637594983772129088254163107619414144818130828923495476419469611993637389579616611556339938526549998596405059840286023687314278178091207842273007294007524219972185439882780297081895780596930439172149715502383877017923313670458882503800145347114576894282329203710885726140198534290450683800922463991417883230076976660916504580528713788548375289943045576068621791539092292279974268928711807725424229957687280560994697285862027455878941123468951846878906696815927559426483279034178494396984142548959194066462026446193678792016530825940158301259280646560495840588766479247657338355869870337394798602548504764451357849795849916292711814834774620529181747770254001438987428070470550651819726275287271995604790066048271740760825761938845811236419066676245431541095456390406788864578527537252878962620841445829978917026184592867968831696193644286496792900601520955328157)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37484121499568750956658012177537549,3023791025241973326767997077071623517386714669524746191928643266754814300526484063,3437807917633423879621280656129613355633301604733772661740564803066473,3437807917633938813098289281373993088124248448344330193554991523175082,7401176776616082976143838056740053027412544439476171034847719260428990,15482510456825118134299229806294349785514419436498343812934628487226598409540091353797,244591987909753951450911032740913126086,1867692047476563072350170621759603487900240632396052078808666458588923399898929865,171006932471904293928886151939637332977919208069834,20446659706905161079362237061536463,117293223368391777464520587469286641723180740352721,183034379881447408718910745360762812527298967448974198095232295009560138326690637457496793,7716754812088869378895382989665671419239963354,886037202002653917893194990393564453698422565815556830,1439799809153192736267573044252518702983484416239344354,2941594590952405942802891414245,39025891686939104270054489901701883,16714428880702844391774112766696200,8511600137222699104135257962421024010500565504038359381531267497430124885929912834824958350826291,372204285954910357231648030507342895943,2776874275948872114992065873907856107314062,69727028324128351061076038658999261477838094742747434387123948610057437250425708857682718818308299686,571203815964412068847697195019407037937688306907362753820217278017857572535728689844225935181966349540332,169497016360015318738269563022221908973,196739374809434833476112129786305977326,7562936456619796044395703933165987901764969099999770157889432062794736,3451292827682102442887071752105665020304910356498083229522922701462527]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1750865824198470164129509155748391240030403093945437501090164251829834799101957546626340688880604110399015305714070298473027615242630105864471130058380534389297568958405495703904692924712610159552438454593043508171189831693304671289977110661372067915228521378429713498666626484698846922718620361303626180532760847106883874862002236816557308493120933116447054969373877441448540420485226114638381359674379737195962153289659413257000126368232934701462971185616306571352211328926958520751065929781378742385549575917162292937370266814413647051090725853879595675726530827195671838645956857693108567657229054830391369286516406937065421063800277279346715971438929970081177811530961394156306863598008605814445983598780576734580415380507458289178450941927917892707387506284228644932069505140976643783242104357668847828102746829181113737637062325889986617202534978170359712761741901733887666220607756795116153912743181253699070733606508655600795390575560885056320500705091842885922183982640173640210969090309183758123925532363635859449044663240545277682864776872531158108251874687895844539932094717512740693645822261385973586650715207182815618817375457226111071173748129552449401784174601929780836774414329519272083691992996362803848313790171628868681289306600719214384710569737235727077925524294002945641054472741232048665805186493715283464790039687239991398316008988078690450264045751303813588492743973556755478408811146353421615818238078225347203751320811184541010815201155818362742421036533919099113698299776989839425104182576650696288414477764060307501046949761813085617262665664014982037535597834395882665707922213348013145052831591012634615903159254368264744321924422702898694401983514266557265798820646914673395057312046840480819414665024672622049889036387678208624343004444976393030016191229212172911521631757705763424040981648093036301111078287989230643099591062739940053286278281147623714889423214294597297224360818655320901796774078058791642863233808338839011940370804034193391063254317320274862050053738855906846448857393803690696619141085118008357448345270319006520133630263002311757503187066106631750007230691237474757534694913906507628163747285725852990353220746650926176538649240370423288346046893393997676093553795223862306651759029621198128766784818499309300367842782987716333943532148235898539104648279505135498775467790166718514992370086376836374223008953967622195851763122269750022571988660282623798691136138973424030038402928412407634468658790133282641707481400054910194422621851637296061807386435019330461154787010603430928735746547951823764683317060225362426608299758315153849072691065089848486647359696552847757804329644395229797436453214660358671042958465940467168341313776995928477018749593892191329979158294910209005087328357214364732107576242667427109417352471301565644212844007733180849204117904237189855465812003836)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [338973829469033928835085290077565066399,126832725662331269743073850310162067569800697327231755577493719712264488185553778871737505,311059148784861396302295305845073386658,1439799809153192734937695882606056163456096728716680360,10005052861550576072360632763586792032583479489544934530268,169497016360015318738269563022221909292,117293223368391780953104951280611768917470023359831,1039013688625654724662375743256750033720837229481340794014769900184084249445165190691273416066,15300377834771367498044931475815554375806780677378075675103565159467448410215125458400,26444811224902974925145530254797738733438770053105078621340748151104561970839611665889253926534200342203376156446296180366847]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 17582064729404038907545581533756781845932932925609008973712038698802701886166394222838673566930363582443426207415367173021793858373805434148781219256833149819712074751134282739735285717078447877250736947191772306974938362150732253394614745781683387856771880401847359360746491176938971955366404457127663699829148680253277368209435315582666426291981172686408269419488835962276318410317029239371714840405331170837759166521852985955197703349548450471739602585824237595467780057131823473449866685752429069008104408322838725845796325014377701596991097652380856726327900916016179144688335412722332928481889698817397639423841380613784601385438620267769022320343028245533308112041091588497887820323476978620751726543388390636757866679602159584838976539202810732525202184713766525145748422199549630457538431659679194307790758653400364375295038946973267147343365513993972215188190071506392511876066458182265862765685507618663540571132264254916367124334015755404938220229138420070833731002929353188611101738675053311408951363684320764966384352863638093457259723822088231190874318434271255330003536606964612746658220087624414424128880464656950449493819615809657890231732938888418495315448072801948273948438995135788970142576396842773479096332708649085377329817436433795464131096646149892957888555907340276055960333914023501999483162745524195015203189439487837526844321290158451686118950421303488925385729238310169240237380772475378668076801699519053014029334625391002225578732102881958080447769840191108913257699262182981048504894968187501512854271643828075714781345617529815015042305024261000973239765514141610644627707926598956892831604710828285386946691315359171088659224013608120424901652755962271047084793369091853785463134810360783183551871735475485697215080532769139003035332771296047137603751755679971173165374597941220120535703373326074456498367387262491666733717984162691500164739590325271199008298531764142051926420290851293686481525770653383262427724943142099382175917505739026885710848115634899772612402442015222424523407184264046881988943724507180559678991761336043409585900627708206580487516432643084214814456570572469617915914191459370116274308986557268718356555699595408443092378925850278329346683968724140944242173749757368630736897732940281109394553210086192129142264625605143182176752921962868013296595659756729894851811118784122934805785610806144708432675731277090618566698791801941701850322810520254070433717446101810987126442234585454634739931475983838155530913062136620348289059663765838281796655202618431736379184438402351747508044613029238402395175811871472428407322356729916888478306193822306206753742303477206593788932032852793892999871516998120527269242941751626272496237128688050342468314856951284644239329548047899036884359761223528557251191583391403328503546731385387616191836248552514281091682989868404207536)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2983765290179079103261901674205319075339787,15482510456825118134345304938554386278663450718735130366919694260631370891070038711821,40891873370475058345394195441426048,41378651200961074779814674208366298,92082320124446999679465842095300925840064300752608,1889954889749159928503323950963665745302053153869426734970114691830069849661480679,13757323398703973945198877515915725168679561233210968252136,25962128094038233149460105430834936,27686055505242102130270218420140598362447186033989863450161124432435727491478735036154,12163321420428735275814719365679841826739547524187421056807,8511600137222699207891305170763994022944216848829843621674715484756501471369181915340149618745256,14767377035492873224244865612652476,6277856098601523124522393792022877096944932685320612650950,2285823446460121835049986203869372053015473279708473860306732001167619156999370764585069387723,4697656369363697715237816478904161352402347674145738757293792504000600874768181589258931283399014904764669951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5384300177271990483023363511972547821589186642388219501656490271099972287025598644252668656616407650519950217601531299560254687920808322287431226159009322022605493389761418734403345505955608506477800738386865506607161831520272910322748742521877193459175688997755523776090644642066463100649124831319021239360717002851442190874881489200207657766351601760527028279529949174632769061791187943298363549222757777626388868933403003885603758172522723947127081683144272755711439010867917695025407323970554627625100059929856985034898359108250838055806842311683279900792768607335295241271574647572914314534271234184853010017237923054167680779346247874867777017904897456186633327320829855398469841341203839291873103756209380620847795440699379712747350031077746146071908220412560400442936229118795418186335579652019271727563306252880018233177414825997146837988905480963394204452394655540640528927925559595528084316881624775623653179000759684642024426147971707599600170438590418297226794452966411897337721828261503374358684723792803976019188018555625505333395290377503885781234883627619694443467618183299111767449889290646330118375322559569084885065606569574987549560222076862875697378565574339018821918737954936288892827400376658450000705656698425417782153897129653535635037141036549418097373949629476784713125852656812986974141177381571288014128459367658569541093547537434328251636004529657076868816554085165305888295912440734741047316592686011023257234237287471744902705936816762070805531970944250469018988359132029252502180571398067716663561703326002996195117674570359419887448311055641203262673872902607759497954131441796435712228978744087722373763152624393469159421348634451065961261633502084461587861447305940189843560239445879431361757529325170176215489307402873175938898084713278466474890380532168074546786100648061276503550885151717508440878937125070054912188282132406866923998676748908571092674295290330468223116269606668806661204492237060054836439946064253044556463683970375031082621784272897728825364957404540821757827196289878509304852902088301054678638812541812637079994471174657995696482182699211250066665505989476457387911408618191009616424681052614882985796619318582038307457038896703704269037476346415678541881447183084028515714176966563665798457710019780427271481256964618728477998630011205461923562438450185052020252072263910887914459628820822127129282223026927853870615327587435391738372040376092497005679141078969500450985240299755118213669815341400713397953756757960264344962644635056674440963564290623636942571008915185329915774997024893928989419591844663976473254328362761983747686365935603705180793454655332842625562535864014142600382451023376567233385055368814395983048085240336407461333054153985534513429903547055772746622249770770959203175442981047380727307200853493048511565765213562175915265611584779321610010728311357724819864)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421300394004132958095323755435376754052099046582355559465925124119,278534284329683764153387151320144741147098874749271693162662561083420296274703376032604311,1889954889749456491218117629143030458238731276204798640684721027796194497638015156,297767842768925011777625821053514588344,285800165773683075890510620397005119674,14274088619341189057571037271926930844622037185,26592148179716883597828500870709573568377108981694915206135900650159932488538706878659,1889954889749159928508948356757127231282088728179648268820336328367620357447852229,127330231031353160246899892016010422047755474484937970256696941725056602059997530669392087,170161874014224116266846840320447357144,304676168137035910117040360,414710540186228981620488595302143611496966775541504669898641809726,1039013688625654724661712798159974665378291616054298115815219247149567930463340380757344493917,230707384002591226608351614932984708665309817074641495570737732851783724441964,10680974193293176066699770243645920547678900903399318147851023258358159051851177643704973187457500,763346700879128960229239320346161591035524009307251171,4679301660927510058345591626712413763389879167687745326539149701184733588646998411905042977912540092958876159]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 64375768495142464580996440832420393630508789028447867807269350055853359409629951894468450630432975184694810986145174337584348805661916966907741609832511739386249323133124206364982807694619111643229988528773708556193837248608080671108294009799788039332866786259202067468931384889708505421112241937718886646237361980919189122608045154379590739003009654624508789200781413776047143125408900942227214358174527270631457598751854157249992519001980526984433732704020159056553538536131556176725275620924374392031905417531427909949046959638426434206957820399123369352950934777726409757908944155066156902202985146947974374170023219347268566874574131379790487087391703012807472816202564684983241247634141008813533181995132284548110698445737031278018858176182718036486177520979602615086603725105667368466057622692492367334374530523848198652175316955029400432026348208459477375096739361551586068886903904013241626615305578378574980752572987539805828188632698670702603407843048311594702820859386606928966754501329303775838305914612474474870847552955403240332035042858105660785909171400937849463410698865311623839184470580413960478179762297360255878241918913048486872329563931109691375837987696798792030531513591984408566102455899344475220236559805185973094534922549401704499434633550940145564174060006722961981725212047953125012295490846420174976106751721287481142545359809490433185786071696299635837867540300841328378826399092921114725061393272696698288079040152744933115898158632326837910256382932444457415759741577163542468397821898134745968684048717317588527624893274818088119236120415587457162868416405159903651839168663794510228843331315479835314612189808561137379347117945593397804744472674820345565914935762470787885036124261772851537028346883048183818772695981005341795042574616965667991322490786440437852397673799562217160771512365734273769462719930474166574253424662093673375762132996156891879277165895086285566737205056483011597629017715530209020957596231323823119176871677537914039617649362875808616573040595798822238613033646333632649215893542783602255461685337965085604819826349354252929063601038657307954774990360369728084325663639233320689681890827463008069809361114962852321215473736312625996230833991815219010389423678253686884778549060303032629849559990974501880448620262292716287049743587697723796780418297528812930134578334974492506730561391698402199797026069537288359836286858108727055532262342110995274009072276729434719561460742609940802660427403629870721588874886538446991485423691269643326883277239683254814646527809779502770466439083461151647106247277197204574903358685855828223663353699167033468613036749453464933454207392195293466627989232947421195179246690848068729326808064927636013619984376742087349516511115276329945206844118896991263828857964988563878773614735419368586556624858590279947823646502930155749278534700551944330151372)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393964077190173571861491264515193734308459,1393964077190173571861195233878089473139308,10544455382109701100217297728778570459583813869058145788535,110287305129099291424787070178329006494539383812445403460543106,33103031854804450847416890883318479,230707384002582999085564984955704007724864346701617210641657029258898569274104,2248360270018290800717692248827,1372155428026574984670759829056348108661503,4437085405367838472087873823488,33103031852386599208192030580417359,1372152104875812453021110605523800820294511,957917871879315626064202500735195540386920510324482986,230707384002582999085564984955704007724864346701617221521989405790561141629870,230707384002582999085564984955704275344710386886435959696451301028359458366386,230707384002582999085564984955704007724864346701617194922226614873217843700660,169497016597655071893666098224668517328,36348613544294532688310568200709073,230707384002617555083591803445206680265037569139338601330174600475533235037138,230707384002582999085564984955704007724872987251507198315575974678433542284243,56692904687451416618117996442585386884375703861783897548996796613398635972897529369928758074939562183727092705280719059398619140287310699474957931349290160719242239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 650042463175715702974132362533547101624287162257581562125002131143168653225654798793774371096359579993525832023386274527393480237438699148672070007162711804189312006945254586440265512296505018713056791760116882668311876016906043968060376861414401693479966823050988159669428873807037496736464738860156448648605908564530961915556874635157158256551314993591525091259797740478417134339107765284422195550716014767633063676250339566249177193834725847690207090431475242138902681605734204957421852589725302534319059512547947669664279540561479422568046552475208845430136438506433422273209402778526219060076731043768924255187198179627087729201503638135112920619382709396743933782865937287119143226040600219891496140552014340204774887865890714214949773621893337050536928281816751794373387625520631920855746884155722632076283212841075030529156530254970381887272278620488659282138286184432350076745154274411410328445221555021987935294189187424874241989198065952898873503396571496126233144584711887160536750306691271364979814983611531529406714748683521777624135372264059888961062673022282736802510046177473370340003843239296132138134769389833015143233933156064935615155698652368625201071736007233261617188276249019446092845920009662269167751137580183493386214490455316006845019817824597240953944798658374347599392628623329549073493128718758137914064624493306575700966073002703034585156432912718722470565039339378396370251503451555709123826050547982847377203607231557991220700155449531941949439156603527582179787944898944188435951568104151813417527245384254414841090315917571760887824282710941564470044075691444941714888556539705295246068747818237264058153943457419412027674546036154630818770951283215360531542259701262756048765971825825811435195131090037004230730955092109568164250816198311653125568161344857817597079139173110984085150475011731972213253375547831107941148320013634511045590608374263536424677901781819047867152382001879231353775961530750067663775672234658236340612228043705599840656924903646024215844021100057845873982439821466538535654252659581677490242145494881504818361119446654042850707115106792361051794125296280889210927036431130235015925130502718734192768985979571571943779129512897331706504378370523388377506496539156446495917752520913767687624314419791077608697398374061474587679548928196679790405544982978680387130068713253166430307154041738215952563675486882982505203070073538106500301131610190580219584833731339478328137209455380370886847660461576949832160808911165454868625548673077306214002344842159569598809454519726361229451334170522539624769060135201810401161041396399024573914459617396123511372228078880232015307798552220489548649647110476946433246393181693692450526967229677935455971229125806331169163059141928582874821278373482918014450777318299108114636569155437613134441830934634271791524848911636715124327554717665127076549481783499146587827547220016840581849044)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28162522461252807505562131952600586880476604821974755239529616073390400592,329669314667782341296679943664056050774,310731128618977150663140443,310731128330524672088613980,11240697265729088385530793521557145443867042914,304683694895006758135669860,167497332031990796099714466293111104613,45434875596309772439126405235713126,38944762048520955777485350545695867,27098388727738292781167619154060412,310731571538993303296418941,50624066027693470709760925241276354782602644687307885359768728,5392404042364013760587583887617931036706936521964152228000059598840988,6253336164099922617634588191552666803066178025914429383845,92083792115220801366359102230039012888864771417254,107869958671444557070592212202732888936385672132788882623276199,170161874014243461588573676257850893481,353584464723875827563219733036420637867,99637564528846696243216317022970399652376364001926935983989934,7258713081186426362198081830188225443770085972603656479919,1372138147575851963581154111155119449187515,3268295909090913988742438036668,4437068485128946540528741950655,3169281252668854067275066942656,329669314638071780352785843401309693121,329669233508433365746104147612304549058,11195665625187754118371030811754408379378934980,4516306319640423952865722377413,4991683760158262372412042159302,2177974650575431425949696542048382334936263,24502874143112625009266541457876168,40242826342711010330433475649774793,36348613582981044467807019185251530,196739374353835420842782479635662283980,4753999269073784573876213425357,4575698425240308019120022463694,25962752089563983933305315077924048,12132977566694313943591423826176653098322502866,20690553754882764001783997689242835,886037202002741024197195161020426466697548553378702548,11240517593316284140559790602712349349251687637,16414960158400128809844706424892042843464672470,1372155428027060298278788465278287975818455,112692709998329668448637718838054049192551502020094054952871128,92082320124460956816889737997452149853334266488026,167499441897775266683442361944012006619,4549891071638355204385110300131858758770992348,12848960464113831284714535611809212740503681601742701700318,106263020627170950083760410979392262422006818954635249973306592,1592405421380752873125748561815830251067470930804253921,105258708695825956097131514980273238888610954925605628286412002,72155705657362111002895949036079538917862441157133232712188352668204093588377061666121282860856305761709591733475,146563556055008547761152161536486635522018639320583317437420244955904670555205102116578367689562629348,4415972265571236923769334239126186433024468198,4549891071638355204385111628441567045143864551,4415972265572616196957905085072841903035229455,15482510456825118134299229806441475347037209815761081972591944613965725096559736104255,204715715834671364975213941032007902528,38944762048520955651366955906540866,1393966071924682424036150022475082641581381,167499928180405556846685500115184264519,1372162077331204079098363712612887889192266,329669233399483760923632574006180619595,1372168058857185136608267315591181822076237,4575734694490635975088954451278,1023782637246374174374468139226923248000985138565588305,11770559574974786051387161253940345698149003810450854815059,341258444614200913996833975057638725687079334980986197,26936109643867417779956117622105431,3676138351443622361889167271259669847502405757137128773611653705975467131858888025,167502199810301719933835602746797499739,448747355682316055334363891953237711062779784750294111059469518331445550556508,4753999269073658457680864322910,220660853759843020688275519563981268320,121319088017330268441941222807873188454673724581218,50624458370494252200063540511124638250026621737575036473320807,4516266421989107334573065413992,1372162074978206872122237439665054342194537,37682772784944875643529565306489159054951182615973624428270972056712733245813177080926031371841337152481121994087234751538575,169497016359982673608943130943533000081,7258416758805740938943181341977383855359030513885927024022,36672904358092898354925688955774359,1341026780227904120991067419913275510641819973731132827,1687921509249382628640734777518134869566876,106066052055253374378616006709414770746860620748134792890230174,1372161412717374571873212284333957235615136,3723869935167475473622320817569,2786688623166663651765503037436383724145017635541844175344810517775330025956025763,22392612131991751801903781918123428,271180037271496099726842235054797366694,116933333969643020759790355208359121843306291799466,20446451717255293780216265686164909,1370957237054382751711597699222698146071655949950920111,92083212268622386088925522452896416045051169482160,2613538074969167406256007535004725597840817,329669233508433366337336774863224251826,6179704543141480241560528297808705520250165438161534985651,1287202963437326636231403270948787185835954454936430004,6147282552860954750196373849528842239743580014822858645318484696638901,4040897443360881755720910546359,285804709479109633116561196507926570424,17841968326880353792779729324970604768652699066,41657524960963959850114272443703956408225908237755,285804709201811064316636008327815833020,620653752711887066379901084018394803334035745206115748043008618086223208880459771681808393764261037313832500403283397,4991682551232749028954397648327,213873276907315967047689465507152410459850292593260723183727935549818269588423851730445778,1752049884424732386675703938800837758003627693448991317635059126153903491806032650533572453848,184170617501954002920087623404388832790412966241757,904041075565377960457137248679353457847251190360090081,167499441600669652384740437931504215523,1664378537034692266002733321218156656981604348470568423,26611551471291883068604057329116648,3288099321908715335158465963498,180786691213871151520742576019911255531,29694695637511465467954251117864429,27684921669106388487935649525743600136871643541461607710907229755448111508091683317234,40891873370475058129219214572824051,3288214185357366197390626137588,546329209269126762632302446688593689638892361587204096438724306424,750430433181945815379398576720712732711729806218020373497479964154,2177945403665301505436891163425421931095548,27748455833808976500777612638627326,24844402319222377032782333273516297664224699903]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 389564684258562448558773334598091963992740139593469210141890073853203828026052963129553400825589352100417140557266524712692487479301236074408748072026024258569960171456573614840379096236225858486911218301673666100240486730435095730500384334009428164584037553824728776522049291383653361546865475548866044449101837702830878413913463260846404905168345561172307756519669604736751790677920808911410962946169659074291779265857409085798823922810336252613402132782616382892506189314101281051074345410916729003254194011184632885553297481777734533912627506293219602271684710383712724720327868217557846668761565550358751627518729349529563660892003973707878783696660579491600550534709986431957392478094645676471109811632466142993733257278806724917613126293974398284080555497437673268685556555337193336043654272490695476086367953682262421677516533625283848689421424515075150006297702275531130588007317380358093238029729366282422848910087292278593304006622451639994003438875355710873164087441382738855522557020071456304794481527721736379069059505648814737771606678015066076303121289872700589144091303197878686712249848977052543191868524830398522962606678159810362843317679568996712376373159863772532648899835896511189573182982912334116649877586594930979532344402016976942672300186489240257263022433834950814356064319968467726765297174641012942031241412889547820746271731295561179466386138171706243923198641362860115537363492213863332533011770734887095194152999710499003339775801025710190032498953994106619760259901208834576511502013723210292994036138934492188466745265992698101696841960678258004796146761222873478398292725955431639161605301719220493090206476085237514742312385044507075715823886197316518375007168976998317734373654617289015349365405892267608768413573661722383392170677497379810246308550189810953708615952129546666101574032392839774228653831037248112297428738551719142468162724107276905130002923530686757344009704822775425764208317781300231427239061661846197059460806176213816624105271709664996906586316488675690097371230631635115507370933663108440010675717408226108385077133979623077969474370981585804050910976175911349217870223456667904716327115568730670981535143807584662361523982791754333984350030991103465576020360971829193304908053572795185538868502797848776676355244964964257990638211400480922481195905088212593887000620092659493509870961247525200194967277688982042513090367403623964677574700101308441182529784247147976295278007587755991435886025481999677322386595648301408518373280753222389196822343188210029560291564509104908490178987929815723559012327069390997910747555310283828384227550197783033143933829082299693579368567147084253161770240709948388446551994701774004835114612892057926863111099441300480905985733261755453510161490172590716048403045738208829974838424629059124075784620652744617808967773152384977106867121443354709277714702852444901488302608886583892037583675666230944580918145772215494183234464262285320256621988452258786228108661396705581722724392935937034449878143930126740975418935327388238366695000523527500761597506396949277285761745198048468027268423146135285485200250359573324248333235200583212115112144121628473340969586185879995122799940938636244983295800277687372196125900968651935439616572427508383149703521254959623960057474061110867425361567362829155465095347473760222760256312273999179041441364731523111851650161894167841971607792259259505915667940902301)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3032763954983200321384562113129684827776512,8808056099783757748957933559120155517626568396820651637172817921165014066884390504165520639196933594816816645,121319087369427323371008308165183199401885728613895,25152634298079349000968135009576458,3307908780684068553995091125771,3248459852176353591022632314381,901818457431967693681489370957948171081484625212787758652325635600,40891863459700450932627701137974801,4991682551232622901767962273299,2373975297808347677849115158994580443407893,495787893498652666419534360917244759759408458566586828832015214177856194520602,4753999269073784576075235337755,34014232583080550222812712390285434417471441739973202957039753156702086685,14987908427791193491983169240438849715256567327,1611692281590177662325123501533747587851810,7401255760835104158152962063052049562621053392588234060848732660213287,271182714648640091909936496009823397417,6179674599529399421802280532147655670729726334352127567402,4753998063689829875785136645675,3248480404210452950499029427757,45057997514904696538365647816926684947735364161433357982243386519406257715,4991683760158820860556136326709,4549891071639085450359005602841166739734111798,3050580465614672569824460449337,40891873370475058327414990164371002,26936753373896624423361110571656764,26936753373896624423361109497652798,26936753373896624423361113792882240,58310428936445423040154049608007468084591563497910186502351066922830079555,271180767448148981820602349378037622347,1484780446829603364548063131018593270908791478887556685,167499604147192101635728553459038299727,93547345491901331278055771161156297258700495922781,167502200364955679999479494814927988318,167499441897799447266140200160864020063,265862475864977976021049838185816270433,1372156757417117298083169204237485400925794,2700651025758581889502649183064149278991971,3437807905981970466442559746544408036910642218041348789097951203010240,134470283023916752339606839867814281903061489428164,22342582215485633475502319269889180294628685195865691801432733466809436686883225708258,28162522461252807505478321775252606641086871421601759359434105847000704799,167494411364963138232635986352388974369,319035409542163709136052652065534977845,1039013688625654724658620748375353863405736319049524892230461343704927542469186518662529525587,126832725662311367756179290573163313404020546758975206571101238245230412899070613242619732,1372178694547539134130469141089359366498136,169497016360010485101891147282611971930,15482510456825118134353532461340992308874225564647917119305895786841929521419060881248,6253336169945929161513681993632390717188142008210642052975,3451287890565583441537131919338030607790452417074903752433226304595836,20447055838044407076484926832912254,754361387965303112669086145603160492332185023490172812,51428197159741119317551268021589025749693207008684907493205906,414715562971088914022920442199364975518979600361817274807786940316,170161630516370148399230243271687939998,1889954889749159928509952693034789100204373237872060195227770481792227724782315429,13471022277275381694905408898638493670328280998,64284780483442625395964168734792095535047210291313640053417899,1388519559319052290140781153099302191933357,7549614500735505621530370154285913198532175590479475668631794259929008,246698432244183242692431211481023639048797921814172798480122740050996512666119479063750582,167501632338591333717967703425415686073,22068687848796336359231651895093178,180786691213871154472293705198686742459,1372146123917382318327371863961955444598718,204721557802541105803302971257505064931,167502199810301715949122666061881714681,250643376309024434926671513173793868735323239138017420529043970024677760340082762447043435321296234837642141942021149010074539704256222778025043279573843744116642523135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2453356243881484728076987963823452705784542501949583348609102753606570478447898346142399474509086486108916367777855214520198333810613370021908351875013341107237485377602789138898366144609430315045195050070493262277484242381520152342317540054734671977224912620834444437903013396506096002753986185069112554423468320515769001706791879047790896127005916119678198990640933570112608603782006697487930819122497853464503806723382474201072673059403973343519449396305370757284544310922115694524994536634163491752177171543901360808437735279607538695058247772514034720272846648837005470707508545690418404359534220728488808659896102445090634520464515486081604672615282474441732399443649334633968564075586594081128967856890507394333987419285004250288578722016742445484280751460934155452161728138608482237438108120001968588377529727011868892845390535697272010463408021647792418924547128596215458957598711753316958593969235435447433085700439920137333388395859599338355439168773045322480124538998169930928085610701163020911661657230412075503553127951073949433252319189479554567370704288043943891395263166723584480855790347358990163353388353621938003177278192504962484781807919448597508387243053818534532660574777390486581197997477582698739656218308916640030422312714195948214772782889166200366472759647376284484717855900743384592778242918915662592734850253883196509672349800808750559371333495963238506045391713155997780657006469508361328207017541731747458548890038064023606235111550403880570945853056876269215089854072743420353486580197311076750065830564751442808982826795457345924357024821066161693840215970067815453498919468524501552793017734385453604316392191587021839866625719064363983389398158369825713637968782291796365195559821987072316134481057429357920501446627325837248393112274644205788208429727147388003161450328425360786004953780432793476995829189086535259166820513389134948294320441521807785776664266501429798514110960329463610347057141660687195977132932297159695378794822264803428002312285605074043473920106090155364563057123068690973262220175566139103646253719760703936853973880181731478283039763990580505229457832962212070131034067690194378702753596115056742674055664348011567156209487290960426042523679180844339801611971877543564488468390406024334074872347090225842611338973323177601350869352701421012491813754733815693031872349446543202654877191893694484440831203145102149435222169483899031143389437676873617229862028500662449277333683169969735813413965345462081142902912790403632670586553334809772560511755284978695794385150504929717564101286634360540318646358307918037476043375596301274982440258299118718940579863582159054751801658714806926152227639321333976464537838189739465211032073323038539482901432936824271242119704111529239779516272982005414258837786504398092276558271528217432824281512921749933072242022110645431379420683144736761968977430727168312074724616242093746766223411019513517572759943766509827120835702404016379154250193176068307102723763893393609758693327418633159959690135776048249501781500383753497431008085508)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38332839206322810305757250007040563892699539822926292151989816527660842013286615304594884733677083485803282278420,40891873370475057822970041059813397,58751844202466653217155637733496859712898706119804372295287680340616882198,1372184007321346189809490050714519471433753,37484250257424161011815332364724250,6253336172868932485176148666654899121346777633879858915358,51428270752456538620325303120558441495624811058850756052690984,20446580483577612223700399417370667,1484780455749983123028109540381003433279059012628162608,92085799351090658541382049210383604176916630120501,69727028324122880505475539148229771868678838775886825489125585474900342205502903362241879401690146875,181237443916899025094261986787507636932152187594813,50622790844718394950570734842890734880032532695036818227341385,34015108886659524287163225766193790239138767266062030926194500278346164298,707631244428500274566460667251401615874067994494151911069933643853,28162522461257026085805082648816169989347372051527531493331688612020987983,126832725662311367756179290573163313404020546758975199259454746273949609882098309907196103,3464772801015677696934254417710474768180917620031580629088892071553225,1889954889749159928503323950963665744722195666415973912496509940606401405677316301,38944762048520955651369154661361978,1889954889749159928503323950963665744722195666415973882785948997757274808098335172,573444381025833849655365942959795676433719454541044808397948349462801335461068170465011713546674297416175,2582563900705650052064427477232305667580782026064518704582119344220591671390865598225760125383043278484628394328384645631]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 593186756380888246240957954094539817853228257985482969147040297630734012875048205588555205990710502076185751327420210531621053370398694813130393085633109966021253295354700676338948488932761211282210861593784534480010322665079591691380328997196006595059456779310170321823528844740601981067945102411240400489208144842099405965885551727940701735232441757987769096763858585273658482886736150903716989291246776705391924243907239015386840669154219369007242139565357713941138450462250668569424243752328124557870867056552244949239104574481668144735448139073199839243499053729779954071980938864123644786369845032809730997273063345307537822312489885779697954605345912179712422708975769296700934184299024736371239014223364926155881365440454213119974708372837236744807619485209855371401851357712669471808470555525929442728773632270532870582051418470530425335467180357962946392421871059971659386491314755248741209937771426385544751069466611250116514663476382671910214851416367744330597861555009926841467153372899604747015450282825245617694710376322634283252315433058526770225067347652104811681703418414282798126863703753474042996593351982203912113066020873768138972066202936181051546562636363443592137187673080050615835035667479427164173830372648494003926469332272658658833194915124563036922226814050013889244864939567861018545583189433697764999926668552111221491702096508189667801228390120681881797265208735434600346388681555954658564439045347281530245369114559967483162534176338868655977224745219992083642119507306417042784602330211653524938987392053812841697752205071948628991965730296786258067532282329679573142119033136573546649703424467198867090741619945133420161948805988440823530821162776841438477665733353136270591129464938763546888049561756218200017119782391273825638160453276849334263964657900900576744146993728471228564628677285006493967314359227303148124819533321443289091003170793845676812167578221325468787634853408210383468283553351113115243503333828468637479214368936652801458929312571755708453700743730969829034267903469399031459680637979765626983917766705117069216608789043333052935436614229263217795360801931359075341622370406833235003018262447626042879033949733996388065535527693484510306121904096896844213275730184504770164107782264544511625108922013019403666978918892511784414167894801748278326445370109186879790261031757113385936376244947575788975232256341507586216709700147311686526435314617076143983002696064125057090388175096251549664680557757202848965086739862062170925626232510833632309825034599456143786825003471478909696882590083317672808370651922469898012421475955488547728957840378782975244545527954207116146996593729858915320111858034322939891311578201474035298526737579738764169854303368169921489684172028918994898037135033314910822500578610008494475928683532496350304292683645423028961331456615926745959681711542578729234611590245)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15482510456825118134299229806294349785879794845831068406274417881029713974298151070686,92085799351086668585546907552660588092600943553504,69727028324123377828711910031659639257932217810663258989080965221668389549845661676499565713041763325,12358930108708927221911970519564366942693993520278272224255]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7427495193054690725070711685944608103406097771726931778832806994609748336441614104256639744874755190919686081946843525312957108788142037832912980373953896355576842260071433677920295918941072888272209775469166716561256680958310548888785100140670052476606117831238010363114867230749932354078127664790713154484147738479636215001326380202967709145931918629884095939607513485891322983217698776886965803120851990165693735429324166854398514147865930593702119144372492832893908155405196414530218112129617061773624813271924469579291790929427645972112702534051128844521032602970009406860525976069247280175847230695795611454983929938992122055310667267174787875342624067334564461587636144594448070757610127000216318034699578968471709177629674295760992293619153923162482352814208974273532890034120390499129735970444874272645527843013831445072098540141253569473337548851753664498973730113749709917520107639280756688907555065875623192160057628486736653847805269348399610813349306195210583335217715225662375994083062177166167804482947236710950113298598933619223878408493514237796233698888354561122216205461716444048757488044945454389012853055103744458937325745717543384582632851149308074589285170249244585091943706323954173203276183985725906690399897237335726050982541458766174201802914253258981813829932283884027044222844094956652650137483204470717369853872777777690610556238328552928662212983555734545019555056626642055518886406277619635919197408139787598117752118138226795598600000461371951195536842169540645526547905927736577552936872663611114450751278624508886252928269974420438017379864253599474753549713688227771522059814454643406313339162668241860490091155837805918633228140175572660727800982920596075124980048512750358350329123634554667745768112408285463743210373216735688246376275590714399313966902546485174283576973467094975560960671214294515843713679291209971953883222424178106976899326875043223955432080268904602541257465207188599902959981003271060736460208166311012560275410181880744351250611792688876437611935680819123853698733300597143006973866886784447472743927758845201155787068793721321355828346668209827165215657975882770236136549290692393778194250550119715740638639907903690878814129311523377630908235435590260194279078177375814794183538033222884399736383842954986110261907536249598441391770902299543140479669049136237332695695412006870522580904575140399357165405845288213060570166521158291602022409640925314999960019154438564973339202761431877768385455478874554304808339396040444596152090592891759180508679014264018384999308498383850798370944827469367182367224828602475054673263132093633605559859374673001801727760163482241522857425417964736619912608656280168682522456105873775650642198008467687566831943295646101642529606941)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [655096234915682413089907250891668029114522122622694376237920649295398472035703548379817765251424736431097222931786823,24285251107711362640789829066204734919871236350828375864237316962681836165249764961403,29856826164950110480574959842733244,15482510456825118134299229806294349785879794845831068406274425134584631662073199308012,6253336172870359727421012468510294536585503626266721561984,1039013688625817771686364829975165505593814285245948941213990107770107092208722744197479771585,1039013688625817761735260604293364183312858428795771711624554300256004701322929089454769548788,2134941033429572775187638950387096026125469954743340044375048718075309574664862263834346728958,8190631979228315679426625432312932367112104931402987974143]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 278249801872129037761101891701609916249476640744769090288211724837926059965391064599041021066115046386042908223186432534672278509945793440659195797207990210081751571634213104003831402432814532814951040273701525218184187664284300593693036718495588687966659984260036660319562066178214858746072836506513875284790882369295235859805667694068235611425585940669620404714977313627973059768016030242578261184811025821324982384195827200842339218120096900036429053419163778547113215833037778591407356859508946767704411935260699450398982718675185104312812471684247959628397906323008703406650174778657824730065558265493162092623858064180634251332212099049856882681289093123148237573423852768335152532203164868484099911888574725822669463848164200033839676208922119043559465768160197250233201289683221005516480385721030769182391364953433760091585411403591791342778339908378807438612474560196421304203550700865258906977461460608803695299277598661494852266563690085369952741771644969203005263146867082702374631772692908352217970776590928646898919519765729995312128842573895362006026418941318816653276160814757448571055965529069169329237370322459453866416898749174414555541048571266431804729669379931659053043800452636935712627068278189724596246356088834528461502717470209470217259853419090152774379857683873275263800134685047347120283403077995664766745233388868732293446693887293489579481225803596517658173113266970741987593496927109899693599056667216599832613961914841543610296522996585834145453711718002876562842127035979400159146555469130681182472366382063839293875171170717254754109893865241579488721416895541985103834737282714302004792610323244826321754711103219020963294376177764678800864174202288394548482889393736336225281261825871872271707127144261768543942435384200325229064715615228682691803474328383154706763504548904303251699906163692076098587379759947253778486276539415171932564079532742994252342518598253153498414947313755316073628478761892507058656615289694774322824812983582423857335575493126588479903639072190771562518760363188391345268332195989590331692980387719721428960889103151114554533043240277892911368081528844740264288334104923500991054909607296377420654732220015048363731497684933582292724422795869896235007597486655971790944674177869402472970619844821196397886581621728199425049128505458735203058960100285338340105452617242193939696022321385221255131260435092532739351873718000565333982404769151252174201002284574342211272017835446028911193067908968492210505271359303052803517521120631596309936850873925772928319593185710003239179712461080822511043474800230748665712797129538815020840329313823900036002440394726493504327867717879267598689094338781640568048537286226875982397665488904709013314142899538988)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4912455596463658589289255055078,1629755613793251186715445491387180551893689696683471562445708703786548233279435278760308813549,230707384002582999084878411982869353603783650685543677189160894598289131941694,126832725662311367756179290573163313404020546758969754739717712628494720229756147589033969,434248607630780101005404189925230579704576433746418086168209512332505556856824,74559457329861078163332489433379718279681650493913037054236407260047688239497292966210150909723850053266476675071]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 167625069466631237378938151208880411525478556572189024531817712992040595266919494719518823361889263710035308817320072823503628736160930847272103051841962357933709869443697992459995895899846839216967106009919537541472182969844205047517325766019201493939096477461374381771867940363072372093014782181472664902975281503813373566014517269954833810279496075798808954346200294860183345902361523989060503024776366198868272030062143116834730661873555428559476739990236284236646296108807342259045003589426814187438218631355397742218111297237168281531650208178880995802669114530456765986831258600151174078375893694450438952043413200239873564070072964895718182226983044997898145374176811944901538951502743881540719565498650015963776460636442594134934244018926920721693415344520691310499604435460649683108739663221431559732547701987638439117266789931636007303782225102845939344046808796331928291845896726003885822248066553095750449648065922572078942581820484904728932532614338208686880431305476934492888462674135396643182628719885184589249137315288629820309802950680534962373272897922801164245425988601125529252976916178413109467603486030025597099637035628644879946611500659385851312295313276314590240275103589005362625206867141093453374671361215711304867508910865291346299615028001854125592135125540150452887873059761411653111545806096743956230688460898864481090723607049625662569449327569713827621710024931002387506224162262154561049138586494748897431493114511815767520126969765185300924517493978556595336344927490648577561407630575381691757058907786166533848733005630013732831174282780256295414862618258003430365424705574327889148857887725786154346410989563739416501986959861555425814563707507808018340122225603704155820635934789816700126788012964601936675305557536506591815201502445598310282255590928544812842486948884385568068202512158596317828814188152662695761149457189105823445389938778003463902419172733798818751579328717962965171017972249624486035846641998331915110603745554797771169315883688913530113968103022065450462308957023460736670586070760173132720223805951728101881988429575604285551951289289587233809023198242920809593021660554169264365030188245025315634505232178788654632660535916708964213558351125086148713644705243217525919616013034615355877265365588985543861372445735437273983269276653173676730869103220270401835705523832935031479437414450800388985841536947574759783404940254242288083636098396022059193057279331992408949367056117226751003098050776675769536735703135538647838577643510423593655712313388022426015860516111305617591451546475130446561814206392993750103654043341944916376106976005640458197527997211302209987865782951144337752533263495784535931057291481572951434654267425334021672822583566962391003566064)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2003750069219148959219023051684461569028308,1889954889749159928503323950963665744722195666415973803536025818902003475995013505,1889954889749159928510153560290321473988745199748903932741473897523200324496634280,175401428183101427229613827673078337083423846740398,1889954889749159928508948356757127231282088728179648060789582245277863229870158298,24461643318532228742977536534997839276633928164830326408211606933975847137023235101344928544298282178695291686778438244479487]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 21418988410148063199286035624960537548719628883346421579932479825862552847734151463961734431313826826554490749986160000822124274640995907557252731001378689043450029294290519039219557776789958752177100074412714857949761313186504639062780660389427587454647430946612098063546870253685747155758240779699753849475791604483457027919499954802759397989108417435958037389753048603301230516850431202667704031231238280221474462306335990902678152632523913250984766836634048116087412394274671293936712524479760990663529072101402691133077686154873765506452490943892568736289232652017488066755098310481389538566111504935005487394227052697388179894358294388198190185890528980426368615606381864603029542266855013507203155225368343235773487096067817772505399543217847629352078451174709533522535655510247388418315864540884871745083262752265823703312486010960505353988144063085298742752016649336273027783363711567122653898789373732797061229787939048760578383816269883502364955521430031848550728735472362548681630879893468570352746083963365080100788653622123383322454681356020339606917141876555970806800593963075947436797901647575869515517226711166509384717192051836556101706414429305327531177614891919934192274167290299870504022587033170562453382860357183686672994064036282482088496202655906474872088118677877286804055179478558817168887619681551365282762080627874514629858440289548044929525400978691731095753248968763078183276628998069709743940698670174263916846453389330495812927322533886188822116578969781903265820722088595627720929935065252097604227241525124655937311754469515297620077518309550148874674623044772169390716105421201418702578602828649269958188947693784342126150526916151346965840069057628917686549375711855828984917118844210737955882800294181625459348788176502904930378594927377685247657995402595724523058488576616987874789520345788160686672809835199824521739792065288761377015244295577852795414092103940579333444305140177327588563036199419033690443052304132324598623767722376879607245625632577162245699908055953315808576855986269689668329436589216169057014382256123989352834230515092369791875343364456536372117229364799290281487982395080809883548559472728109297706547130158832123550090602957045433347956558800230975557735548973590727615781933804811213165777650740370928745603013178802358892971147916141145381563749483294740649648536691400015461458594525917364100234407211903459329456299076374179802904992002487372957416070689352142061175494435050127906036061010228569328663150596063198639541855755515817926542383043563168903723248423725646658959355139090806668440914618787785809716954325906520896455949399901790258855513056642282363583769424080084200831727893527070748004610083056233599370721073518167607013)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [230707384002582999084878411982869353603783650685543677189161056727875717280318,93547479541385129942489262636701492903790006153797,246700375935780148698404764085000193436381140617077972143156485876651885491745204839133774,28162522461252807505478321775252606641086871421575155906879981020738859599,167494411364963138232635986360173736549,196739373799216521397551394843844162151,329669233399483758267769845741233025688,51227329904211303562267472729485428299790781868797435943432878,26611719851690145459447255248679599,754342020793578547705162876870209303843298901812851383,24665996337026554526401953090117966485579772601,60520983093097249318790813714421914202263609422265905725545715333424657214,230707384002582999084878411982869353680011553255186504220714338311138093151134,6179539898036913446114592304712940164288368487883986842528,32453915510861569230414072198476706,11770990589345520778161374528340066532639024062190127068099,15543218840710032527347268541029493904102363051773812882882709948380666775793730073551,126832725662331271178664089887000267498431081395312252907201111300285690853654797542863866,2020978431363283187231651671261619498902129765229669984271407561022697336997572086079753204735]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 276555879516181605280595357495155619267122270439418632120348349031145035609434922211554841819388039253671913168774870074390740043565058215790620000345782342972672486891027074629315964401756626662401581183892806208192187540937705071792948651812827894800790859701434446464757854897667626743197984753898302547364457988786538732190289576669910543068173167698174041788506991983124071013745083006069006737008786418006590448956198440257082129513839284764105529133974112191488028370412525910909386529177236609440539062640252405666268149105808818508544346889550105931987356924395171606422012503130438811964333419026489906309884325549529025551508027131070585341403068930479357469462867307017960405809408656746592550946635298749139939174396936408843865542368210987182585023598798448594966932580481396550495533712304538447070884937613187867539296788336535787608959648516695014862912176601226648997107958670645120116339645266421091103149691071479334167397205980316005877253392160512693174257120417115579015330694027960162625288154905568846172663279283318805680040991183961495321119068004366978369232492944840056956190326909156841342359650518038161100478647688994761015793882312233703463136612880356540395198384164573159760142183924799295857576689943555416086443948868572523468485771144037375838088873002946676436441597341509188241447168558672444294404335706011860704736955665676234927935846434647359547861130592415770155026163847518238018916080050509964635699749929490568153853361267777569392796755427982172957349219519699922574271342997286375827654824794017084173227505702305463334385626195314265716049353628328406899833197468496920397669533023444549772643613934304815644630492340158372090314066865078493850705054484759006851292913247538643681927192512955531181981628607178117107207672205818756915575488372674477577864691825814353592813375964890584566876621862909280184257407167491784766277494175800345887028337472270417422569121190583773170490257994020906270502627514004294237410917503460994532383627523745636684742547580280832864394586284098312530193674925945552011534847094757243621199040876681605238781004974570948001317616039729153004545036627428899413339133572303970589423471305537966578955522226245142752324599254692079223746170383073598929383087827106924566918388686513598133914503993478615173200387301737265674396966146633269330790852256388016796976564351198453295190704520294599303406916446160426095510030709111116818335114535404417532941982852802425160758468670136801577189538490242068394694419666082352621397466055757541067269459435244136270750317399704829340822064821650666186026556036755161785349455986747571935913373527015618920700595143165191383692235732278713072202807877750995124736959782207357202158804230373970457719751478401625438693574593376765419044639031488124515089693283762870019956634441049)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [829416258283046424741162738564537799917933685405365181653774513170,304676610985058256224466060,230707384002582999085564984955704007724873651865505090773511868096026664613267,1039013688625758476185571758928230794391806341168500867411445218442517890485172597633910420903,993835736118359880228887312581040247408404988642473387,6277856102255678620372859182227667841040356751328658503093,8511600137222213436912202082293001888268962622085323115237235152031887182624186353701569882600895,40989989317536447635412803465588143108524869378739480412580507253129294341541135358387382205005187291336070663619708207609343]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 474529433107227241927891912137612721739217376267262333855995588017857528778884755150241822200597735226684236418931259762189953655292787544290567819235491201911512452209157919614537882573180308426178566726372177232085389113446500429885085747857572842488002537154846418430076156724371541611805546465023723398100327647218220877640878603163242844278871621574900417765424011546064051140127439410945925898614153214838725596292472982332154185718841652850508845084629722737762496262058886777462441428748305126620199635730123943404384645454871617339957838940820613135550041519970365561391936403120187812652833254085656174705090218486833684185427896383888695352191033095930552856347243768232569638058236583286559369434346477137191195862258625062437961316314051208952440783743340182941222093711711633645062318419766950861617440935123924279242406850507199093454362848435819760303852685285828628024708859572035782991846422266180686168870258765799454641179810506535101469285879400405275989413073973235002068699429202213091348427664720090322609084817988260841378123499037937572475552509941278172728942691861154632781724425524792658631457772156109194110721373028135532007703075633540228827448214428532999602625873913530115834560873840084137333524560444685623201624354112286508783274389643028798700399277968912948386930716166029998296916712156300700876968299803324352041166225279120286758085379755650668888559554571010657472947191165659533522883050532968055389456752524613741505403102081448999591279931959782963107886115458311868534513820740908576420256513303049848261945473463409041110517860319400791365877157520981521335856245647159615206173114142573662896663803119969233484905511254786461923439103918431516749767909865479299831532188082349375999785330088542294136302629941250657757410602394868096864898411815082832896706907417800978487938376077529363147194012869269563834210673659491623097848833926450713987841061446303333869545858594320820983612406651081208452162008925895034607753562978240643641899641625932227668423994367004559787566241985170856898820216265577655406354103086450913815036382313949621095766928855498295913258987953848777028422363862334410500182323408003121994556013599959516707891489662200762005464654165689029900704738278284540382485901259564844168690790656467270391728753196101320789592625215843343271156719175970622300465022494621172237529137682234862562335091461559325264390307431242998421931348267679226410792719850527773391007625917724025273192137264839169695762348012178750551297665129625107276351810634823120383494159025077914545851914795340470104068124297401061120933461884104186292672936062261036721589516983881552526900871780429679155091370831566751126881870186144125886959699652474671770474003341478155858881178411200)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [230707384002606036551690471192734247500529583116291218432691082482730257200949,36348613611995264102502930590775094,289791500535351403258168309819045754680,15482510456825118134365052399435668032805817163077538968396301965948643636679056406471,15482510456825118134317332767273353057583323056783375803751802625845269820641946744825,39665930600707645868624213800845671216102190684561390662703130962225401951068769779675732493112525866633966674986971512813567]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 727347181417596337463536893804449708274006062557920848998771650421817689268387754622801476438909421968956626283678762242700011568166040835049296778989081908108799601233904963733474902471769439294284393027457115853088397445168893673403919302183533972317049873494004394844434170302983643980053407610047275419479970719866171902620316447683406190361143809710101279101776056709507528743478432807662349416529681535771472509728637568406208256177591334117893792251388818395159200796944562308692539419135723330011260858676407749101906879291254274636084897572430790542167866664083348231490298831297684096574255591742539597341820738974382692870557587927071370672427691227053368663969537941270610911801697441965006859014461984908649436358971149436383708690483060626977923555377517871495369842570402074607520517829154192030130022576294967318660986480788034033649745184769344994766958332743736188572183055468699337491481405972747210321253633057565754726710996664929024340979949678542338435999732596863446994394701924838111443916396177483363790765306420653519741718275329536183432656388623880491040801177530047496270638245790847173631423130766609922692898617357689875951799570206652814565550666956933598954588543507863206763533645529257868489780849170779989271577999217458674488380187782114746138972290477638017659558686975237823022594849808163383903880025627992794412427728685029596347067311895654037077928026406964516941309322882370100160004455006681583417395048995480590314472720664278994058681233832468572139135930551959718113287680945800458631683484444922723719425233410079962602114513752288264821236025802024737350086015607974851784048749502711513471937290858372784095149775327470464360622508102414807989427134653116183545353520591450555727933503923170222582609576651144053694799717517512845059704044554884721691151340942859952815632022990245416608344673644567547282816010389983294951892210319554268068482433014642709064852847127366868691248443801299256496453417971264399612745089624592493140675818549946645372013419425126523758287644308697124836832806426930277040165202807172036179169144907986956890678807865533947004400879485093922585038868071251983047247699767655725104573901833424077071818628182452750869355673840368090643559509170375916840479381361602731558966725580092437121532621942563219819679711184722520735960097955851682991242513268871169201808111238663073386730657827848112330764607882482264553740778404368645949219003321055814034064309445566385916807243936811890575473934855171404088461995894995252404478326050772618754922815188947399001749274084912192807681252951153733469312398308431818615046078454661636519318266590761553275762119293149868980104997277115645173321606163059760112766876047528183868821164)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3451292827681464697237781330826649203549100115603548988884239176185968,244598397121478144435915899863557388450,3437807917633399353696084201080640460252933997738160255791831336466595,353584464723875827563219691251489126564,218013838097109950643424218309367969958,28162522461252807505514241466948527853652906477376308076983044539072755991,28162522461252807505538191094502547591822148964501679259920679425122875719,22068856289650039532033042794559847,314022618778147187093322291550476854711327007241644299553459205239232637427244129861449005331603367120224335347956103,28162522461255418828995750232712864801336704911737566039561399568491985328,1388519559968564816001335164094970156464565,69727028324128351911008516675348605691086075531232537936989105706577177811029944140629515618987653601,1641593094679888045420654713768262154046838221883915920859911816343433620577347748335073619868647829148429246527562055136784884546047]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 341092669572702819422776835286009926167845527122665747222925770684751615463789293124567352933895028322049119760717139293419270918653080788780768798066715990502838532997518105603004784746043957921897292524035694241796679703876701532986444771270751567971272632225069227774881364547603564451290846979233546623146697819073199517926273910662225980770967660822774585428592950224924752352004030775107487552947131197260679324022727031656299475261926684436083271264636825020754049019913856064347400265896903411337936131002852547900494947572582858167459542509889993373953047073691536615748387373127185160388422843032444772726920010767268683829775740121672290319889251535295420439955548675153021288014707836478652436889337064099266457885830532862404118611145151999276962282306133177100055141778146582749965653849408882852253540659890326452401829705502805799794631478008401555505986779830852123798956634600244867650193529440271850359151054215926983910144806323365573154256434550170063152893446969925475605818739593980513778656575666081161179380104713192811747869189017290184933404789239323628920386001851994172847355672702433243303117637696497665059091533614492000884791174812415300311779419894713845383421251867570644876237234166321547293398306368598402821216136453457611741086304854404882152379067268123733176705991295671895217769142129890209893021143010256564576109462308927803257150387019728737280976481370877999206320543041222499753253126319395187482842993144993107032234855048965602173115626470948293526177214711436491310364739150019221661586622723135600234408336670173416143385709942505012227168916227903533712169462516932770849017067515211337345888074862650122344381534853091446756161714338717237482245339082418262313503611999760559499601120620875031603019636491964199448077969143552149403222955048553312582279272075351030785146167454001958433685085667079174285318105637752793480492413042441178243166154491093055922655044775165596264193945763650473849918963930832638335114569558536673151479418006701452820621638773932592541448602296008972261247059403245736640954914507928710840881292680685266714894462009584331605679376954336792546383494179377199254942952556391320127027510387272282878635077489312604306505301150245788433069511623136795480747497352555345389337832601061291828250690573472020440083468646565342031953640434344282123763385895395951468269498742168128122155195150041365134950281540020634758321220637863726036395524779550233130782126308026996168820624754301598288285854483643356199899956897236436512591020229883373370370674111626416129756801958956748138743296226899122308678121307218303387550145241960059887541085765606766359004217395235185061555464448735732303331357695896932423967000411899208375438033985176222937286020620280266196821813876234227414444339688507176)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11374752229944272400252488864696523386961312422,15543218840710032527347268541029493904102363051773812882882728082563108900410703493877,4697656369363697682638277907091118892507856615101079454715342430190108732763613108121342208546995167488490281,3437807917633399353700468929070865216510364560226600107053594303380416,1039013688625654724662264951355921378166601040632648149631144173708402762398051804886614522834,1889954889749348659659374136263051926102681336550163455969758566891354366666718165,1108274403851622742297790633785276088178041734977080035129579877659057407514039565207455513559,6179767406712878566745269375873992617401374827890560613345,67342404159724121731400669406492281604873680083617440515478876186452110036883195372223304791363837078472539356159]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 26370405669206689438137666394816871484940066799617317094033187160369915625187924627752377681860295909672315791760441713605749247951929487731266558788963850158576384567729832506992908533982496351429050715151326474201870386751258136576144378781161239465288138287086095378890159773575419813606141890166540065063327830562491087540591763539411638456227167345360425448970718746211856766037536163354732492408322758170256054968891875537473003396606511238804073221953741918634743683489936663488581520577098600161732482690014657371755395189141427306897423824249443727462124679006224625602880080305363098998738813835096849148585652820488720126382287091563207281884855848324816185479421033386314256913471590860870027236221334913084118079589327163056702905944559557244548743707409135218515880735205466035444882481981282744459804677082846383769467656645136507963597989793655090900128508886679066359266436374022982434729598499682728170889598994461902591983658389966864090922091360216202160471569952583039620312429349222045061015683898517694371912345173331034586843527335757911913325426527303230633093694157726341080788047561103284286022622302507189998862890442330748847966676522450695596610805505240190415518980744776859882412431057966562176159325413497286497449964859610439210588908275471869466177488144819891886217716730958137958395520405880894826057484457844312551922219707337424361048509140218517912465161179525049465094267390961354387568151580022619546713566133664491535988417327112654690584551051609333269478783385936712285022437101318511538876811716905222690655212738821817650755376978433273420143819763787290165395574639183011743379075702388320713782575423950114974383634504731066747935592636673551683861937111490624116026939392739169000295706429182676957980211911057686394041820777850316886078116507054801899436146053923895321903073819661695586386385029238574223166407075868150270900387827881848414285153654647171602531833617571820464928561109790924507076923498790393946397034397738149561201156304462392271875520122047874011609907686948511778337706142801800780686748966288433625865920322326757496230014964285394308359996638575711122447494717652468971708301916170348140145386170211292340965534261979898256654922733286979952428897041504591354048386284192839855189150826901743993776134804594764769098147200957372335685699037991459046004753327780097280572207831454867355510547359135979499309086558541585200672145545804168142452951645652476851291066739048575661887014867696903741060487893435664763998009170685461514980198458958662203308133875631189774211414245586131613880083318973078031969851409201904722911314169015572951122999547522572339485347981712278903887828751646635434795410478746509657909938956215081102926146319480522597736075614340687469868)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3437807917633399353703391932345527022346771929892032673092906168466831,15482510456826664152526430426167247694129718615687690109272694947661946166184455028223]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 68187171257925342047619718899327805462919443653780214170318152266302969951824897736475444604181845565110142256636447761565538253023502154855882521685671273205059926303255670595433898109384690229437529150139884674739701574439391202382479603181051548387547305476368359001648641065028630040369415176158175438743665614482248271587676213526207561731488055385163717795059414189502320137448819301141328952086236578442535952901401542229219911809190944477840637128290007649879875725868627573725972654709823770415951709633061819835618837341614036916426961755880057924768492752902748855341242505026114757124925797892823423291149286054185211266462332546922693495213874017885250210223029311488168099607914332984855572114600754930610873139990618061394613220564883270611049064657015183105341002202206788535141812584502616336977500162778398050275927097867808653251846530917936729451659788520486049050664137154742342786636790983854977931943015227571744574904659828152183109427705841201693590904318449558677071034698552621239255229127471376649651773648454637470777348768100019727476518999395326544059236926949779953658488896551718734994640215190572172131859712144695350281544464475393407365141384841944508932163231515791431435371780835937315865366747338227416626987393226468486207417660319104972182409291873309608352825133670342063075020550850128228189475874265726913975358392069139426204373889805197413359209645196840237394775176824404198162262648408210822266916551716112442637781388657491210364543498692813765202035010680306757276236468678461417761283651932004264163563909131716228181654560469166093042016620008513793079393723066833584759338642001746700287836795727221897477380171081625933377526869975742202271376104774914557630965362713407769446942649159466509706507741121645193383455501766057943287568703949235050794099727486065352520028664567760968328978978052737713301585780018958036905724277742520924508970077670654758921367278453706097895906962282756351554995166097564105044799754509130860853412660052172578563418732743961692140972661636486309654919103437142158905900449179796528837171004726850721808898212616290797962379889533176377893955222450196878795117745893035507199895660666019376525141300808385366537159755642910085129670256236284253204086160921034242885638166480591363377209284801084109500206622450010450434584680253678659766021206157637876390958305649716346501780671076331205697045093197157207499904438300262302603917028840792440831611241827573652977871528102162971539433912289005074672539605508033885366236533985298712248772584742964921748596040989961522890016672556748060445028343342983530382785501284846945399254533029441333491891000804989450069044566353692919056313756392325923090038894502092775483789781)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [389021740119251906285214006970279595973066798688596016045005435836205094944438,3437807917633399353696084201080640459117049734082245763235582385962837,230707384002591227010674580338354852777877261797858494886971397070258218057612,230707384002591227010674580338354852777877261797858494886971306998265670647713,230707384002591227010674580338354852777877261797858494886970802555519886278634,78769972356226298216917759281237543372183818452259405382340677563998797837240816681615571735028257137720096309236,5286045142891985630116331558731058658040076038880700021587455415908029863922309989974241152786485277692008863386260586492,81962226818186024169462309773584728818882698080489810789416959]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4806853834394249453011398239450424510514799033202586517836580365909235496356203191540720620233278752658735825538849706760983842302256843725657528480288760871265143122491030222861775127929654661986792952128689286194913687918129707874542267676639899595227768222979094198235683863796438519062684238193867514294559643810486898457141756853918888803475080135203574869330945225009607393957409974706868739313424030340432906870649089468708079690308777653901230148528282555330740489057808907422733085201968543396439181423405298848503426397605843008288978000903178876313848283486699863087390199767157605514550508972842934696948416672223998260506144647192805958867915913940311777150600492027092690102700154171795108162627196910581789912363346407333126846882362709302727117684091384289510818795524996682063058285942376244336265945196735031220331642042646038945938018672533747628136192966455750640165217067742056281519147740395425283117431185090560385411686688154452795199345991270021917317153105730804783554241528929265437670633827713464229339875464277439895913836702964659086471734072429247851703069070704315250322838632177240301445171518147455134938530137134592176363721598272225768437153586676801381473215547173309728118072887362643101667291450230869507555427744523123000927524864864751539917815712202984527880693786607758876732597336659041762446280166268085484027784096413392663424336288392843643199558231754325417066190159711269188518866109936759390150417923262338720695480792826236631725881181478031212792142318951676130623362701014702616152067467282595464636513798095480130707480928161727758931068924895164103768136203700787771581615766909819080564200104973897398051624659654653899481805391983524351233731824522956983702063908719741695685444141940895007734919318203818456204906805672245963524280573807795724515335100587711343152549107963906142231670609941831115253274713417559154694077359167963438555963512611370314676697466763447343043696754040659056557912445628002970544167520274611974822487984965088257917863595541828156425392271729938308079300888534245158459917626752579815037392607632281917029518252328882269866146659502538336654862080408861281299013543252561813992296015064790252031028461969403184917709582874830893488002325127593922839469444510544662509974436341429726486047710235621671860720064381819134253437383050224442682642897663291755581500953341985940053600734398250187752271893416124236103857370415499764272129011876113016543938793387784712042390708519594439005996636054874866511831055365751019347665660479883919333249119779270211721268466062770950508396096287688382043195638438296460535658755552943915859448950370106516824634894155321074681690563252789744847429987297073950083412536625288641445777386)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3437807917633521959344663923060221266416866508094347684890628013015197,3437807917633399353696084201080640459117049734078998667904248258347337,3437807917633399353696084201080640459117049734078998163461502473978230,11585389763913576576261407252196172919517781274003466310357817666235447934542200606815087567120031991105366697968721355629747248946070015]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1406372873528513852775385366942940386201215345049979956401007245221827909858190065560826017864546555654984183015460567230196079357248823907621497207988315955760544176533458824259593694855359524056421694796956916764292434692890423577877630233372973485717637217390295637909376496187788345626519385284390909512745849361157844143188419443607254441191703181688554722955232702068316115115431383617070161923498779012928249213632749329056399949836983456798031128482110891323765077942651727319144118344458158326094798701761771646356265858926919375248601701622259357247470553865678575640568291911648728473289782623582330147745621355035828314412078829049551950139491606953105617178106335544843250474428614896554139998821823465567206154544073553254217713240062466542767342174407471539689480350138373133907238556330733323072485906774983733636316901188167235756910040008855809458618115859106288266162156855484035212828920124476696109403021786547790117221702163332453124046055341500100284525671176286325500340193542185509492662527885163449746026403356275421020759462441422412948652797577152434649164790147942118124712812084004494210523172647524879114282884721405850466362576148521376306533782070219601821087924300734426508851789078268453197725769257884605123361961300217564540386821461274695281658626299618161086620317608663678675018278292265685512614260552017950553385896521031756926280135007517357224030877055928548966329996743275423358515120298051467412371826676103688635633936426610214058683426283942480529934537843096743358011242367951253233273434632876058285900225626295961971078090592852829741872527594808377683165191418913825635849015508967384067697989394301911842024151453933751254835838205173783115150061800653009637077346556197208100870722639326468510484601451814455900404473965490098324444599288090242490793315209764301007068502317805353062140225162423186360662458694991614941419762921691721845235788263373289157759081860913572005655381049584784833119929866859838968572017752508140964995099075985012787505482296693580622773236951547543655886506994542237115670222324092433841764915460689050485298145173210128701249404307743132105635634174116875183112056884320094873032254890271567103287286235239047006158770776870551633147359994507140750536603597325011379192003816951095741951210849259589663550177912472995325243759635893893374051629026008859200787650641744539382146778046784560239793044053277284658379886754172543888392979011364012068585877501158939729433890134409063249123084450214833832184636461377094676020018560320257237099535136634352798713196309507930179678423629110021490579399662774884882524159191674888932044001564911883899649177108920324228545720273958902624509546093107741505)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [419654286820483319542979028452226618544561735117065205500671541898]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 139 s25 16896 (Replay.Compact.unpack 139 16896 33582867429898752078940259081307299259106965631501591191300821356953878354809992563273091447062904784316501175405122386403420629062579575106860708104563144822915593349465458138037268735579541223877478825566313238910498372350778303826585982695886657178726304212937764545461606534758563860503800387852854555549233116224293183105595790038679692568578121532292810158014214791513577281974404883573762998076737391244495171647154702003173636193674044547828026369698011830730351396032986553054882257091146376083055677505213883183848168410405751840842617187493180575443848047450098598287364323850073900670117967169339184949885378454311120482580700744688055317072264003704781745984004251256715293150144946389884157974655999804250916608)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 68751553254255957704251682642401518240005611919467498338541398139341688012808 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 17034
  rw [show get s26 17034 = 68751553254255957704251682642401518240005611919467498338541398139341688012808 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 68751553254255957704251682642401518240005611919467498338541398139341688012808)
    (b1 : f 1 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b126 : f 126 = false)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 68751553254255957704251682642401518240005611919467498338541398139341688012808 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (68751553254255957704251682642401518240005611919467498338541398139341688012808 : Nat).testBit z.val → z.val=3 ∨ z.val=27 ∨ z.val=45 ∨ z.val=99 ∨ z.val=123 ∨ z.val=124 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=252 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b13,b22,b49,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b126,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b126 : total t p u 126 = false := by
    have eq : total t p u 126 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b13 b22 b49 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b126 b127
