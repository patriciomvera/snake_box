import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(25,true,true),(15,true,false),(31,false,true),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(25,true,false),(15,true,false),(31,false,true),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(11,true,true),(25,true,true),(15,true,false),(31,false,true),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(11,true,false),(25,true,true),(15,true,false),(31,false,true),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4301323) (.fork (leaf 4276483) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141304358772929) (leaf 638797008801739530532833755139))) (.fork (leaf 250) (.fork (leaf 91277957943850287122137102) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 792320313167227029817276104736) (leaf 35737953558581))) (.fork (leaf 68723839311925) (.fork (leaf 89464347826477860678565896) (leaf 66528037642281)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 111225344864161882050265136) (leaf 4227441))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128108608430249) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4235779)) (.fork (leaf 4211031) (.fork (leaf 40133315338245) (leaf 4211023)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 43433863553039) (leaf 62129856700463))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 70927023743041) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 70926889525313) (leaf 935920755438411884356153589818))) (.fork (leaf 3959644179) (.fork (leaf 122) (leaf 26)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 145080544100153216701431968) (leaf 82209907429036952849055752))) (.fork (leaf 15944059559941) (.fork (leaf 82209907429036952849072136) (leaf 25840603766799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 123708011454621)) (.fork (leaf 123708011454623) (.fork (leaf 154) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 4358523) (leaf 4276579))) (.fork (leaf 4366867) (.fork (leaf 4342043) (leaf 4210971))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 4358499) (leaf 4292987))) (.fork (leaf 4342019) (.fork (leaf 4210947) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54428443107331) (leaf 2))) (.fork (leaf 67627415068771) (.fork (leaf 67627280851043) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 110016824868412175078228012)) (.fork (leaf 40133315338247) (.fork (leaf 91277957943850287122169894) (leaf 42333143965709)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4211067) (leaf 93696104730989123407855638))) (.fork (leaf 35737953558553) (.fork (leaf 35738356211759) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 4489723) (leaf 4489697))) (.fork (leaf 140202833862815) (.fork (leaf 4424129) (leaf 4432411)))) (.fork (.fork (leaf 4407803) (.fork (leaf 1109271653573455062324326301856) (leaf 122608365592731))) (.fork (leaf 140204578693311) (.fork (leaf 114852675792886373586534460) (leaf 139105067049149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4489627)) (.fork (leaf 4292977) (.fork (leaf 62129722662989) (leaf 4276553)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 4538849) (leaf 4563499))) (.fork (leaf 4555201) (.fork (leaf 139103322218701) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4538779) (leaf 4407707))) (.fork (leaf 4243797) (.fork (leaf 4268551) (leaf 4210999)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4292881) (leaf 4309289))) (.fork (leaf 4334095) (.fork (leaf 4276505) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 40133852274697)) (.fork (leaf 4276601) (.fork (leaf 111225898279995991999184944) (leaf 4211043)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4342033) (leaf 4227345))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128152926073696271925018760) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 226) (leaf 68727597867093))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 134705544192197) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 13745036271621) (leaf 13745036271623))) (.fork (leaf 130307497681093) (.fork (leaf 68727597867109) (leaf 4358521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4227353)) (.fork (leaf 64328745918563) (.fork (leaf 84628054252200188107194376) (leaf 46731190542357)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025429) (leaf 68727732084845))) (.fork (leaf 69827109511271) (.fork (leaf 17044242358287) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4243811) (leaf 4260143))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 69827109511223) (leaf 46730922074117)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 84628054252200188107210760) (leaf 69827243729007))) (.fork (leaf 65428391780451) (.fork (leaf 84628054252196339615170568) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 88255274378863047984037892)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 4362592317) (leaf 4243765)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210995) (leaf 91277957880799342247591950))) (.fork (leaf 65427854876711) (.fork (leaf 56628003282983) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 4243739) (leaf 93091568025198314593337364))) (.fork (leaf 68727597867061) (.fork (leaf 30238650343447) (leaf 68727732084797)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 105181121531399715726917660) (leaf 4243805))) (.fork (leaf 97) (.fork (leaf 4210987) (leaf 4325755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4325697)) (.fork (leaf 4309361) (.fork (leaf 1286173) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 30238247673863) (leaf 4211047))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 81000834017453136196747268) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 4325657) (leaf 4243725))) (.fork (leaf 4309321) (.fork (leaf 4260169) (leaf 14844413698051)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 59930162520133) (leaf 64328209031237))) (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 14844950634499)) (.fork (leaf 14844816416771) (.fork (leaf 2348965891) (leaf 4243789)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 3959676955) (leaf 4243813))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 20342374440963) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4276521) (leaf 4210983))) (.fork (leaf 47830836387863) (.fork (leaf 15944596496389) (leaf 64328209031205)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4473219) (leaf 4407683))) (.fork (leaf 738254851) (.fork (leaf 23641312026627) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 6778806307)) (.fork (leaf 6778806339) (.fork (leaf 7718346851) (leaf 7181475939)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 100949364581849158054887438) (leaf 54430859288579))) (.fork (leaf 54430590853123) (.fork (leaf 64325524299797) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 68727731888189) (.fork (leaf 4227393) (leaf 64325524299813))) (.fork (leaf 35738221977629) (.fork (leaf 876611) (leaf 54431396159491)))) (.fork (.fork (leaf 876555) (.fork (leaf 4496384003) (leaf 68723839311901))) (.fork (leaf 876579) (.fork (leaf 286731) (leaf 2348900355)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 12645390409731)) (.fork (leaf 21442020302851) (.fork (leaf 4211063) (leaf 8523833451)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 2348867587) (leaf 68727732019261))) (.fork (leaf 6913024067) (.fork (leaf 4496334851) (leaf 738238467))))) (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 67627146567723) (leaf 1193447346517305449837751713954))) (.fork (leaf 62127843434573) (.fork (leaf 128108474212521) (leaf 4473315)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4276565) (leaf 139103322218653))) (.fork (leaf 140202833862871) (.fork (leaf 22541666164743) (leaf 22541666164741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 43432789811215)) (.fork (leaf 4260127) (.fork (leaf 4227401) (leaf 124805778268291)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 130) (leaf 11677425710))) (.fork (leaf 17043571204103) (.fork (leaf 62129454243913) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 43431850270727) (leaf 111225898279995991998988336))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 117659958689846) (leaf 48929945346069)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 33537051025421) (leaf 4260135))) (.fork (leaf 4243715) (.fork (leaf 88859811084653856798556166) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 62129856897103)) (.fork (leaf 13422362691) (.fork (leaf 93694038668630720082395158) (leaf 35738356211743)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 67624059232283) (leaf 148707174052606756505026764))) (.fork (leaf 130307497681061) (.fork (leaf 137826103698209809360257160) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 103367511405016791359471638) (leaf 66528440148023))) (.fork (leaf 66524816023607) (.fork (leaf 4325753) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 46734143692805) (leaf 66524816023605))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 68727060930637) (leaf 34636696870927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 93091568007182266614972436)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 139101174472861) (leaf 121508719730843)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 139101174472877) (leaf 154147487882384119948886206))) (.fork (leaf 46732801155093) (.fork (leaf 66528305913909) (leaf 4473257))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 4260159) (leaf 106115691307167))) (.fork (leaf 12214255651) (.fork (leaf 106115691372719) (leaf 1564735)))) (.fork (.fork (leaf 1302559) (.fork (leaf 149311710749391465442230478) (leaf 131407143526567))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565646) (leaf 65425170161687)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 69827243663423)) (.fork (leaf 69827243728959) (.fork (leaf 140200686117023) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 140203773452463) (leaf 11677319203))) (.fork (leaf 4424105) (.fork (leaf 54429248413699) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 69823350956087) (leaf 7147429601283))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 62126769446929) (leaf 123710025162911)))) (.fork (.fork (leaf 4260121) (.fork (leaf 84628054252200188107210772) (leaf 64325524299827))) (.fork (leaf 4362575921) (.fork (leaf 65424633258007) (leaf 12214689846)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 64324987412501)) (.fork (leaf 4407807) (.fork (leaf 4309347) (leaf 4325683)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 93696104730989123407757334) (leaf 33538661834773))) (.fork (leaf 106115288719529) (.fork (leaf 12214255627) (leaf 52232238784583))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 102762974726248130400632852) (leaf 62127843418129))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 47832447000599) (leaf 4211071)))) (.fork (.fork (leaf 4211027) (.fork (leaf 1946378251) (leaf 12214255635))) (.fork (leaf 28039358603267) (.fork (leaf 4496449539) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 4227369) (leaf 52232238784527)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 30239724199943) (.fork (leaf 1384489) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 62126769446959) (.fork (leaf 34638307680295) (leaf 61029808365607))) (.fork (leaf 4243821) (.fork (leaf 548883) (leaf 548875)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 69826572574799) (leaf 65425170161715))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 69823350956063) (leaf 102762974708232082422267924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 4292907) (.fork (leaf 113643491687329514818043960) (leaf 67627952005219)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 128759233702948603344208010) (leaf 122606218076303))) (.fork (leaf 1974385) (.fork (leaf 68727732019293) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730988573316399126) (leaf 143871470688569400049107100))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 125905424130181) (leaf 134705007206611)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 69825364353055) (leaf 67623924949019))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 140200686117039) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 4260209)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 129361999467265690067828876) (leaf 4276535)))) (.fork (.fork (leaf 4276519) (.fork (leaf 13422649416) (leaf 7181459523))) (.fork (leaf 127004935774343) (.fork (leaf 4506025) (leaf 4505987))))) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 13422714952) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 137826103698205960868233352) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 942147) (.fork (leaf 548923) (leaf 113643749955258445950943288))) (.fork (leaf 127005338443943) (.fork (leaf 11677491246) (leaf 66526426882133)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 99135754527527676485877828)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 14362001419)))) (.fork (.fork (leaf 4260151) (.fork (leaf 14362173526) (leaf 14362001443))) (.fork (leaf 66526426865689) (.fork (leaf 66524816023577) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 127007083520135) (leaf 8657575993))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 128154696997156145060937864) (leaf 108312969388163)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 137826103698209809360273544) (leaf 4473289))) (.fork (leaf 11543085075) (.fork (leaf 106114751766697) (leaf 62127843434513)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 4210975)) (.fork (leaf 125909316706469) (.fork (leaf 3959644171) (leaf 14844279480323)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 100344237589254090412032012) (leaf 51132995575837))) (.fork (leaf 42336097181701) (.fork (leaf 45631544647683) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 11543207980) (.fork (leaf 483347) (leaf 483363))) (.fork (leaf 286739) (.fork (leaf 100344827939109294114947140) (leaf 68727732084829)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 89464347826477860678582280) (leaf 52231030431771))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 69827243532351) (leaf 68725718491165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 4260113)) (.fork (leaf 106115557073053) (.fork (leaf 110512261111941) (leaf 110512261111943)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 1826911) (leaf 2089087))) (.fork (leaf 1810525) (.fork (leaf 2072701) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 99135754491495030974873608) (leaf 66528037642313))) (.fork (leaf 1777753) (.fork (leaf 11543273516) (leaf 4276567)))) (.fork (.fork (leaf 4292943) (.fork (leaf 103367511432038939215151174) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 123709622509769) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4489643)) (.fork (leaf 4358447) (.fork (leaf 4325759) (leaf 4342095)))) (.fork (.fork (leaf 4309327) (.fork (leaf 4325663) (leaf 48929945329673))) (.fork (leaf 1548349) (.fork (leaf 4276533) (leaf 4276517))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 123709085556937) (leaf 35737953542169))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 48933972287513) (leaf 13690830915)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 34638307680279) (leaf 84023517546408279781031942))) (.fork (leaf 66526426882073) (.fork (leaf 4210967) (leaf 1679437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 4292991)) (.fork (leaf 112713432342661) (.fork (leaf 125907840344261) (leaf 4424137)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559289) (leaf 14698512460))) (.fork (leaf 1990875) (.fork (leaf 1925339) (leaf 1794211))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003542139035) (leaf 25839664226311))) (.fork (leaf 12953526433) (.fork (leaf 145080544100153216969933008) (leaf 17248559265)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 13423304776) (leaf 110512261177481))) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 8255266875)) (.fork (leaf 125907571875973) (.fork (leaf 128154696961127348041973896) (leaf 1335411)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1335355) (leaf 1335315))) (.fork (leaf 13087653934) (.fork (leaf 13423370312) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 82208726765350394861289480) (leaf 13691084876))) (.fork (leaf 1597547) (.fork (leaf 8389615731) (leaf 8255332459)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 13691543628) (leaf 13423108168))) (.fork (leaf 13691150412) (.fork (leaf 13690830867) (leaf 13422362643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 13690830907)) (.fork (leaf 13422362683) (.fork (leaf 942139) (leaf 1712209)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 4227381) (leaf 4227365))) (.fork (leaf 95119098552453) (.fork (leaf 4407735) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 118209782210711) (leaf 140204310192311))) (.fork (leaf 100617059377319) (.fork (leaf 4489693) (leaf 14698266670)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 118210990497927) (leaf 942091))) (.fork (leaf 12953575613) (.fork (leaf 123710025212113) (leaf 139103322218709)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4538755)) (.fork (leaf 13691805772) (.fork (leaf 1925315) (leaf 1794243)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 8657575999) (leaf 48929945346057))) (.fork (leaf 11543666732) (.fork (leaf 69827243663455) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 1335363) (leaf 6644326435))) (.fork (leaf 1597507) (.fork (leaf 1204291) (leaf 1204259)))) (.fork (.fork (leaf 1204235) (.fork (leaf 4407711) (leaf 12953460897))) (.fork (leaf 1990723) (.fork (leaf 1925187) (leaf 15033172035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1531971)) (.fork (leaf 1138755) (.fork (leaf 1204331) (leaf 1204243)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1532011) (leaf 1531923))) (.fork (leaf 1531915) (.fork (leaf 1532019) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1597459) (leaf 1597451))) (.fork (leaf 1597499) (.fork (leaf 1204283) (leaf 483339)))) (.fork (.fork (leaf 1531963) (.fork (leaf 1597475) (leaf 1531939))) (.fork (leaf 1335331) (.fork (leaf 1925235) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1925139)) (.fork (leaf 1925131) (.fork (leaf 1925227) (leaf 14698373275)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 7181459491) (leaf 11543601196))) (.fork (leaf 1646665) (.fork (leaf 117273036364967636236304517) (leaf 130304812884109))))) (.fork (.fork (.fork (leaf 121510330785941) (.fork (leaf 146289027247455171178430628) (leaf 137221566992417901034094726))) (.fork (leaf 117111478853765) (.fork (leaf 4538825) (leaf 4440549)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407767) (leaf 4407751))) (.fork (leaf 4465183) (.fork (leaf 87421577519247) (leaf 140204578889967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4456873)) (.fork (leaf 1089541) (.fork (leaf 12214755382) (leaf 1368103)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 10671595675) (leaf 1105927))) (.fork (leaf 135805190037703) (.fork (leaf 129968307114532419996532878) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 134705007206549) (leaf 125908377215173))) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 103915460059301)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4489709) (leaf 4489695))) (.fork (leaf 4489645) (.fork (leaf 4489631) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 67627683438643)) (.fork (leaf 7718330435) (.fork (leaf 112161729380396) (leaf 112162400469046)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 4227341) (leaf 13690830859))) (.fork (leaf 876603) (.fork (leaf 1433647) (leaf 59928551710733))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 11677319187) (leaf 1275125763))) (.fork (leaf 4260167) (.fork (leaf 11677884462) (leaf 11677818926)))) (.fork (.fork (leaf 4325659) (.fork (leaf 11543085091) (leaf 4292989))) (.fork (leaf 13690830883) (.fork (leaf 13422362659) (leaf 942115))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4496580611) (leaf 128154696997159993552978084)) (.fork (leaf 13087563907) (.fork (leaf 137826103698209809360273604) (leaf 48934106603545)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 120295719821861886777966726) (leaf 4456943))) (.fork (leaf 4456879) (.fork (leaf 4456847) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4227357))) (.fork (leaf 13691740236) (.fork (leaf 12550783022) (leaf 17114816699)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 138001260044443) (leaf 138001528610971))) (.fork (leaf 1794155) (.fork (leaf 1794163) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 4530727)) (.fork (leaf 4522395) (.fork (leaf 4522491) (leaf 1515577)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 13691347020) (leaf 1138795))) (.fork (leaf 15033524320) (.fork (leaf 1138707) (leaf 1138699))))) (.fork (.fork (.fork (leaf 66528306077785) (.fork (leaf 15033171987) (leaf 15033262176))) (.fork (leaf 4243755) (.fork (leaf 62129856946281) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 4227453) (leaf 4309325))) (.fork (leaf 4325757) (.fork (leaf 9346855575561) (leaf 105785658228184424664186910))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4260183)) (.fork (leaf 1957999) (.fork (leaf 2023543) (leaf 2080612379)))) (.fork (.fork (leaf 1237015) (.fork (leaf 1171471) (leaf 117877573070759544562450567))) (.fork (leaf 131407143526599) (.fork (leaf 101716168335525) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456929))) (.fork (leaf 1155085) (.fork (leaf 1941613) (leaf 66528440295513)))) (.fork (.fork (leaf 4473223) (.fork (leaf 12953559225) (leaf 12953575609))) (.fork (leaf 15033172003) (.fork (leaf 1138723) (leaf 15033327712)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 7718330403)) (.fork (leaf 15033172027) (.fork (leaf 1138747) (leaf 67623924883483)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 1450033) (leaf 15033171979))) (.fork (leaf 13691412556) (.fork (leaf 1990763) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1990691) (.fork (leaf 1990675) (leaf 1990667))) (.fork (leaf 1990771) (.fork (leaf 145080544100153216969867424) (leaf 4292911)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 102762974726248130400518164) (leaf 4342101))) (.fork (leaf 4309317) (.fork (leaf 4358453) (leaf 4325685)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 2348851203)) (.fork (leaf 1794083) (.fork (leaf 70926084153425) (leaf 4358455)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4309285) (leaf 4325717))) (.fork (leaf 1794107) (.fork (leaf 1794067) (leaf 1794059))))) (.fork (.fork (.fork (leaf 14362001467) (.fork (leaf 15033983072) (leaf 68725718556701))) (.fork (leaf 65426781003799) (.fork (leaf 1597587) (leaf 2105473)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 14362239062) (leaf 67627683438675))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 100615985504407) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 4489617) (leaf 100615582834823)))) (.fork (.fork (leaf 4473241) (.fork (leaf 90719709601923) (leaf 123318403422882320981590152))) (.fork (leaf 118207768879239) (.fork (leaf 121506572230805) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 55530236715013) (leaf 136904835915945))) (.fork (leaf 117108257235077) (.fork (leaf 136904835899561) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 118208171548823) (leaf 152334099125939478508273848))) (.fork (leaf 134706081079523) (.fork (leaf 92919001325701) (leaf 92919001325703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 135805324288227)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 4473337) (leaf 131407277777123)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 117657945423896) (leaf 100065759117336))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 138430640403999518663131274) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 125905692565637) (leaf 21441483431939))) (.fork (leaf 4456855) (.fork (leaf 132386453901671256282251414) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 55528088969221) (leaf 4227429))) (.fork (leaf 140200686117047) (.fork (leaf 86321394720901) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 140204578889951)) (.fork (leaf 139105067245789) (.fork (leaf 152334099125940578019901624) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 4424169) (.fork (leaf 140204578824415) (leaf 109961363914776))) (.fork (leaf 136904298930377) (.fork (leaf 136904298930329) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 140244250453817950360633488) (.fork (leaf 112710479093893) (leaf 124527476834463938610626700))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 140848787191137255437123730) (leaf 123709890928797)))) (.fork (.fork (leaf 4424189) (.fork (leaf 13087637548) (leaf 139035177109789777520525452))) (.fork (leaf 56630687899719) (.fork (leaf 55531042054213) (leaf 47833655336967))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 109962840309806)) (.fork (leaf 62129454243881) (.fork (leaf 136904835899593) (leaf 136904835915977)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 106114751766673) (leaf 106114751783057))) (.fork (leaf 4424185) (.fork (leaf 4227337) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 59930162520101) (leaf 4522489))) (.fork (leaf 136904835670185) (.fork (leaf 4506057) (leaf 4555257)))) (.fork (.fork (leaf 4538777) (.fork (leaf 8246941245443) (leaf 22541129293829))) (.fork (leaf 22541129293831) (.fork (leaf 40134925950981) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 122609976533143)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 108311895646339) (leaf 123709622395033)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 141302345474265) (leaf 4424093))) (.fork (leaf 117661166649416) (.fork (leaf 46732801187861) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 122109330011298504329281668) (leaf 117659421818926))) (.fork (leaf 11677319179) (.fork (leaf 109963377180726) (leaf 1892455)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 16309092424) (leaf 16309207126))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 135805190037671) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 22542605918217)) (.fork (leaf 14362001427) (.fork (leaf 4473267) (leaf 4456951)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4440571) (leaf 15772221512))) (.fork (leaf 13087318147) (.fork (leaf 10939834499) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 14362632278) (leaf 14362894422))) (.fork (leaf 15772336214) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 16309346531) (leaf 16309330147))) (.fork (leaf 138005018599603) (.fork (leaf 138005287166179) (leaf 15504007363)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15772074038)) (.fork (leaf 15772475619) (.fork (leaf 15772459235) (leaf 138004481728683)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 15772008494) (leaf 11678277678))) (.fork (leaf 41233498071043) (.fork (leaf 4424085) (leaf 1275109379))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 141302345490649) (leaf 17248559293))) (.fork (leaf 17248559295) (.fork (leaf 128108474425509) (leaf 123709622493337)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 112711552868493) (leaf 96217938927759))) (.fork (leaf 96216999387271) (.fork (leaf 83022725570691) (leaf 91819355463811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9060786307) (leaf 118209782161559)) (.fork (leaf 4440475) (.fork (leaf 4407703) (leaf 141302345441489)))) (.fork (.fork (leaf 2007157) (.fork (leaf 4440573) (leaf 4407731))) (.fork (leaf 4456857) (.fork (leaf 4407723) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 119307280507017) (leaf 110511187370119))) (.fork (leaf 4522419) (.fork (leaf 135805726941411) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 4506001) (.fork (leaf 139035177109791426989342916) (leaf 123709890928845))) (.fork (leaf 117111747322053) (.fork (leaf 4424081) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 86322065875085)) (.fork (leaf 4456897) (.fork (leaf 119691183116071077963448452) (leaf 122606218076311)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 126945623585576176900653188) (leaf 69826975031351))) (.fork (leaf 4440509) (.fork (leaf 56630151028807) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 70926084202605) (leaf 39033266823171))) (.fork (leaf 40136939708425) (.fork (leaf 12644987756547) (leaf 66528440393785)))) (.fork (.fork (leaf 4211039) (.fork (leaf 134705544192165) (leaf 142057860602721072089448598))) (.fork (leaf 136905775440055) (.fork (leaf 100949364644900102929432590) (leaf 10200743955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 79791760605869319544422404)) (.fork (leaf 4276489) (.fork (leaf 2080595987) (leaf 1812094987)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 4407687) (leaf 117108525703317))) (.fork (leaf 68727329169461) (.fork (leaf 114912724066449) (leaf 4292939))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 1351717) (leaf 17114833147))) (.fork (leaf 123159664394326) (.fork (leaf 149311194236051052899713198) (leaf 123157516910646)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 12215148598) (leaf 124806583574659))) (.fork (leaf 14698594390) (.fork (leaf 14698332214) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 106115691372703)) (.fork (leaf 16309289056) (.fork (leaf 16846315739) (leaf 15033720928)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 4440565) (leaf 4456927))) (.fork (leaf 4407763) (.fork (leaf 15772418144) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 15772442787) (.fork (leaf 16309379299) (leaf 106115288604825))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 4407775) (leaf 4440541)))) (.fork (.fork (leaf 4473333) (.fork (leaf 134804600693310393056346270) (leaf 105015105904807))) (.fork (leaf 105015105904783) (.fork (leaf 4440477) (leaf 120899075936032527735685256)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 51132727140421)) (.fork (leaf 55528894275589) (.fork (leaf 123158993305676) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 1613893) (leaf 1876069))) (.fork (leaf 46732801122309) (.fork (leaf 123156980039726) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 123156845821996) (leaf 130306155323533))) (.fork (leaf 1744981) (.fork (leaf 67627146567755) (leaf 139105067180253)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4440517) (leaf 140204578889919))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 4424181) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 146893563953245979992965286)) (.fork (leaf 140204578824383) (.fork (leaf 4407799) (leaf 139104933028069)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 4489663) (leaf 136905775440087))) (.fork (leaf 4292957) (.fork (leaf 4292895) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 142057860575698924233867414) (leaf 127008023044231))) (.fork (leaf 139104933028053) (.fork (leaf 69825364418591) (leaf 4522463)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 120295719893927177397289094) (leaf 4489681))) (.fork (leaf 4407695) (.fork (leaf 4522465) (leaf 4506065))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 48934106603593)) (.fork (leaf 140204444672183) (.fork (leaf 4456953) (leaf 4522433)))) (.fork (.fork (leaf 4522431) (.fork (leaf 4522451) (leaf 4456919))) (.fork (leaf 140204444672215) (.fork (leaf 127008023060679) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 105015105872015) (leaf 112163608428616))) (.fork (leaf 55531042086981) (.fork (leaf 148706731317236538923385004) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4424173) (leaf 4424141))) (.fork (leaf 4424133) (.fork (leaf 4424101) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 139104664461525)) (.fork (leaf 4440533) (.fork (leaf 4440525) (leaf 4440485)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4407743) (leaf 135804653068439))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 140244250521373594172883088) (leaf 135805189939383))))) (.fork (.fork (.fork (leaf 139103053717661) (.fork (leaf 142056975131983386175389846) (leaf 144476007398866557538517150))) (.fork (leaf 135802505322663) (.fork (leaf 90719172731011) (leaf 135804653068487)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 127550160291368085226799238) (leaf 4407719))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 122609976631447) (leaf 117659287601196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 46734412128261)) (.fork (leaf 4473239) (.fork (leaf 66526426882121) (leaf 123709085556881)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 100067101294636) (leaf 4362543153))) (.fork (leaf 4362592305) (.fork (leaf 123709085524113) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 12214296630) (leaf 128107132035269))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 121510330671253) (leaf 100067235512366)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 139105067245757) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 120295719893919480815894662) (leaf 151125025727869210456785076)))))) (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 129363770354696766184784012)) (.fork (leaf 121510330785989) (.fork (leaf 119691183188135269272494218) (leaf 4440461)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4555197) (leaf 4538845))) (.fork (leaf 4489661) (.fork (leaf 4424157) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4473287) (.fork (leaf 4506093) (leaf 4506029))) (.fork (leaf 4505997) (.fork (leaf 4473237) (leaf 4456905)))) (.fork (.fork (leaf 4522461) (.fork (leaf 4489727) (leaf 4456959))) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 30239321546759)) (.fork (leaf 1187857) (.fork (leaf 4506059) (leaf 65427854778423)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 139035177055746581992079500) (leaf 110510650499207))) (.fork (leaf 110510650499205) (.fork (leaf 136902151184537) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 123708011454617) (leaf 10201096216))) (.fork (leaf 4260105) (.fork (leaf 2039929) (leaf 12550766636)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 10200834072) (leaf 135801968320663))) (.fork (leaf 4473255) (.fork (leaf 112160387203096) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 12550602776)) (.fork (leaf 1532067) (.fork (leaf 15771992108) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 1990803) (leaf 1925267))) (.fork (leaf 12550627475) (.fork (leaf 85222285795459) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 10939949187) (leaf 14698086424))) (.fork (leaf 1794195) (.fork (leaf 1794187) (leaf 10201686040)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 9329221763) (leaf 129968307114531869905174670))) (.fork (leaf 12953575601) (.fork (leaf 13087473688) (leaf 1597579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 16980599019)) (.fork (leaf 1925259) (.fork (leaf 138004616012003) (leaf 4243787)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 16309125196) (leaf 1990795))) (.fork (leaf 16309313699) (.fork (leaf 16309313731) (leaf 1990843))))) (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 1532051) (leaf 1532043))) (.fork (leaf 141303956119745) (.fork (leaf 1990819) (leaf 40401535092)))) (.fork (.fork (leaf 54633194075) (.fork (leaf 6570777) (leaf 6488847))) (.fork (leaf 6406917) (.fork (leaf 6324987) (leaf 6243057)))))) (.fork (.fork (.fork (.fork (leaf 50471936591) (leaf 6062811)) (.fork (leaf 48995361355) (.fork (leaf 48189956681) (leaf 5784249)))) (.fork (.fork (leaf 5702319) (.fork (leaf 5620389) (leaf 5538369))) (.fork (leaf 39193231434) (.fork (leaf 38656098346) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 6677085) (.fork (leaf 40535769206) (leaf 39595999320))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 4473335) (leaf 112711552835717)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 138004481728715) (leaf 139035177109791426989342860))) (.fork (leaf 16846315755) (.fork (leaf 138005018599635) (leaf 14362828886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 106114751733905)) (.fork (leaf 106115288719513) (.fork (leaf 14698250284) (leaf 14698479688)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 14362435670) (leaf 14362501206))) (.fork (leaf 39327498320) (.fork (leaf 136902151184553) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 10201489432) (leaf 10201030680))) (.fork (leaf 4211007) (.fork (leaf 95667712540696) (leaf 37935634227203)))) (.fork (.fork (leaf 4473253) (.fork (leaf 124806046703747) (leaf 141302345490641))) (.fork (leaf 124808731320451) (.fork (leaf 111225898279995991999184976) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 66528440393817) (leaf 123155503644696)) (.fork (leaf 127005875364007) (.fork (leaf 100344827939109294114897932) (leaf 55530505150469)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 65426915254295) (leaf 106113677893785))) (.fork (leaf 106113677910169) (.fork (leaf 7718396003) (leaf 144476007398866557538582686))))) (.fork (.fork (.fork (leaf 61027123585039) (.fork (leaf 11678081070) (leaf 13422911560))) (.fork (leaf 17114816755) (.fork (leaf 16980599027) (leaf 4489615)))) (.fork (.fork (leaf 4489613) (.fork (leaf 16308863020) (leaf 4260223))) (.fork (leaf 17114816731) (.fork (leaf 14698143899) (leaf 65427989127267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 1761367)) (.fork (leaf 11543863340) (.fork (leaf 10671579275) (leaf 14698111115)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 85221748859011) (leaf 85221614641283))) (.fork (leaf 1990851) (.fork (leaf 4522485) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 123708011454609) (leaf 78582687194285503361908741))) (.fork (leaf 46731190509573) (.fork (leaf 44531361898505) (leaf 44531361898509)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4243717) (leaf 1335443))) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 10403078283)))))) (.fork (.fork (.fork (.fork (leaf 141302345474257) (leaf 15235309731)) (.fork (leaf 12214951990) (.fork (leaf 13087367299) (leaf 10939883651)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 16846250171) (leaf 59930430972003))) (.fork (leaf 57731273482279) (.fork (leaf 13422977096) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 15369789603) (leaf 10939850883))) (.fork (leaf 66528306077753) (.fork (leaf 4362575929) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 1335435) (.fork (leaf 16980598971) (leaf 16846119099))) (.fork (leaf 12550627467) (.fork (leaf 15033917536) (leaf 15033589856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 4473285)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 120900256599710839184916616) (leaf 9866141827)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 14698111123) (leaf 15772442819))) (.fork (leaf 141304358985975) (.fork (leaf 8657575985) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40133852209159) (leaf 92487031319405306755432466))) (.fork (leaf 109963242962996) (.fork (leaf 4473271) (leaf 12080472116)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 100067638165556) (leaf 123157382692916))) (.fork (leaf 12080930868) (.fork (leaf 14698315828) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 15772057652) (leaf 98967723868206))) (.fork (leaf 112162266251316) (.fork (leaf 12080021523) (leaf 12080078900)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 12080537652) (leaf 12080021539))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 4243773) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 98966247473176) (leaf 13087703092))) (.fork (leaf 1253401) (.fork (leaf 12080734260) (leaf 12080799796)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 62129722695761) (leaf 66528440393833))) (.fork (leaf 4309251) (.fork (leaf 12953575585) (leaf 13087334531)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.holeEC 20 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scPropC 19 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scStep1C 7 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.scCapC 21 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21105088069c14c2014f0ed080204064204a104408348408020ac1002887e440175014f80a083e8408c2014f011380a2c3e01000b8da08760434021d1107c88063c07420d810ed08020409420881020082b040842198100c086a04194101a78da081e4406c20152812bc6e4417221dc101c8804841382004a8143c760402820287012b83e843b22014300d38053c18c21f0106c88054c3dc20e6106f08164405161e01065086c040842088102008664402c2099106808002a05170d810cc0870443cc20d2100c840a1e028204610ed087e840c8200610f4883182050709010f708054a04af1b410ed0809fc3f420e91012b4053e010204a10440810041582042100a7409fe3b4206910190809ee1a421a90813bc76041b020a910f7080a44001619808139c048c054101538ec08054c000100cf83508033c3d01026f86908724204d71a810660404be0102012e8133c36043c02005b0131c023c3301025f844086c0204b71fa1012bc190400c20c6080e5c6d043b020c910248822440b0200910f888072a04a701670630403be36820f1103888318401de1b808127c050436220b110125c7684048f01070f404090e010203110ed0403ce36821d81007981a843a220d110e10814441a420401039086444164209110dc08318402221e110708408fe3e020611004082204342102378508808da04771c110f80408de04221c108119c7284045f08810430408ae182200008113c04043c020ca10111c10440e42021f84088240204370d8107f080044110207210d8087f840295021786c0877843b4200c10040822041fc1021384408083e1fc200c08105c17843301020783f08148437c20be101f04080e1b021e6102808660203ff0d810f2083904110206410d808020414820ca10ed0807ee3c021de10cc0407de194201070ed0407ce1bc2000080f7c66040bc219e080f5c760413c201e780f08000203c719a10cc04077e3b021ee106708000404c20fc080ebc076c0102088100b086b841dc201d680edc05041b021f010ed081b840cc21ae100b08658411020d2100e18798402bd01d786c080204064204a104408348408020161057082b0405c21ce1021087d0419420101067083b04330204e10d308238401c101d38fb08660202c70d8106a0830041102040100408070c3282016280e7c22041a8101cb80b783d82038f1a0101b080002038701410d8080204194201bf83b087c0203770d810d808108411020401056081284330206610f80406de1cc21f4080d9c36041a820c01044081004360200810ca083284035f1f0100d5c6d84330101a786c08068c11020ac10cc082d841e42006102008190408421fa1065086d843e0101a3843082d82033f0e4100cdc66040c820a4080cbc2d8418c21c61000080d8403271d610d004063e02021e0100c74002e00160d6102b04053e0282014f06c04063e02821f4100b08658411020d210d808020412c20ca100c5c7684030f04610e204060e02021e01065087d0402ff1b0100bdc220402c101778f308660202a7014106c08790410020e410440810040c821b010040869041482015280b9c398400f5016f80a18090402cf0d81043083c8400c20881020081904158204210fd08059a02d70d810f2083904110206410d80802041482016786508058e3e021da103308057e34c2198080a1c050410c2011300a08018402860641023087e843b4100bb8ec08360414c2026104808040433020fa1005d4056e38c20c6080abc05041b020d4106008150411020401032086c040102194104a08054e3b421c4100a7c11841f42014b86508051e3c02198080a1c05041b02086107908018411020401032087284158204210fd08710419421da10f00804fe1f421980809dc10043481012b84d081e84025501378da086e8417421a008081c040c084101338e20804be07421da08095c36840b4101278cd083f020247064105504047e134201a10f5083a8201e700a10450803fc01e606a0808dc7284388101178d5082a84110206410e5082b04054200828089c7104021f08810e504042e19420107806181282020704010790403fe114200a107c0403ee1a421f208077c03bc1e4100f7839086c8201e71c210077c1004164100df806f80c8201d7088100404039e010200e384408748201bf0d2102904036e0c02192104908770434420dc1009087884178201c105c083884016d00d7862086f0401660bc107108188403821a2105104034e044200cf82108032e08021c208063c710418421e808061c1004084100bf862081804104200210ce082704014e004105c086f040b820bc10fe0870020177018107e0402de0f821c008059c31040c0205c10de087004178203c10057c77041b8100ab82e087002014f19c104e08001c038100a38da086804013f1ec107c04026e1d8206c10d604025e3b020d810cc082b0414820881032080b041c8208c10049c73040001008f8d20810043281001b80a0836041a82001b00334022e02820d810f208018c0037088107a081d04003500878080833020107003b003b4000e368200030ec0400ae368204c10015401fe11821e80803dc03043e81007780a08360400e60741002d800fc3301007380a0836041602068107a0801be13021980802dc05041b020741002d401ae3682014105a080d043a81006780a0836041a820c0102a082204080206410d80865041282005e8031c05041b021e4104008390411020401032086c0434820a41002fc00ec33020981001f81a0400b702410e204015e18820441042080102008f1d8100238360200a71f8107c04013e0f021b808025c001c1701004781c08000200871d8106c0816043301003f84c0806043d01003b8740878040d0100378d4082a04050100338d80800be11021c808015c32043401002784408120200470881004087c02003f0f0103804006e36020b00800bc0c043a020d008009c1404320209008007c040400171e0107004001e000e06008001c000c34010007850080804380100038600810041002) (ReplayFast.packedGroup 6 0x321025087a041a42040107d88644416420e1103d840d8e376205e102808038206bf19810043c7804010d032386c08240406460cc081adc0d440122022702108027c08020c8105d8870840d41028382108078c080203b1014140d5e0ec21c4081a9c0d1c3681009f8da086c04084202a10440810040c820d410e1082a84013d01e386c086c0408420881020082b04094201e281a7c23843b61034b8cc0800fc061503478040812841b620881020081c841a820b2102888027e3402002b004f80882068705b10cd887c02067f0b8105e080cee14421a21031040cde336209b08199c268403621eb1075840cbe3b020d81004081284110204010f2083f8402c20ac10fc880004018200130fc0866043c021f408195c1ac4356103278620818041722025701c881f44104209c100538085c00810287814386d0206471e010da886602063f1d8106c082ac4063702b1048040c5e36821d8106a087904056f02b70d0040c4e1bc21cb1065840c3e014204b08185c22c4388103078f08802c206071b410ec08013c02221a010508802c205ff1941003740bee35421f31044081c841582081100378240205ef1b410d0083cc405e70731069086cc205df0b31048040bae36821ca104a0822040c821aa102a086e0406621a008173c3504180205410440810040c821b010ca08250400de00c6808dc05043542026b044083084023500f7807b8340205c71e4100004068e1a82088100d140b7e008207d1010b40b6e3a621ac0816bc084414220d30814fc0a7c0a61023785b0831840b2202368163c760439421a4104408100410c20801016340b4e0c8202cf84a0871020597014106c083d040e8219308163c00040b220b608121c6c8404860b608161c24c4340102bf8588804c4388102bb80a0878c41c621c40815bc18c4000102b38d40868c204d71aa10550822040c820ac10150809aa055f0a3104d0808c438620ea08155c30c411021e408153c20c41f0102a3844086a82053f0d21021840a6e106200008135c01bc3d01014781c88270200df0d810740801ba02e703610d004090e0e420910811bc08443ac2000280ffc00c4340102878fe883f4402ae01630d004077e0fa21c008141c12843e0102178de88700204270bd1020080f42041f025f0f404089e02820d8107a081d04194101db8fd08190400c1010b8ee88674201a700d30f40407ee110208610630406de0342011f011dc374433a10027801380202039705d104604075e1e0219d0814bc05041b02029700eb8072c02de074104e88714403a20ca1011d86c0408420881020083c8416c20c6106c8806da03971b410ec0874441f2203510f6881e44039601fb01208042c03b501d78da08760402820d8107a0805bc3a220f910f6881e44039601fb01208075a052f1b4100a0803441da202d1022881b44052d016f8da0805bc16c20c610113836440396023b01208058c340204d10468802ec11020161010786b82044f022701098085c0506020e810bc085c043600c08109c084c01820fe10440802041ca21da08109c0a4c042601de8113c089c050e029300ef82204036e018100ff4077e1b0209510040824043b42010100af40a1e3682014106c086b4403fe088100408768408c202670eb0808ec02c601db00e1c23443401023b811d8055a03ff1d8100a0836043c820ac100db800043302025107308063a044f1b410ec080504044e01ff000080d841cc20de102c88060c0386088106a0806dc34020251078880a1a03870d8100408070c3e021da10ef080a2a044f0d8101498089c330201df07d0806dc0507088104a88070c050501b78ec08790402c21ca100008016c3dc201b680efc7684010203210250822041a4204010f20801443f2201df0480408ee3682014106c082b4405a2023b07a081d0439a20ca10d808108411020401066883c8409420b61011b87c0204771b4100a08710402de1ca104b082d8411020d21026880844142208d10040865840322000f011d407ee3682014100fd803440486015705a080d040ea2017300a3809aa04871b4100a087d4406a21c4100b78728418c208810121409ae3682014100ab82d04068207510135805ca03f71b4100a080a5c1682034107a881d4402e601470135c09ac020201fb044082184051f01e10630407ee1b020ac10cc0817843b421c61012d409ae1202095104408058404d501478ec08360419c20a610da883184028e086080b9c760402e61da1004087e84110206410f208058400c2000105b087b841cc21d4080b9c76041b0201730630821841e42088102008790402c20ac10fc8800043dc20cc100fd8240202e719a10728805ca028f088100b082b04028e0cc080b9c36040526198100808780412020cc100bd8254205271d810560829041102064104a883904052502978da08760402820d81014b82d443a220f9101a887104031e1ca10d2082204080200810ca08078e03c61da0814bc0a5c02af1b4100a08360434020d4100ab822041e8207410d8083282052f1b4100a0836043aa20d51014b805cc334200bb044082b04330201010147815441201028f8fc8810041e42015a80b9c668402e50293800087b84120101738ec08360402e61981056082904110206410430802041c820b61014987c0202e701010f00805cc04b60c610f80821841e42091106b082204080207210cc883f8402c21f910d908240401820cc102b0865441a01017380b98220412a2028e80b9c76043c820fe100b0800043b020e51048087e4408020f2100b982d82052f1d8106c08768401020321025087e8404b608810690810040c821e4107f080584158205210fc88018416c21c61000087b841cc20901014b866043c02007a814bc360402a21e508149c00041bc20591014540a3e1ca20900805dc218402b5014f8ec08108405420401032083c8415420c61008886e02034f1b41000d8680200171b4100a08194434a21a81054081a040287003305284072e028202510e288314408a2085100e58050c02ae0b6106308002c3b02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x453806386602089f0141035080afc0441044b8e20804243301044780408128408870881020087284158204210209410fe11620680821dc3cc4141100c780a082b0432820881020086c04348200c6821bc31041342064902e08692407be0a4901eb410ce388201090340410be00de0413834080d2e02820d8105c480d2a040f017703404105e02820d81012487124189202b101234107e08020448811fc0e443ce202ae8211c7a040d020c21018540bce3682050102f0876840f121d010424866c409c203630143c67841d2208e080b7c05bc0281018f86b0837840f120bf1040486b0202df084900248710201ef1b41033887e2418c208710d4482382084f1d8106c08240402e6198104f883e2409c203ce80b9c178406c607890dc48138205c71b41012d82d8405c61e9100b940fbe18e203ee81fbc22041582015785c48660202ef014106c0805dc33020ac10ca082204080200810d2080d5c3e01017780a08360402121b610e208082c3e01042b81c48674208170d810e5082b040815032f8da087604092207090cf04008e3b4203770cf04082e01d61ca0814bc17843b61016780a08018402ce064103b087e843e01018780a08360410c20f21003082204080206410e50810843f4201870f8040ede3682014101db80a5c3b120d8906a880b4408a206d10105818240411020b81058008c3b420081025082204080219910fc883a241e620ec1048081544065d00238744836040bc200230760810ac3e02008101908128411020d21020082b040b1204210cc087804007601cb0650410ae1b020d61014486604158208810430825440855002386c083cc400461b310f80834841ac201768105c360403121e8907988008c36621da10f80834841ac21e61010540a5e02820e710ed080204064204a10fd0822041a42040103208350433220fe105708728415821d090d48816243f220421003080a5c03a20157011340a5e052e0017027080fdc084e00f681fbc06243d1203f6807bc6d0401ee03f701bd87a4402de1f090d004005e36821d8102488224417e1029780a080a5c002e02510cc4837c41942068100e58004c1312036e800bc05043882001700abc06243d120022800bc6d041b020e89000b8008c0d1201570760805bc35120a89034882fc4030200c1014486604031e1e01001d872243ec100178da0876041b021d1107c881e441e62018f07608090e00261980814bc6d043b020491038480dea01ef00f70da080a5c3e1204d1012183402052f1b41014b82204191200170fe880a1c340202f3024440a5e36820d410cc88680409121fd1014b403de3682014103708058c11121f010d00836c43fa200f6816fc77c405bd013f80a08360439420ac1009f410ae12020e5105f84008e368200810fd0822040c82199100308008c1e6103f78da0802043f42088103208664400c200890011c7c2409a20b6081dbc6d043b0203b7078481c240122036f030486c24004603f7002140ede36821d8101db82d4406a20b09021380fdc085605e102808108a08570d810cc083584004609f10f8080204064204a104408348408021d210184872843a121ce1029086f843f2204210504834240a1201410215808fc083e09010d048105c18420b1101034105e0fc21e810c8482f841211023f80a0871040212023f0fb0878240d02041f83f88107a08571bf106f88240207ef0141056086504110204010040869043b4203f70f804109e0c120e088205c0fec33010403820186d02030f1b6103308061c1941041b80a08360434c20fa101ab83282076f060901db8106c3b02040b021386fc4341205510ed08000401021fa104408190415c2006102708378417e104278ec08109c08560d61020b827c43e0208810190874841a420a090e7083784000201e10209410ae041204e10570870241102072100408302407f5042786c08109c09c20ae1000482204080200810ca08082c3b41042786c08105c11020ac10cc08178408471da101908348439c2041f8338876c2075f060101e081024075d04178430802043b421f01040483fc417e1040b86c08790410020e410440810040c8200810004829043b421f01027081784070d041b80a0836041e8207410ff88106c08160ff1020b4106e0fe21bf100fb4105e0ce20bf101f88348439c204138738876c2081f03270ef88095a08171f010203c12840802042106f88089a08070d9102f8867c418c1013f809f8710207ff013705b040fee02821da10f80807c40cc21c408011c27c41ac2002301c540fde03e21ef10e2040fce36820141077880eda07df1bd102d040fae0de20ea0819fc0cfc06be1af081f3c2bc405e103e38ec0879043a420313000040f7e0c02002104e080e9c178103cf80f3873c207b71c01067882f02078f0d8101e3822041582198101ed824043f220811020081c840942041101e7406be1b021e410720822040c821b01004082904035e068081d1c0e8c1b01024b86c086b443bc2024a81edc360409e208f10f808041c0d0103c78ec08360410c209510d808020416c20901034087c0401e21f710db080f1a07af0f7103b886dc416e103d381b880002067f1d7106b880e2c0ae100d786208036c00821971006b80cfa079f1f010db081a0206bf0d8100b082b0406bd03cb812f81a0205c71d8100408096c110201e1017140f1e1b02198105608798411020d2104a8825c402e2090081e1c2204077f1aa107c040eee13421e710ee8806da076f0e71033880dea07670d810f2083904110206410040829043b421f010cd080eaa075f1a710e0040eae0762198081d3c29c4380103a38d80802043d021a610ed040e7e36021e8081cdc2704072f0217005340e4e38e20bc081c7c7a043b421f010db08057a07170d810e9082b0404e2038786b08660207070c410300871c418e2037f80ef811c206df05e101b180ddc3b41036781b380dba06f71da1043880dde0642037386908738206df0d810ed08078c09421e81020086b4406d71f91048040d9e3b0200710fd88768403c6) (ReplayFast.packedGroup 6 0x881069081c8439020ac10e488204400de05ff000087304155200690fd48240433020fa9027d417fe3b020d810418816cc0f520fb10dd4836a402a2090082fdc2a0435020a50815bc6d043b020f810dc080cc4398202b682fbc009c17520d010da082d8418c204d1074886802092f1b4100a080fce075203f281fbc6d04028203f7006881944179206a10618822041582006f06f88125a0be70d8107d8876a41b51049786c08125c01a503f782ef816a433520df101fb8760400de05ef856082904110206410d50839040bd71b8107c08083e3982029a81fbc0aa41b0206a10067830c408d60fb101fb4125e092e046a82d3c073c360105df82ef826a41be205a682f3c3ca4035105a782d3830843d5205e7001580ac4041e0d4082f3c6d040d420c310e108220408020d41059080b0e37020f81019880b0a0b4f014102d3800ac1a820541044081904360209410e2080ac4087d05a78dd880ac40b4e01bf80a0830c4384205110440810040e421ca10210836c4388201bf03404178e028e000682efc6d043b0200a302edc12441d52056a8251c28c4094609a082ebc19240ee20f7103e482dc2038f0b61063086d043b0201e10f488071a0ba7004102dfc65c4086d00a38da0837c408f6002b0051816fc0b9606a1011081aa40b9f1ec10d004028e00de0ac1044086a8418621b81011080cc4014505cb82cb83e020b8f1b410350808840e2201fe82e1c138c030202fe823dc0bfc1f620d81060080b9c08ce04010084811ea0b7f014106c0830c43842046b04408100439420ac102108112e3d020c2107d88112a0b77028102dbc2d24330105b386c0872041582198105a482e24050105af8d5482aa20b5704bf00204169e055206a08217c6d043b021f5105a8872a43a220ca906f8810ba0b47040102108150a0b3f09a102ad8374409520eb082cdc6a8415420881032087284158202a102094046e1f62011b0cc04165e35420b210550809ac11020401032087284384202a1023b410be0f621aa10550822040c821ca1056080a84085d0593844082b0400dd058f805582e020327021100c94162e3b021e410454800040b0f0de102984160e0a96070082bfc19c410e104a3805481f240945057b86f082d820737039b0300415de14220f3081cfc085c32e203de8219c790408660881061080e7a0ae71b410ec0805040ca21a5106c482e240d021b010440879043902000105a4877220adf1b4105048139c0c621f0907c04046e1542011b032080424054206808219c05043c82080104408100436021a4102194085e1882060104108670413820041010b811c20ad70df102b1c7ca40ac505678d4082a041c01056381588141a0abf0f2903944156e146209a105c8879c436521dd10ce880ccc1e020b29049480ca40a921d2906944155e0a520553016bc64a405ad0553843083c8412220881020081c843942042102888136a01570c41005581802091f092902a440b5e00de0ac101178005a046f0c410300804a43ba21dc101c880484104209c1005382e0401571e290710802ac0081015b80ad808da0a9f067104408218417e100278da083f443fa21a0080edc6d04028202b10024821241c52062900ed819443aa200290104839c41a1219b1001381e2203b71b4100a08076c0a9e0ef10d14815c41ce20d090cd881e2401ce049282a7c153c028101db851487fc41ce206710684866c40f1201db05f84153e38821ca104b08250411020d210320821840102022902a086d043b02054f016b822440e121b090247832c20a9f1c290704839c433620788816bc6d04026e03ff063080b5c0325054b851882684185204290251c128c33a10547832081504026d05438f4081a041f62045681c7c6d0402820d8100688194417920d510258820a408d60c310e108144411020401039082b0408420db101c7414fe086e0470829dc6d04050f02870070414de13421e710ee880eec003e042a8299c7f240505052f8ee080eba0a571b4100a0803443aa20029073887f2401bd05278da0805040ca21d510014808243f9219b101a18009e004e09b08291c3ec41f81051f8cb8810dc1782051b8289811c20a2f02b100054144e093e06008287c13ac33a1050b801580a9a0a0f1bb102454002e00160fc8800fc1f24003d050380a08360404921c490de4413fe3b020d81055886d241ce219e0827dc6d0402820d8103288694417920d5101e48055c3b9104f784d0804ac1b9205c90ce480fba09e701c904e4413be03920ac88173c0b9c0281029f841880a7a09d70a310f6483b240a9206c9038040d6e02821ac901ad82b2209cf02c90e64810ea09c70d81026fc300408de0466826dc11dc3d0104d78620826840c921bd100648134c06560cc88137c7a040992026f04644134e188206010de88032438021f4907a481d22099f045b0265c178403e204ba81b5c12840802036a806fc768401be1f888263c76041b020ab10da4839c400450457822b8360209870dd100eb412fe0c0219c104e0802ac08e104bb82318126a096f07d1023840f6e0c02002104e080f6a09670f890257c2d243ec104ab8ef880d243a9204708253c0004396200128251c35240a9100b7830080084338209c105e0802dc08e1049f8fe0865220937045f06c04125e1712047e8249c252400e201488247c01c4002d045f80c58792408bd048b86c08120c03161e49022f8111c03e21da08241c05041b02025102318120c090f1a6107248768406420d2102908242209071e81021081004094205e10ed04117e08be0140823fc3ec43301018b80c58041a08f719410cc0411de089e0680817fc350418020881020086c0405fe1e808239c65041282034a8233c350418020881020086c04328204668237c1004328201568235c30c438420881020082b0408420467803781a0208c701bb01034117e3882017701e58728208b704470ed04041e02820d810cc080e8c11021ca1009f871043b420107001f4062e02820ac10ca08220408021b0100408690403161e80822bc22c41712))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b843083c84110204010f2082c84056d070785188268403321e9900d883a620e070019034c41bee35320a99014c872641be20e29037d41bfe056206fe837dc0ac40df506ff80d9804da0df701b3009b80b8a091f0671026341bde1d620b29037b874a40952048e837bc28c40dee0c990f8c815220def09a1037783ac416520c99024c81bce065219d08377c130c134106eb80a0836041e820741044c81b9e056201968371c3104178203830020877c4013106df8488831820db71ac1026883cc20daf0b910369c79c43ba206cf83808128c034102d3823483322036701b300a08150402c602d280d9c05041a8205410440819043602008104a087c043b42041b0230806ca0b4f05a70580404ce3f4201328365c7c64165106c782e88150a04a71d61012d81b0c02821da101d08668438820177012941b0e03f61ca0835fc3c6407ed040b838c800c4044103fb86a08220410c2015a80cbc6d043b020ca10d80810841102040106a0879041e4201968171c360405c6065b0ed080fec0bc219810205865041482088102008190410c20c0107208071a0d771b19058c40b8e01021fa10440819041a820061017141ade3b020d81004080c8409421fa1044083484080206410f208748400a21f9100308129c330209f106b0824040aa2000106f082fc434121ac08253c76040bc2050107d883f043f5204a68359c10bc0c5206a70fd08190400c20017035141abe1882060104108670400ae0919008c834620bef062902fb41aae003601170045804dc0d2506a78ed086684074204ba8351c02040942069f0440810043ac21c6106a082c84062e013707c041a7e0102025b034dc22041a820136834bc31040c02064b048c804640d2e0673018c828640d1d06978e8c814640d1e0d188325c042c0a32064b002b4042e134200d783418035c07220f0106e88042a0d1709e9034541a4e3b020f810029864640002065f0027805bc034d068f829f867020d170097034180e44365206628341c27040d0500d783238025c000e03c104e08770407221c190ee88035a0d0f01b10e0c86ca43b82039101e081a0e000e062e8325c64840c960820833fc6a84022e067b84408728402dd06778400804ec01150673862081804123201190f0c838640c321a190238827a40cdf01210ce08770407221b910094819ae365203c6809dc04ec02dd06678418824c4000506638ee880f1a0cbf1b410ec086904128204010320820040a820001002786802060f0001070883984060d065b8e50869041282088102008190410c2080102a08071a0c871b410321805020caf03ab03c44194e1432064f810c8001c078209c10325c770407221c19030f4191e13d2023703178025c07221b29006b4190e01a206510d28875441da202d10368818aa06e7037301f840bbe038600b082b9c182c012f0b91012b80e44104209c100558029a05471d8106c080a8c012e057305c481a04360204110150822040e4206410e408204415421dc90dc083ea405dd009786c086604158208810d5086c04370200970f4040f1e1342060b02618035e146209a1075882ca4183204190247c123c33a101ef83f4800a206cf0401040c4149e1a1205268315c18dc0c55058782c3877a20c17060b0518418de0786001907e4418ae3b020d810315818ec3fd2063704f480ac41c5203c307e480d9c360208c9021081044054208810690810040e42064107f482b0432221ce107908204415421b8107c0838441062014f0598804440fd20901005886fa417d209f100f740d9e3d02068105c4818a40c7e036706088718401ae025b037487684334203c681b3c76041b02000101518698406cd063f8f20806bc110203a2831bc18dc096100f3871480fa401e5063b8309877a20b570c410410816aa0c5705870319c77a40c66062a831bc76041bd205e90618870840a220881020081c843c820b21048886e041f02083100008044433d20c608319c28c413d2062f01c882e440c15062f8410867041382058f005340f0e0bf60a8101e1872020c57196902584161e0c0e06128311c0c8c000106078794835a204ef0b49027d4109e1c52196901c74185e38c21aa901f0414fe072202138d948187e0b3e03ba8309c184c03d2061f01588084c1d12053f00b48724407a208810690810043c820ae10e4082b043e4203210f7483ba40bf60fc90714835a41b020601029b823840722002104e08185c33020e690e0083d24178206e9014b86ba4084d053f86b48189c11021aa10d80814fc04ee09e10720834840c821e690520817ec1f92053701c88181a04ef1d81013b800020a7f1cc103d882a041f92053701c88208411d200e90ce087da40a7d0277862080dc41062027707e4814dc0c46039101748208400420721002082ba408d20bc10eb883d241ae2039f0104829a40b0d027786c086a040bf61ee10c98879a406d202e90e7483ec41a4204010390819043cc202c90674813a43302027702574189e3c821c8102fd83f240c471d810620814dc072208210474803a4004219c10fb4814fc000203710418801040f520469053482f041e92039e829fc310418221cc1002082aa432e20669029f4187e0ad202ab0109c2284096102ab8ec083da40052060f015582b043cc20a410440834840c8201690f34839040b5e0001041881da40f5105af8e60816ba0c1f02690cd08183c04261e508155c3604330203b10db4813ec16d203690200875a20c2705ef06b48186c0ad20e2903098220410c2067106304186e0c3604b10dd8865a40bd602ab04b44186e14621d810309822043542016907c086e0410620a810e6083f24000209e10690879a40c0e039105c88182c0a6d06078620836040c0208210010827040c2e1981073483ec438020da907a4819a40c0e0bc0830bc360434d21e4901cf829a409f506138f2086ec40bd5060f87d8809a41b51060b8e34831a40a9102a3841883e04054605b282f7c17bc3b010607825f811a40081060381cd802fa0bd71d8102f5817fe3b020d810d50821a43e62) (ReplayFast.packedGroup 6 0x4db035f803ca060f1b4101838760210470c41030081abc0e3e091900e04207e0f0e09a08333c6e041f021cc101988199a01271d81054081d0c012607b0840dc202c102f080f00b78204e08f6013703894203e39421a4104a082204080206410d50820040a8208068405c2b6405b21929003780bec32820a4102008190418020e410403c04dc056d079f80b08658411020d210d5081cc40f3d080385188268403321e990e6c8336409b20687074c41ffe372208d90ee0868840de200d903f941fee0cf61aa083fbc193c0e45065786c0839c43f9202f381798195a0fe709a10215c007c085601a083edc20c40fb507ef827780ac432d2035a8285c142c0fad07eb86a080a3a0fcf1f5907ac80f6c0eb2009883f1c34840e4219610008801ea0a17050b015d41f7e0ba604708285c728412820881032086a840a82002b07c08142c0fb70931032f41f5e077e076e83e9c0d4436b2042e83e7c360413e204a70cc041f2e16b2035883e3c00643ab1012787d88049a0df70629037d41f0e06c6198083dfc3604394209610d20822041a42040104a8808a43282001301c386b0204870d61012141eee188208210474803a400420d590ce087da40a3e004083dbc05041912099104408100439420421011387102008f00b10cf0837840aa2004683d9c33840a7501038da08040c3b0107af8da08760438b2076f0081c124411220f9900588040c0d8d079384f481e4a07d70a1900038051e028e05368371c28c41882055906b880f7c1782195902348010412b206e300ac879641cb205490ee08196407d507ab82818020411020d4100df41e9e0b3600ef009b81dca0f47074b03bb41e4e3332079283cfc04dc05850777809b81dda0f371e710ee880eec0dde058283cbc19a40b55079387cc821640efd078f854081d8a024f0269009341d2e1a8205410440819043602094103a541e2e3e52007e8129c6d0404a61a0100c3804ba037f0137003f403ce1c5200f303c181d7c049e06810f4082204037e1ca1022741e1e0cb20389028741e0e1c52013700e141dfe0aae076e83bdc08fc0e3d03bf8077800aa0d0f09e9034340bae394202eb0440824c4077d077783bb8220435421b0107c081d2c126202ea83bbc3504394202c3013981d2a0edf076f0099c166c0ee71b4100a083e0412620831032f81dcc11021b01034080d2c11620a410e20819040b860e41009941dce36820d410f20804ca0edf1b4104c0801bc09c60ac10520822040c821aa1072083e04126208310099c04cc3401076b823d81c4c00de0ac10520822040c821aa1072080ada069f1a59052c80d3a0ecf02e10e7080d3a0ec71a810d7041d7e35420c3102e7c1a840b9e022083adc006404b1007f804080c84094208810690810041a821e4102c482c84084202b7003f41d0e35021ee10fa04173e36821b8102e783e02051f1b410590820041f0209310d008142c026501a386a0830040346088102008378410c2080101478011a0dbf0a99022c80f1c10b1073b8267826a40d37031f04a881a6c0e7504cf81588133a0e8f09e9008541bee36821d81037d871640e8e06df0395c12441d520581039541b7e0dbe0743062c81d5e1be201370450835040a82045904408190413d21b0104a0821640562074a83a9c68c405660a810fa041d0e02820d8103a1809243892074f809b83504110200810158801620e97042300a041b7e02820d8107a081d040b4f0df102d3804da0e870df102ab4148e3b020d810480872c413e200010cc087ea40a4505578077804da0e8f0df10da0876040e8e049104488160401221f11016b8155c0b471f990294827a41e4205a307cc41d1e1b02074703a180e040dbe0d410440867a40e1d06df836f8272413d20799038580b0c354208810f208071e33d201c6836fc67a40dbd074780a0836041e820741058086c0411020d410cf48070a0e8719e9039b4136e1a82054104408190418621b0104a08136a03371b9904f482e620e270d81023d81c4c11021aa10d8080adc3d020e41021983ec4033507138f2082b040e2500ef86a0830040a8204670440810040c821b01023941cde0e760736836fc6d040dbe0b210200870840d42040b0077868020dbf1b410dc083e040b8e09310288868040e421e11036f41cfe013200408161c0b0c368101c3821080a8408020641079082a840385057b8ec081084029e0401000083c840af50737818f81cda0e7709510fc882044110204010390835041e421f3100e1c2d8403860c60839bc05041b02070f0440835041582006f02238059c3b420b6106308070c04d604610d30812ea063f1d8106c080e64063d02e38305814da0df706fb0171876041b020ab101cc826a40e670df10158838a4120209510fc882044110204010390835041e421f31009b80ffc18c21f2900e1c6d0437020f810f088070a05c71b410ec080b8c0e5f0491075481cae01221f1102b541c9e1c52016705f840b8e1c5202e28391c1c7c02d7039105c8805aa0e3f00210ce08029c170206038620818040c0600bf03e080e4a05c7014106c080b8c04921c490ecc831441b3206eb86f881bac026e071b86a08220401020c488375c7ca40e1e088106a087904082e0c490190812841a42040102c482c84056e08c08171c05041b0202e307a081d040b320df1036581baa02d7060b010941b2e03d2013704508350415920881008586c043332190905804173e0e2205ce8171c0b8c0dff0df1037f4167e14620b910f3886ca43ba2059f02a481bbc0d960d288099c760400021f29002740b8e056202e280c3c6d0439421a4104a081b0c11020401032086a8410c2080102a082d8434021d8101b081c5c0001016784308018402ce0881032087e843b420187009f404be0282012f00308059c0c8201328097c760402820c6105b08718406c200010f20822040102012f0f80871040ec2016a838bc6d043b02011106c88070c1331071386c080adc0237011b013541c3e36821d810d508218437020f81063082d8402221e110468839840005)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f30371c7fa41125079383fb81d1c053e053701c8820841ef200210ce08270410360793038bc38a43ef2016f03ff87284348209410440810040c820af90d508218410020541038b804dc05f21b8107c080c1c0dc603030e7c4162e3c82080104408100435420c01009b8199a05371d810f2080a6c0b15029f83a38206c19f104ab80a08360409f202490e24823e436b20c51007c80ac41c5206fb0fbc874040c8e07f7036b81e6438b20391041083de411d2077900748008436f219c105bc87da41382037906f881b6414620c4104d081ffc0956029f03dd8010432e2043705e0811c43af20d7902bc806840de20879003c877040f721a21009480ee43b720db903ef8674432f20dc904dc825e41d72054900bc879e40fcd07df83e481f7a053f1b410608811a417821d7106b883d2418f2039f053480a7c110219910e9081b6c07c507df851883104134207bb0020865c4086e0bc101ef81f7c15e20e7901d7879640cf2054902dc8372209570c41025581f24117600410cb880f9c07bd08bb85188304408d208bb05e0815243ae20d7107a4869e418f2039f053480a7c11021991079880f8a053f1aa100408199c053e07888255c28c4188209a10255829e408d20bc1045783d2409ae039f045d815240f9600a9038081bc400f21dc10d10804a41b7204f70ce8422ee0cb202790169412ae14620c4103dd8010406e21971021b82f0407be04710374812ac38f205590054831e40a920479045d8199c026e1ba106a08000c110201e101a7422ee3542086904408348407c601e103b3412ae14620c4104d0818040e0202f103b881bc410f200790fdc83ee43cb21dc103dc868840a921bb905dc804a407721db906dc816e40cb219d106e4866e40956034904dc806e43d720eb88359c0ac4376206b2835fc1ae40d7d08b784308164c088508b386f88142a03a70d81030087004073e0e6905348074a06bf01410d5c81b64388107df86208180418e21fc103ef407ee0a02067100fd80d7a115f0c41005b80f6c00821e29026b40dce0ce20c6101b9873c20d7f02b10cb481afc1c5203e9024b41afe02820d81035f81fae04921c4901c086d643e220df1005081faa0d7f06bf03f7c37c4014207ee835fc38a407d20df1005082284106e0553000b81afa0fd704f3002c8020409420353044081004190207ea83f7c0504157207ef05644109e07d20426841bc20dc057108238714804dc038602b702b48666413d208228455c22ac0e4d02338119805ba1157016f011982fc2114f00c100494228e13d2088a844fc25443f2208810200835041e420193809b8064a11370873041f4225e02de02c78e508690418120881020081c8434b20a5900408650438120656838bc1fa4026e03ff036181c5c058d089384478220c0c721a39041c837c41115088f8d9c8220a11170c4107148220c39720339051c838e40562088784398215a006f1f29001b4220e11061bd9034b4220e1106067300854220e04320696843fc32e4097208b9005c87ce41fb20f3906f8821ee10ee0e290435421de1c5208738314805bc3942094104408190410c20541009b831843ac201868437c151c1281086b8158820ea10cf03190e8c8346210c701210ee086e440c15085b842d82f241aa203c906f88217e1c5203b6842dc215c0d6f07390eec86ce4167202a381018087e0c96010a842bc215c06721d39069c82a640a72021f036fc15cc3a3206af01c882e4436521dd1036f4215e05c61939049c81664027201468171c6ec403d7014106c0807ac3b321b590f88878e439320e390628836640a06021f03c5c07a41be2078a80f5c07ac0c721a39051c8051e1be2083e80f5c37c403d602390d4c80a64107501eb80f58051c38720c3901714051e109e021e80f5c07a403d60587861c8080a03d71b410ec0807ac092208910f94802c408870861022183c8203d702e30101c15cc3a3206af012dc0e440a4f0b9103054087e0df6064b8dec8192a10770629041d41ace3e5206b28171c0f643bb2083f8f9481e9a07e7056901f940ede0fc205d9021c836241bb209d9041c800e43fb20fd903ec80edc0a321bd9002b8208407220b91041f87ca41ad202e3028b420fe096203e9042540ede0c5203b6839fc310408e201210ee08648417b2073e81e1c7ca4078503b783038185c07b21dd906ec820ea0c2f1b4100a080fcc0bb200d10328869443aa219d90ec4827641da202d1022881b441096061701db80824107e0609042180e441382000702bdc07cc0e45083f87b4820fa076f01d901db815ec03d2021f0ef481d1c1ed2052700144087e3b02190907d8809bc0c7e024b0f4087304082200010390872c4043d057b8ec0815ec06421fa1012d834840c820203003080dac16c200f100f5415ee1b021da10d3087ca40c7e057b0f40407ce38b209e9031d402ee38b2072281dbc76041b0219810560829041102064104308696401020e4101a1800a41ed203b705b0802ec03e503b780f487b640e8e1de90c84835a411c203b702c38001c028e000a830bc36043c920617042b8358413e21f01004087e8406d60881032087904158200610151807a40e8e06b70ef440a8e3b02025b05b08298403e5085781048215c0c1202a2830bc76041b020f69001480ec40a6603b30f8080204064208810690812040a42058904d882da40b220ed90000832840c2e08c08151c0a8c03d207f703a3871640c750857850c8001c13820391042140a8e3e5202a28429c207c077503f3842786d04028203f3041d4213e3e5207d28425c0c3c071d084786b88210c072209c1000380f7a10870b91030581e6a107f067102954149e0a4e0208841dc06cc04a701370129414be0a5e0120841bc65a40fa504b78300839a41f621c0107e0819a4096d07db83ed83e021067081f036c40a7e026e1ad905d086e840e62029f0001420be1a8207310600822041a42040104308296404520801016d8011a105700a103eb4064e368203ff00c983182104f0d09019b403ce1722079a835fc0ac432d2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5190dec8015c104203910ee88084c0dde09e9036b80c0c04b108ef83a381bec11de030300c78096439f20019030481e4a11df0a19010c8001c031e00f384e080c0c072200f30e7c41cee03d2073b0361c6f640f8e06c3000c877e20d8702b1018181a2c0eb5073b830586e4417221dc101c880484104209c1039d8716413d20df10361823ae33320667055081904056202a1016541b0e0d8608e783218015a0d8706c30321c233c343106c38003812ac0c1202b10181873e4031e076e839dc0bbc06be040f004b87ca41be2073b01fdc28a407f61998839dc18a40e76016f033881b0a06bf0c41030082464023208668177c74640d5d0307862081804360a0b05051c80c143a0a0d05000c80c1c11c706bb047140c1e1be201e70282827a4060d01e78c848206a0aef1ac102bb809c2060f088b02824063e0c521b410ec0805bc39421a410604825041102040103908190410c2190504a882414010208010ca0804140a82018f0201c28441a120de10d008142400020d91036186a240806030704804100e1b020ce104f887dc4080619810ed481e22031f1d8105f88063c396201e680c7c76041b02016f0e50825843482088106908100410c209510040808a41002194104808004c0aa2198100c780002060f006901f04026e1a1219b1004d41bde146209a10f3886ca43ba206f68405c6d043b02080b009b86e041f02030700888013c05dd06b3835986ec410e5080f840783ca406bd08e38305871a43c0a07b9070281814340a0a0502eb40fee321203fa80d1c1f8410560204846dc716411b5082f84178068a0b771d8106c082a043502078f00b08658409d2088106908190435421b0104f08798439d2006f03d8864c439820fb10f7c816ec000108db84f4822cc1d3101d38da08760409220891005840fee380a03fa80f5c6e041f0200530198873043232000281fdc0fec0e1601928255c12ac03d201eb0469874e4135219a905e4814e40df20c59015881afc08b20df103918716413d2085901e981e8a11a71b4100a080ac411a6000501d482d0406820ef107a8816a4167207510ffc81afc1ff20df103918716413d207f90714836040c0205ef05fc8182c37220b9102db8770407221af106e08270403a61981073483ec438020f4905e081ba408d205ab033480d8c0bc20ee907e08100437f108d380a08360411a604f901248712436b21f11009c81afc13920df1071481c8c38b209e903cc818ee0cce0b210200812840c5207888469c050411a61ac901a8802440b3206bf0091c2b241be207230e2c827a40596199901508048c0ccd08d38469818ec11ae08db0471812c41be200a103214238e0df608df80b78728411021aa106f887ca40fb508db8da082d440d7e02b8846bc6d041e1206bf0fcc4234e0d720df105188268411a605d900cc87a643272093901818136413d2085b03d7c1c7c3ef203910d948301211a71b410ec08234c01770b510e5487444017601f28469c6d043b0208d30784812441122033f0ff4808ce0e460e290058808cc0f5d033f819f83e6211a707230e2c8190c0457076f00b78728411021aa103ed40cfe13d207228321c050408a206428467c1dac07a702eb00b7407ae146209a1020281ce404621c31011c86a64153209d9014c872640d7e02b10dcc838a406060b9900cd807ac0c2f071f0fbc80e443ce208048255c12ac0e7202390d4c82a6413b202990e4c81afc0562077b01818066a09571b4100a0812ac000a03a905a080d041de20f5102d4866a4167207510ffc81afc05620ff9030b87de40c8e07f903fb871641be20e2902db86bc40dae0391041080084138203d3044082b0417f20601046780cfc1dd20e6907d88100438021bf907a482f040dd2046902f081e5c1f8103d38ec08310414b20bf904678798414820d210320808a41c8203d306b8865c40ae200410189808aa07a71d81062082f040dd204690e788010403c203d28467c36040f8601d38d3482e24108e03df02b8875c41ac2027100e980d9c399105b78ec0836040f1e1a8105408058432c204e90440834840c821aa10d80827843cc21ce903d8864c439821ef907d8800040b6e0036830bc37c41c520629030b40cfe1b021981019f869a407bd04ab8255837c405620427035f8232e159202b90fcc8272408b208c78f948107e0efe016f0e5082504110206410d5081504026e07da8437c7ca40d5706ab033f819dc0d26086f00b74109e0792030f0213812c20c7705d9035f83a62095706b90255818ea0fc709e103f180fe20c771b410ec080ac41c52063b05a8872a43a22193901a886d641125063b86f8818ec0af705d9049c814e40b32013901818200a0c771b4100a080f9c0c7600d10328869443aa20d8906a880f241da202d1022881b440af5063b80a0836040c7606fb0fbc8012410920647020f8024e13a200910efc86664321202cb0150819040f3e058b05508024a083f014106c08230c049208f90f88837e40f321909054086a040f3e058b020f86a8410d20881069083f8405c21ce1006081ecc3e81041f83338024c026e00c1020f8300211871b4100b78728412c21a4104a0822041a420401032086a8410c21b0102fc879a4100205410457867e413f20f99000b822fe321207e900fc82a040bf61a8103d887be4326108af8181804dc04b207f70e2c81a4a07cf0bc9037c83164117504ab877c812ac3a720bc9037c831641be208bb871481bec063f031f00b78043c12a104ab8da08760409560f0902488224401221f11015881b6e1c520df103f3c18a4115504ab82558176432720599009c81f7e100602b10181c37c4102f1909040b412ae02820d81025586b241e82074101a880ac41be206fb0411c7de40fee0747036b87164333203910c988162c33821b010150822040c820d4105508208a09571b410ec0812ac0f260b510e548744411270df100f987164321208930d7c407ce0fa607fb03d8418ee3a0206fa83c9c37c43e521b4100a081e4c01a206510d28875441da202d1022881b440c76) (ReplayFast.packedGroup 6 0xe7103388183c3f1209050290822041a421c81056080c8409f6198101c281e2205bf0c41016f818020fcf1b410ec08011c092208910329812ac390a07e680cfc68e4367203cf841c80c1a11271b410ec081f843ea20b510e548744407b208930d6240f9e158a0f2901628157c17f203e681f5c6ca43ba206f681f3c35a41135059f8e2c8167c387203d90eec834e41bb20c390f1c837c4083d059f86f8876041b0207e102cf80ce407321cc50e9c83314135219a905e48131413d2085902f380f9c0f3f079f036981d4a0b3f014103f08167c09f208c50dac803143e22070b0fa24167e3682014103f08167c07520b4101a083bc41ea20f4502d486ce40e8a075104f480ac40ff205bb0d78800640da60e290ec080fac0956060902b880c4c07c61cb104f881f0c1a421f21019b82b04148208810320829641c8203ce819bc3604330205e101b1829641dd2088102008790437f2052283e1c360439c21e6103e140f8e120209510f90822041a4203e301c587384066d03138ec08360419c20551028080c4c04521cc906908100413c21e61040c8000433020b8906b0812ca06271d8106c080c4c04e2000106b08067a07d703eb05fc4167e36821d8102cf823bc076f0b510e548744406a201f28477c6d04028207e10477803440ca21a510ea88362410721fd906a883b4405a204510368827a405621de90744838a40c0e03b70fbc8184c0a320a190da282d140c12020902fd83f243b020d6902bb80e44338209c102f583384396209f100f7834843e42032100b980004398204b705608220402d205ae80b9c36043c820801072082204080206410d2c8296402d20b8500048290411c2017282f5c17ac0aa2050102ff8790413c20e410440834840c820951048286cc404521e6905208229a0bff1d8102ff800041bc2083102d98090c11020d2100b4879a40fc505778ec083604172203450ee8817cc0bd605510280815dc33020ac10f3086504148208810690810040c821aa1043086cc404520e4107988000406260de102b7868243a8a0bf082bbc760417120d6102bb800041bc204b301b38139a0aef1e4104f0820041c8208810690810040c821aa104a882414360200810d98808a43cd204e70520864c40aee0a5101228351437e20a4503c486b64370205450453828c4134201210ca2877040f72094500a2879141c8a0389032c839e433a205490322869120bd71d8106c08240405f609510f9087e4411020d210200879043a421c810560872440bd6029b0f2482e2404ee0d61027d82944000204e70534829141f0a0c11012282aa40cd2073e814dc76041b0201ef0cc0871141bc2083102b7839a405360a5103f18311414d204450297417ce19c21cb104f8807bc1a421e6902f9407be3b020d8104f080b8439c21e610000823843302033780f080a5a0be707e101f887c84108a004502f981ea43f0a0d0903f480cda0be71d8102f9817ac00020f8500f0812dc158208810d2c82964069e08e100c2873c417d20bf0825bc36040f9e198103c283ec40e421b850264417ce1b021e410720822040c820b8505208049c330101738cc0805cc0be604b700f74229e1b0209010009813ec33020a6901c2811c40aee06690d0486fc43b0902438e4887984048607e383d48294414d20d850238819a41b51024386c08720406d208810200825443992024302b7417ee35020a8102fd83b043cd21ce903f1834840c8205ff02c2813a4114d061383098015c104207bf02424184e0c26000704e0832140f7f03910442835a40df71dd10429423be0fc208ef00488661413d202b104038666211df1b410ec081f840d660491044881c243472098504f480ac40abe0e290455823bc0a320609037d86c2402de01850e5081efc11020ce1052c80cba11df08ef002b82084090a0391044287744077606ef040f81ca211df06fb0fbc8012411de08c2844dc6ec41135059f83f087a141d0a0439034286a1413d202b1018182a1210170ad9016c864a400de02fb0560865041482088102008190415f20861060083904101506f7837781bdc1d62028502cf812640ab5030781588011a1117088b01834011e1c52089a8385c3a240f66088b84178216c0e0a088b0437c64240d55088b8d0c827a411160863843180d7a10b702b1042d821bc100e19990151c27a40545080f828c805aa100f1909040380b2a02d71bd900b580bba10b70a390437420be02820d8101248712411f21d99071c83c1418a200f906cc820bc10b61bd9034581e643212080e8417c72140a3206090345831e40f3202b1076086424105e013706a081cc411020d210040808a40f121ad90d60420be105e01eb038586a8410d208810690879043a421ce1002380b6c038d085b81588216c00ae04ab03458001c0f3209c10642864241c5207ab01c8822143ef20b910ee88182c1065085b8410812140722088505c8877440c1606ef0419c20cc077507b3871480c1e146209a10183806643d3200850e6c816640272070303ef807a41be202b103d98216c0c121f0501818063c09b208db042b4216e11a60303000381364078208db042d823ce3b821f790e0c830120f6700570c908770438320303026c8236c10b6077f8fbc830120fbf07df002b864841be21dc10e0c81c1c1b921c590fbc81dfa060f014106c080c1c04921c49047c838e41e0a0c51007c837e4003207b30158823ca0f6701e9030582e441be2039104108270400ae00070345812ac0f3206090c84831e40f6606668479c1b4c0e8e06fb03cc87de432120df104778182418f207b30333804dc17421ba106a081cc405ee0881069080204045207890d6c8124a0f671aa10434822041a4219910e9080b8439c207b302bb423be0956073b82f181b5a060f014106c080c1c0e7608ef0451c3d040e8207050efc800641be202b1036981d1c333219090c988201e360202a10440819041a821e4105508201a0da70519002b8208407220b910ee881bbc0da508ef847780ac41be2030304518686211df0df10158823bc0f27))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x549035281c9209ff09c10003813fa03b70a310152879c4091e1aa5055283a82091f0a3105c880a940a921ca50392413fe194a08210ce081294114a0c4105c080704349200c900204149e014a1dc10dc841f9e188206f1076487704110a19210f92801041e4a07248443c06243a8103e783f080f9c0e720f450eec866a40e8a00b900e28221a07cf1d8103f080f9c38720581074286a64130a08b904e28221a07cf07e101f380ce43a720cc5069c82a64179205390312813140df21f39062c87b140fce06b9029380ac409fe016f02474149e0a321bd9002b820841be2039102938076a09ff1ca10440829641c520671027f4123e091e05690345821641be2190903d14123e1c52048e81f3c0f9c033e0fd9079c8222a033f019f04ec872640d65019f80cf837643c72088a80cfc1f84033e1f450fec8222a033f019f045d81f64110d08bb8443817141175019f80628067a07cf07e10f4280f6404721ac5025c86714110f0df104434067e0fc2088b021c8376413b200390fec83f640fb20df100cf41ace1be206b28445c37c40d6608c7065c86a141872088a8359c0a640d65088784438109400720705078280f9a110f1b410443800140b521ff904454221e02820d810443813e404921c490d92823e436b21f11009c83144105e06bf04e4420be0d7202b10417815a41ed20b25071481e24010203210fd0822041a42064106a080b8439c2052100308056c004e00f68417c3a24105d08878da08067c064a0b5104454067e0282019f0d64802441115019f80cf8221c0d7208d70cb48217a110f1b410ec08221c1e1204910448824e43f3208930714819ec10c20bf102b481c2c0c4701e900e94221e110e05d901588188a110f085f044380a8c0b6e03f28151c6d04028200d10328869443aa20ed10168811440da202a30e928001c1382039105c8838a40c1603cf02cf40a8e05460569071480ac4013502a38385807a405621d0101518182c3bd21b9105c8838a432121dc101c88048410420057031586d140c12020901e1817cc0bd508938449821fc387203d90eec80c1e107e1f290405421fe10fe05a9005c8222e0d7e088a843fc21fc0fc203070d6282614034606b9044540c1e07ce1b410ec080c1c09220891049c82714056206bf046b81b8c0f66070b00f4838a403a608b70c8480b8c1f3106e382b481c9a0f6709e903d940c1e109e03068445c0ac407e5089387a28224a0c470d25066c80fce1c5203f30f12810940e0a030681f9c05041b0207e101f982ae41e82074101a8816641d8a1c5100e886614159206230e808222c03f7056900fd4188e044e07b70d80810841102040106a083c840bee088b02b48065c03d2062281f9c6d04028207e101f980ea416820ef107a886ce41672074500e283fe40dc6057f038580a8c0c1607f905c88642411360391000c820841382005700038234c0c12057102f780c4c07c609f103e1803ec066d06e380f481c2c0aff056907b4815fc3451089b844d86bc20aff1d8106c0815fc0ce20e71052c873841f8a08810690819043c820ac101f880c84378a0bf103c48164407620525000086604324a090881f9c1f8407e61ac50492808140dc6016f0e50869041282088102008190410c2080102a08071c03d2070b01e7c15a4013501c783148071a07e71b410ec08196c39521d11031c864e4338a02b900f98642435f202a307b480fcc112e1c28804dc6d04028207e1032d803443aa21fd907b48026a03b7070b02b48076c067206390d1c80f3a03b71b410ec08076c1e12049104488160405ae19e904554076e3b020d8103f08076c156203990e9c82f24098a0f690092867a4113e031a80edc1f8403b61ac50fec838a40a8d065b843981b8a0a8f06e300b7825040a8e065a80edc6d0400ae06d307b486484104204850ee080e44110a06f10ee88210c077606ef040f81c0438f219e900ed82d4410f501db815886d04028201db0328875441f92002904138082210f702c500edc076c0dc5062380a086b2419720351004881c140e16006b82b480ac403f71f29016586c04039e078281f3c78941c4a062501834026e00520671073887e24120a05210d1286f1411020d2103908190415c20ac10190828941f8a06568413c3b041a12082702408089411020641043082544384a0bf1048086824013505b786128202a11371b4100a081f84000a073901d482d0406820ef107a28776436720b39021281d14017201c5041282144113602b10714831040b6e03e702b4800941ed21a2900fd815c40c12006b0311875c419c20bf907948210c0722082100108356413820057000382f0407be0a710234801041ce206710cf0817043f8a0fc5043d81c840c8206690ca481f14378a0bc50ff480f120c47062302bfc39c40afd06238ec08296439c2088106908790402c20ac10f908188a00d71ee10fc08164400d6054f00b0407ee01360ec10e64810043b8a056682dbc07a40c160b9101c88208400ae05b702b4807ec06e505b7834587ca40b6e07f88443c12c4060d085f842f81b8a11371c5904f4816ec0ff1085f81588217a0fcf06bf022c421ee104219c1002b8371211271e85074283314350a00c506f881b8e0562083e83d9c1c2c03d202b10081c38a40205070b82cf81714338a09c500e287b140fb208bb8762837c4060d059f83f08167c07ce03390e9c833141a7219a905e4813140df20c5906f88203c117503e780a081f8407ce04f9046286d64018a1f110f1c87d141be2070a8417c20bc0f6503e780a081f8407ce1ac9055c80d44350a0091061c866140dc6199906f880ac4100d03e7815880f9c1be208930f4283a141e8a0439043d4224e0fc2089303f3826140e8a1fd9044d41f9e0fce1c390eec83764060606c50cf48221a0fcf1b4100a081b8c033e080f03f382d0409560497850c81fda095704ab0e428182407d6062901c88125c104219c104e08029c170202df00ed41f9e3682014103f38034434a21d510ef481fdc390a06290c848183a07d70b9101f54183e1b02) (ReplayFast.packedGroup 6 0xe710cd88728401d607888519c6d0402820a330509c03440ca204b100508284a14671d810519832a40b2a02b90dd8839c401421da1004081284110204010e5082b040842003b0371428ce14760a33004887c44146e09f88519c360407e60a33044c8090c3bf103f380a08360404921c4906fc8272400b200a10040812841102040106a082c8407e50a338519828ba14771b410ec08050407520ef102d4866a437620e710ed0802040642088106908790439c20001074a821c2146f1d810519816043f321bb10738802843b42008380408020c09410a3385198116404871bb10121428ce0aee0a2b0092428be35e209f9040a86654145700a10513c25dc37620a2387388768212ef008106d8822040e420d410e508144400560976850fc26543d4900fb80ca803ea14371e9505e04090e3b020e710ed080204064204a104408348408021e410570873843f22000102a883a5404860900850bc26841d6203330ce4867420b67082902d98708213ef09f705184284e0ad20829028886ec41ce2072106d887682141f1fc9034a4282e188203c10f1087704344200a50d4a82484008202790f8a86794152a1aa48503c310437220b910ee080e44014a0121041086a94136601c08501c33243e92032a84ffc0a540949054f8d528153c014d09fb851887254354a072505c083254092a089500d8427de012a0aa506644241e0c021f150d5280294054a1dc101c880f04004209070053426fe36820f1504df427ce32d200628171c3f8402c202e284f7c6d040e2a1b150d004265e132e093e84f5c2c540f61099f805280a94062a1dc101c886884025203c10ce087454133d09e7815d8018a13c70141049f8340404d6068105d48245433121c4084efc27c4330109db8e0c86ca41a2a1dc101c882214025203c10ce086454133d09d78f208200411020401064486904127e0d0084d5c6e640a2a09aa84e9c688401b2059e84d5c28c4134202310e1886e641a5206e50378879c41d921dc101c882214078219c1005386454135509cf8608801021397014106a0830040a82088102008190419121b010ca0825041a02006f0e20824543d0109c78d0083404022a1b8084e1c268411b209a70d1083054382a00d90ce8426fe3c2a1a0084ddc350411020e1484dbc310437220b910ee080e44014a0821005386a9413670ea50020426be01c6027084d5c246c170109a78dc882e4404ae1dc101c8818541382091b00534268e342a0a15010a4267e134206e500e082e041236099b8e0a8305433a1093f80a081054127d099783208250213270bb10350425ce028202bb003781a8404421e810588825ca131f0f2905fc4262e0032081484c3c3ca4002909838da081a840442097705d887f94105d03cf85d88680204e7008b000d82c0404e603ce84bfc018c12f70967015d425de028206a1011083f9412e707e50e20425be1cca1be484b5c01bc0fc707e306184259e39421a4104a082204080206410d50820040a8203ce84b1c6f44129d095f879482f9212b708810d5086e0212af19e507b28250a12a703910ee84253e06b20470816dc180437220b910ee080e4407ca09c1016d4252e3bca0f5904a3c37940bc9094383248679413ca01e4849fc7b943881093b81e087002126f0ee5037286b92126708810e84424be0ab207708495c2b9406b10927837880b9412471ce503804247e07221b28848dc1804374a0ce502728245e11ca1c008489c0394350208a70d8081084110204010fb28720438420a51041480aa43b49090f851883104372219210485c15241eca00408483c6f44178207650e004240e07421c4080a5c1a4436ca1a91044083484158208c900a5423fe014a1dc1072c40d9e368203670fa0423ee16ca0d00847bc047c33a1085781b281522031f0b810419c77c4008107ab86c087684010203210440834841582005107e08660205b705a10e004156e3dc200008461c75941ac907bf83dc80ee20a5f07e30cc041cfe0c8202a0813bc78140f720564814dc2e440a9103678cb283302015f004105e0802bc3241056f8cc0819843ec101bb80a08360403760ca103b0804243e021981004081f8e11020ac08121c3b0409c219e082d9c1004084208a78d4081c640d01008384408100439420ac102108020a0bff0ea103b8816be3af20a48825bc65a40aed017384b28059203df04010250415de0142006282fdc22ec1d410067852480bc200c70063003380f3c022d061380808660211df1e650e20413ee33421da08307c39940cc902df8d32866c414c904ab81328168206e703910410801020a9f039101524209e134208650e32869c20d7f06bf0020421ee07220547801082f0206370bc1044fc3d24380102d783e082f02038f0391001040cde072219c0807dc26843ba20c650ce88119410ca1ba483e1c6d043b021ca90e888019211a70c4103008648417b203c10469417ae3b820120842fc28c40242085f0ee087e941f4a05ea81f1c39a43801031384d0867240f4a1ba48039c00ec0d020073056c879843fc20d210390865840022015a8469c01043802089b85d2833c40131057f81d28769205c700c1044341ece1d8205b1065841b8e36821f510dac801da10ff1dc102f5c6e440a91005f80a0836040b8a19c504e2807143d8a0ec500318019c079e1aa10550822040c821ca1056080a8400bd03cf8da080f3c3b020c8100278014c000105f38ec087ce40001062b8ec081f84098a0000804dc6a040d01004b805280a943b82039101e0867040095059f84d083694334a19d081f9c6d0407e603cf8d008646409820f8081f9c6d043b021ca90e8881ec205470d210f3441c2e0e4a1aa503528224e0b4a05488019c6a0415020b010140800ca10bf09a10090867043b8203910dc8804a4054a1e710ce886a94334a08bb03804235e190209a50350403de394a002780d287a9202b700c1066041afe3b8219208417c68041282064102a0422ee146209a1036487a840a9206b385528068211170ea500e04067e3b8203910dc880a940f47)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb10199808ea14bf0c4101b880104324204350410877040f7203910052837043832012102b282e4414be056903928298c130706a504c14298e1462054900e487f241ff21a29041a827ea14bf1bb101b78296c149f0a4f0d524296e1b0203d50d14839c405061da10340802040642088106908748415821ce10cc08038411e21b610374809c417820d7102b84039e14620035007387754132a0e710f5287684048a1ca50040815c411021cb10e90832c201cf07250247809140d4a05710d14872c4068600e706584295e1b0200e50414830c438420881020082b0408420a338cc082e240d010a5386208175433aa000701e08295413821e210ee081ee407221a210052818141722092100508294c0082037105194294e14620c41053c86ec405060681022282fe414160549052387a94149f01a50525c39c406f50a47851887f541faa0e788485c28c4188208a5025281f5437aa090a80bfc6bc43e52017e84f9c39c410e102b38e4a81c641ff100878f14864240ff1017f8ec08360402fe009b0d808232411020d210f208058415821ce100008021c33021b510dd88178401c10a3f85ea8129202ff1ee1014886a043a82017f03404248e0e4a0ba504c1c7f2434510a3381ea872543baa0a328493c6f04143d00cb85d283c9434520a2f82b880d0c336200e700a44287e188206010f4a833c40e4a00a5015287704072203c10ce08290e3802005f8fac811c2135f03430cd8826bc0101007780a087e2400b20fe504774023e050606810f40800ec011e0081044087284158200768515c05041ce20a2b04384023e02820d810f808768436c207610cd0811843302008f0e20405ee1baa19d081a3c2b04328208810200830c4180203468453c6c0408420881020083504384203468489c05041a82054104408190418621b0104a0820a43d020b110e20428ce146206010e92808040baa19d5050c80864140209d50519837c412261a55074c8272405721f99022c83fe4172a04b10dcc8700407820a5504e0877040f720391037880554172205490d3c8795401320a450f2c80754102a1f290d408090c3ef207008121c7604034e008b0340800040542078102d9c1904154207b08489c6d0414620141030081c64122605d900688194413b20fd903ec8700432d20a5504e0816cc0f720391012183f22122719690da0828c402820601048981ce416820341059c802e4038a1c01052a827040f72039100aa82e440a921e55004c829143cb21af1045386a043602017b0d704244e36820601048987b443daa0c81002f8290c39320139079c8287c38010a43852180f0414aa1dc103dc81bc402aa0a2f014c81664143d0a2f8517825dc0b6202af00658287c148a1f05079280262148706010e00832e40aaa0a4304bb816c4124d005f82e283b14372a097702d88017a143f0a3101e0827043b820391076a80294172205490f2a8287a01970a2f07c082c840196098280a1c03940b6509138da0828c43b02060100508244c3a2206d5011c864e4097219c50e148700414aa09c103dc80e4402aa0b9102a48795401321e5902ca80394114e1a8100a14244e36820a3100a0836040c02091304918171404921c490e4c804e41e7200590e00828fc01010913851881804353209390048822e4138a04550e0082954138207b901c880554172205490f2a80264148a1e590489827e212471b4105188180412460cb9014c816641d8a02270e0086c04147f09c1044080e441a820b910d00869e40a9109238517825dc0b62005f0491828fc148602b3054c827cc35a90a438f9c827cc15a902b3830080acc38010a3f829c827cc0d31092383008249c380203c10ee081bc4055e09228493c26840c020649016a8735419aa04d5046a8156405e2092704a24248e13420601032487004078202b30ee0803543eaa1f05037880b940ab20922802fc26840c02064907aa81d5436aa0b5501aa8017c1e4a039506b2815641cb209278ee08249a05671b41051880f0414aa09c10642877040f72039104428755402aa0b9106aa8152434f21e550d00802641a820a450f2c822040e921aa10d8081ec40d021e8102a280acc1a8a1f4904f980852145f0a31030086e540aaa1955009282554380209f3052a82704332a07b901c88090e02aa0b91051bc152403df1e550f2c8026212ef014104bb87c043b421e6501d08710412e71ca104a0822040c820c3102a080d1e005609828519c28c41caa0655023c828cc097208b9005c83f6434aa19690050837c4068d0a1382ac80bc214670601051983be414261f790cb480124172a1c0101e0877040de2070102ac803aa14270a1304b9428ae122a08e084b9c25cc1be20a2a8509c6d041426014084b9c3d4414750a2b8da0805041b020a2b01248712436b21f1104e482c9400b200a10040836c41102072106a0814443402002b0ff2808821457060105158700414aa09c103dc80e4404aa1c55062a875940dc609730113828a43fe2042100f780d0a12e71b410ec0825cc146e1ca90e88870a405720e09005080d0c09420401059081ec212e71b410ec0805040922089103848160433f204550fcc86c2437620e710050866c4068600810190812841b6208810690810040e4219910e908728415821ce1021081444029208710340825cc10aa19890798428de3b02014106c0828dc08b2069506ca86ec41ce20343004080c84094208810690810043c820ac10e70801540a4200510fc8800041d2a05510480876c413e219810c9283f04178a091507d880f12146f00a101a341b8e13420f2506b287e541f2a079481a3c6ec4068d04b78040812841b620881020081c841a821ca10560810840a22002b04b940d1e36820e710ed080d1a145719c504e283b14372a0a2b05ca428ce1be20a3302e286714138a01c50f6281f641d8a0b95025b80e5214670a3104d081804380203c104e087704072200a503788774414661f7900d082a941a921ea50ce883c943b2a00eb80a0865a4109209c9056483fe40962069506ca871043762) (ReplayFast.packedGroup 6 0x1b0101d18235c040d024f80a0836043942024f0350870840a2204010390810841b6206810f808768436c20761009f4093e36820141012781c4438821b81059082a84080206410e1080a84044201310340405de02820d8101a98027c3b421e8103408698408c20176853fc05041b0200c70cc086ad414fe1c4104b08348436620229021d429fe18421ea90f408033c1902009e853dc16c43e010a7787b880bc403aa0a048517c268433a20a53855a8047a0d670a31076a81bc40d6609948539c1c040cb21fd502a441afe0d4a0358818dc2684063606008171c31040c2a02e3035f4224e14620b91015281c94354a1e55044940c6e056a0f55023240b8e18820c650e8a80e44344219c1018a82e04396a072481c5c0e2c3301025f82cf8068214cf0a31004a82654366a0cb4850dc31043aaa01450ee081ee432420635025a80104143607248061c310408d200c30fa4805140f7206350ca28222e11161aa48061c3104116a00c90d5280704066e02a484b5c0aa412d6082904c08708401860a668039c01cc04be02e284b5c039412d60a568533c295c07170fb10f40425ae12d6082880d5c2e443ce2070100d0802a403550a1381588078c3d010393867c835a4357206d902e8839c4056204230ed040f5e14920945005a80f5a064f07b90f024241e032a04648211c0504010204a1044081004394204210211423be0282016f0ed087c0403e208ee84c1c7cd411c1090b81e0827043c421dc101c8868841e6a0b9104908242a14b70e7103c440ace0de202ae8043c1ee4146909af839a86cd416690a6f809080702004f03b106b0834c214bf026907e0429ae1b0201610560866043c0201010fa0407de376201f680a5c052c1b0101f780a0836041e820741056480ac432d20e7100fb4039e3b020d810da48138213bf099106804032e321208c0851dc17ac324109ff819a827fa031f0c4106e0818843b821a210c9082884031d0857842b828c2149f05590e9a4263e15821980842bc2294094a07d5042b40f2e158203ca81b7c219433a10a6384d086484086a08210ee081ee4072206f103028095418aa1dd107508759407121d790e9a867441a6a02f084ffc28c4114a09ff03ea815220477023b053180dbc3e52098e81b7c3104158a01890d7882fe406de0a4e81d3c1804014a02a50ee080e4417b203c1001080264178205c101d340dbe324208210ee080e441daa00a5037882e4406de0a3b006581c9214770a3101ea868a4147609df0073815c414d6054884c7c263c02fe0a5f0013829ba14c70c41049182e44072208210527408ee18820a79011d86754000e03c104e087704072200a505c88298c12470a3107d287e940a910a6385188292c3d4a0a6302a48282c17f1023b84c7808ec35e2018900bf408ee0476092304d78021c1be202b280d5c19640a9109af81ea868a4135e0a4b0f5280a940722002100d582f0212470df10491872541ff20719051883e943f4a05490dc8877041b820a5a8491c28c412460fa50fd28152437221e0505c887b243b8207b901c8822141b82012101f2809541382053504c14248e14621c5904918241c0a92032701c9826bc345109078c9a8241a072703930620408ee14620c4101228298c0476093506f88284c38b2038b04918152407271b9105c88770407220dc1005380e4a124701350483c02841ff1038b8518826bc3452032707d28152214270a31030083e940a921b910f0282e443b8207b901c883704024205650302823a413820a1307a480f8c07150a1386208180417821c710638811a41425023b811d872541ff200a106f88009c120d01ab823482fe20477023b00d58021e38b2008680d5c37c41882060101b780e2c17821e350e38831c408d21aa5005280a943b820391061a838d4128a03c10ce08284e14921c0101c1811c415ca0a13024a408ee1b8200210ee080e44372202a5011d40e2e1b021d7106b8815c407160cb10440808a436020081069081a043e021e6100d540ace0e4a00a5031a80a943b8207b901c8868d41cb203c1051a80084338209838620818043aca036f04c181d6438e20c7101c1811c438021a2904728277c1aca057084c1c180417821d7107a4835c4380205710de880e2c11021b01004087a043b420d45011a8168214df0c410dd88032c0e4a00a50ee086484149f004101b8828ea13bf0d810cd880d0c010208810e9082b0413be02708065c3104048a00cb0020864843b8200a505274009e07aa1c350dd8828ec06de037100138298c14dd09af8eb8835c4135e0570852dc0dbc14b50a6f81b7829ba149701a50dd88292a120f090704c180acc010f008704918299a010f0c41053c826dc010e023b851881c94354a0a630f8a8152214cf1bb105334298e394a0a6284c1c15a413060923011d4260e18820a7904db8260c010f02a501c88021c014d090786208180414be0a790483815a4136e0983005280a943b82039101e080084014e0007018d4260e146207250d5287c54130605488483c28c4120e000701e0827043b820391005282e4414e60a530d5287c540a921bb10517429ce0e4a0a5381ea8725434520a5307fc4241e188206010dd880dbc120e0a2f001381c94014a02a50ee080e4407820021018d8029a120f093b0483829cc004f0a5b0010839c40722037b01528009a14e70a31062081804136e072502a480294054a1f150ee080e440a9e03c1001080c6e38e21bd1018d424ee1462060101ea80c9c0a921f150d528153c014a004b0de8877040fa2093a8483c28c418820a6f04db815243e2a1aa502a78029438e21dc10483830d409290a6f85188296c1b8200210ee080e4437220c350f3881524092a0bf90535c15640cb20ea0852fc248c14bd0a67805f80e44054a0a4e8491c3104000e03c10f1087704344200a504908010406e20a3b02b48248a14bf0a5f011d828ea145f06a505174298e0ae206a502d8828be345202450e52828ba04770a3104d0815a4017e039105c880a9436521dd1039286a9413060549064a807241ff2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3910d1080294172209210d5281c94156f054905d282ace3e2a00408557c27bc17510aab8ec081404002606750dc4872c433c20aa7874a8000211a70c410c90820cc11a503cf849882942048f1ef1024d410ee08760c4083dfc16940b7206590d5283ae40f7e0634821dc6e4417221dc101c88029410421aa50392869d4174a0040822fc02a40d4a0b59039286914014a1dc1053a4081e36820c81011081a8404ea071100324120e36821d8103f0812440e120ea90e3a86a641c4a0985045c827143daa19f9063a8120c3f3200770103872140282045f024d81d840d0204210200812840875045f822f8091c3e0100778e4a87ed2040f0207000380f043b8200a50fda81c943762049b003b8078e088e1f00803bc7bc43cca1b09041a8115202bf1e6501d88062a040f0141010381a0436020421015082204080206410e4080ed439420ac1023a8128415421c4100af87ed43e02030102d8821d43612007707c04041e0d4a0548823bc6a94014e0ea5005f4057e02820d81003a87ed40cc219810734879940fc204550fc283ed4148a0a8104fc8057c072202a50392820d43de21b0880afc31040c02082107bc80084338209c10e0083d240fa2089b05e080e0c0081010f84d08774418ca046f8ce880c2e19ca05c902324034e3b8201288103c081c3d0200d300a080c2c08de0d808069c050411621c410e5082204120a00d28103c0504360208810e5080c2a151f0a31039a81694036209138f3c8152201a70d81072486984121104fb84d0879c43ba20c65012f8167c33a207b50672401de148a0a810125827e20fc71bb503928055e177204878ee08029204970d7102ac8076c072208e90074800840ee20bc10524811a40fce05fe812fc268404be059f05da86e920047033702384120e1b02048300118092c090e04628125c16c40602044706c08092c34c201570cc0804240d021b010464822041a4219910fb287204076a1ca10d08814841d6a07e30ed2801da02af0ac1021fc22043602043e8125c05041b02005903b0819840d021b010464822041a420ac102908092a004701410e208728434820881020082414360200810ca081a041b0200230d308055a00470d81002c86d840497198107248242208bf0d810e428117c1b0204630125869840045048380a087a04360208810e508120c3881043b8ed08178408c504838dd88120a00ef0d81003b866843b6a198100848184401120a810528401de028207e1002c801dc0ec206610fc28772214af1b410ec08050403ee1ca90e8881b5406a202b1052b8094408761e8102108100409421bb1027d8118a08770d810dd88118c34c2045a852bc295c04d607b0852bc050414ae1c410e5082204354207b0852bc050416220181023083604088e0a57002c876840b6207b1021d86a8417120385044087204050109bf8223826fc11620eb502358119c0d0202210d80823240afe0881069087d9439420ac10d4882a6a137f09bf00698244c151e1e810d8082324084208810690810043eca1ca1056086a4438420a9a8547c2a3c08d606810103820a4360203a5044087d943b4900d38da0805040b6a0031007282a3c08d60467034086804360208c90544822041a421f65018487284158205210d488142438820a9b023087e22151f0b890dd88062a137f09bf05c482a3c028200d3011082a1c021d0a8f807282a3c02be047702d88041a137f1b4100a0811ac08ce068103508088436020031044086804394209a50e20407de03ee0a9680b1c6d04013e07110dc04081e368208290d448081a07471b410ec0805041b021bb1023180e8c02c6024b0f2486984110209bf00f1876843c820ae10e9081a0406420db10098866240ec20d21039080b8439c20511041486a24340208e106da80d8c052e04e1074a828243962000082bfc6d041d6a08b1023581a0410521b010d4482204040e1f6502bf407fe150e047700ff42a8e02820d81009881d84021202210cc08144434c2072106d88016208ef0ac10ca08220408020c310d808690408ed01ff80a08360403fe022106188144408d608810390872841b620aa30e20407fe3682014100ff87ad40262046b023380f3c0d4101ff8da08050438821ca104a0822040c820c3102a0807fa05ff02ff0f4086c041192042104408348408021f650e5082b0435221c21025082a3c1537014106c082a6c105202a905d883f943b4a1c41010382a8e021207610cc08668400b10a9b8da0805040b6a19b50d0087cd41526047381d081a42152f0a9707f281cfc0d42002b0640830040a820467004f810040c820472839fc30c43842046b04408100439420ac1021080d2a152f0141054b81cfc38821ca104a0822040c820c3102a082a6c153f002b011042a6e3682002b00ffc1a84176201fe839fc3ad40e7e02210458811aa0e7f073f06408027c087d07e387d880aa4105207e3023541cfe3682006f04da8798432821fe1023583484080207210414879a4180201b5015482ec43b4a073e854bc0504152e006f056086504110204010d808690406160b00854bc05043d021b0102108220408020d410fb28728438421c41054b83ad4105202a905d88769411620206854bc6d0401a600cf0f5a80f3a15270eb50e2042a3e36820141015887a0401a600cf0d80822041a821ca1075a87104151709a500ff42a1e028201810588811840d42024f0235411be3482046e8541c2e243ec107e380a08360402620109041481f8c3301010f8e208043c1861015f80a08360408761c4104b0869041a42040100c8865043822015e821dc050403020461014580162049f0d81061881444110207210560836c433021b61002c4057e02be00588103c6d040d021b010440835043902073f8d0082c5414a1095b851882684354a00a5031a80a943b8207b901c886e44025203b9035a800840a9219d105e0805cc1d7108d78da081a8411ae071104ad8728211af1b4100a081a84044208d703888710437020131055081cfc0d01017780bb83204040e088101274081e1862) (ReplayFast.packedGroup 6 0x1be10210867843f12090903f882f84101a000d0f404101e1ce204070ed04292e3682014101d483bc414950b4b8f9486ec4098e0b4306f882d1e09060aff00f142d0e1be2045b81d08116a167f0ca503bc800843fea0cc903fa82f0216770d210028412ce3b020d81022b81a04360208810f2082b043a1200010259866020a5f06810499814bc36010b37851881804354a00a5031a80a943b8207b901c886e4414ea0e3506fa80f041fea00210ce081d2417820f4903fa86fd438021bd104b18679404f2054905ac81a9434890b338620878d408d21aa50524802943b820e348597c2c3c13290b2b824a81c92120f0a310e5287f540bea0bf481cbc1804014a02a5002587704072207c101e080e5a11170c4100108188407221a210152828841115054f8620878d438e2054e8585c310416160391005b83a943bca1aa5031a80c540f721a21057a87454120d0b0b815280fd418ca1aa5058581192164f0001019dc20c40f6103db862080f6c072202a5039287a54396a0bc1019d811c207b70c4100108670417821bc10238402ce188200b301ed80e44054a0893039287a54178204b5031081ee434421df505108652408e10b2386208043c08de03910d5283a94016d049b81e08126c14a90b1f86208185418ca1d150ee080e4434421b910c90837d4338203150d5281c941d4a0b1b855b8253a0747068102358119c013e099380158264a14bf0675052f417ce14621aa5039282adc064e0a9f07ea817d2153f0a310fea81252126706810fb0824cc36010aff84d0818040fc20c450cfa80d5c15fe09f500fa87bd409720ef5054f8091c11a90a9b862081c94014a1dc10c9081bd41772004106f2877c40691049b8ee081ee402421af504a742b8e14620c4106e0812d400421dc103dc80e4437221921057a80a9418ca1aa503928119415c605490f2a8010416171a7500ca42a7e153e0b0b024d81d641535049b862080504093607610370879940d0205550d80820d4110207250f2080584014a02a50ee080e443242002105e0875c411ea0d71002082b5418220e010fc0817ca161705d5054dc126c3cca0a9b02aa42a7e07aa0a9f02aa42bfe15fe05d5058580e8a06c71aa5055981c9207470c41030080b3c07460119017a80d8c048e0f75024d879940eea083500abc1c9402ae034881d1c28c4134207e101d182c5e38621b750e7a8001c14aa024703dc82dd404aa1d3481d1c0e8c162e000701e0827043c421dc101c886884014a0b91049086a940e4a0ab705598091c09361e65069842ace15660c40858bc1f84048e1d75024d82c4e0fc21e6502ba82a6e106a0725005287704346a0e59046142ace1566048e81d1c050409360761003a879940d02046b0d8082324084208810690810043eca1ca10d48812840afe1c9501ea81a543852022101d180bfa0aff07e10d62815d401ea057f010242c2e1342060103f081d5409ea024701aa82c2c07aa0a9f0dca42c2e09361e650dca820d40e4a08ff06b242bfe1342060103f082bfc0eaa0cf50ce2813d41616049b0ec08310402820761037081a04360208810f2080584048e1e6501aa86e54106a072500528770432420e5906b2875c411ea0d71002080e5418220e0101488000216171c95057782e5215ff0aff03f080b3c16161ac500a081f8409360761003a879940d02046b02ba86c0411920421007a822041a420401010287d9439421a910250815fe0442057f054d42c2e392a03d5057782a7c0d29036383f087dd407aa0362857fc31040c0207e1057f8246402321f75023886704072202a503928091c1eea083501b1c2a7c0ee90aff85188268415fe1c310dba80d8c048e0b7481b1c2bec106a0a9f04aa40ace380203c10ee080aca153f1bb100af42bee0e4a08ff01ba42bfe028209a106c081f8415fe02cf0123875d415f60725005287c943b820885009483b24153e049b0eca81d840cc219d1034086604360208c904408348415c21ce1027080d8a075f0d7501d742bee0fc2083502ba8799409350a9f824d82a7c02810aff857f8126a12c706010cba8258a15af0f250e5282b5a09371bb1024d4091e0b620246857fc05043b2a0761034086c0411920881069082b8439c21ef1027082bbc15fd0b0f851882c3c18810aff84d0836043cca06610cc0839a415e60aff04d982bec0e4909b385188310413660b0b0698872941e4a05490587c2a943e2a037301dd42c2e14620ab70352820840a9203910583c2a94077509b386208180437220b910ee080e441b82012104108270438020b03069881f44174a09b3023842c0e18820f2503b2801043c6a0bc0857fc2684354a0afb805287c943b820885009483b2406c619d0857bc1f4416b21bb481b1c37440342097501b142bce1462060106ca81a54106a07250052877041cb21bb905dc80f04380207d103b286ed402b21f1900ba42bbe0d720a568575c6a9415cf0ab7039242a7e0ec20075023582a7a15c705a500ca40c9e14620c410020812543e2a056501938152215bf059f06724235e005608d6854fc1f84358a0a9f0102411be134200a5018a87704344201290e8a811ba15b709a10dc8823643b821a21030a8036408dd02cf80a08150408ce064103b080b3a15670f25055942ade14620c41035282ada15af0ab302a4411de14620c410300811dc13d2049f02a4879540d4a00410752878d408e20bc10569c1f0406b10acf816b811c215970315056586884382a1d1506724127e188206010d5281c940b4a1f15002087a54396a0bc102388127a159709a1005280c543b821a2100948745433a20c15067240d5e02820ac10ca08220408021b010d2080d5c0d01047786208267c08ed0ac784d086e4411b21dc10d108185401b2099b067242b0e3682014106c08180438821ca104b08690411020d21020086a8412a21b010f34879d432821e8103408660435a20fb10222824c412020e690ed283e043ae21c010cda869c414d207a8851fc39d4147d0abf86328043c382a0ce4855dc28c4188203c104e0878843b82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3150ee081ee407221a2103c6837d4025203c107fa828d4194a00210dc6867043a2a0bc101cb8243c188206010cba82c8c071a0f49005b82b2c01921e29018982e343fe90313832480792121f09a103008700437a219e5048780c4c128619d08189c7234062605a084a1c258c351a0acb04a142c7e0c020b1f01bd865d41646038d058540dee06f60b1b007d86f44090d085f8db4824ca0bd705490238817ac37210487824381a9410be19a50275811c4110a1d8d01ac4121e1462054904b9c6e4411b21dc10d1081bc40c2a0972807dc180401f61c010d3a80f04090e1aa4813bc28c40a920277024a42a0e3b020d810f2082b043a1200010cc0872c41b1a0a82858dc28c40c020725005280a94062a1dc101c886884372206f505dc837d4078219c10e8a8152438021bd1023880d64351a0b1b0232816341bc90b1b8d46866341319037b84d08674406f6012900c68774401b21bd10ee081ee407221a2100528048435ea0821046c86a9416360724858fc26843e1a0b2301bd8723437a202db058f8119205b704d701898168405b603e5051a80de43b8207b901c886484191a063501b18134c35490b2386208180432ea0b230d868239417820021031080e44344202a5051086a941d4a0470826fc79c43ba204de85a3c1f84330a1f450d62826140e8a04c50fec837c4168e08a785e080cee1b8200210ee080e440252033a85a3c75c4168d0973806c8097a168f0a31062081f84082e01a50f8a83a9434ea0b470094806343ba200d90ee081ee407221a21005283c340c2a1e8d0e2a8208411b2072502a480914156e1a790e52815d43aea19010f94826840c0209730f868229c361a030a8453c03ec0e1a1c8d0453425ce0c020973062286c340e1a00fb05fa876541cd20ef904eb425ce3b02014106c0818040fc204650672808d4032a1975073482fd41df20e89028a8081412e603a301a386604356a0109076c8139c14fe1c41020083f9410020e8d03468000417c208d7029842d1e0c021f2905a3865d41cd2026f0eca8072c0b3e0a31067281854322a1d150ee08221434421b91061a864841d92031502a481c94394a0ab70595c2a7c0e0101cb851881f84188a07b50d46875d4320201cb02a486e443c0a1dc103dc802940aca0b2a80e5c69e406760391054682fd41df209d7039287c94062a08850d108072a13af024506c08275c09ce0401021086504146508d785e2824140a420881069083504062e0d11046b42c9e3b020b21040082c9a06771e71026fc319404bd09d786c08275c13de04de84ebc6d043b0209cb0d0080a341a0209d704c88000408020831059083e0204df09a10ce887234114e04d701898168405b603e5051a80de43b8207b901c886484191a063502478134e0e4a0ab703864135e146206150e8a8770434421b91064680c540a9207250352872940e1908a78518826840fc2010f023782b6c08ca0391039281524322a03790352879e4110a012b02d0815d41a2a0d450ce4837243d0208a7010242d1e146209a1030081f8401f6048d0d8682d1c09ae0725010282b1c0a921fd50f3c8288c33a20c15067286454110a0ec903804288e382a0ce50446818543b82008c807dc26840c021c0101bd80f0413821f0d0ee080e441e1a00fa826bc1f841e920063070642d1e062a0b470d108745206f70a3103008700407820a5504e0877040f7203910052871541722048f008781c94020e070c820bc6a9400b700a50f9280c543b8208850d10804a403970ec90e8a8097e1342059f012f833940e020f950ce842d1e0c021b0d056f4292e14961aa50052818d4054a1f250ee081ee4072208850dc8838d4025203c101dc83fd4028a0b0d0186828d400420d1505e086ec43682014103f082d1c07520b4101a083bc41ea205a90cd481d140ea21ff9011d42d1e168e01cb002d40cae13420601032487d2419921d0d019542d1e072e1c5906f886d0402820b470127c03440ca21a510ec48362417920d5101e48093a168f014106c082d1c049208f90dac87c44082e1da106a280204094208810200835041642037b036c42d1e168e06f9026b86794144608590086806a21447042305114135e0c021bd10f14870041e920749026b806a2168f1b410ec0805041b020b4703a08343406a20091011382bbc080f1b01015082b241102064104f4835043c821c810550866640002083103d8829441f020331020342d1e02820601050986f4438021a6900c580944168d0a13805b839a408b7045b025d406be0a1a0de48127c1804049e1de900d786f4438021a6905098351409a60d6880d7c760433ca00b702a2839a4035e00010137835140b4202350ed08128408020b21019d4093e13d21e29025886794016e08290c86839a407de046b011a8093a06f71b4105188134c33ca0545013c8152434f21a010dc082a243e6a037a8227c00ac089d056f80a08360439420ac10e84815bc3881005b83f0866143e8a0985026287f641be20141030081f8415fe008102508220408021ca1021087a040d02005b01288308403160c0d0486869a4021a1c01044fc783433c9005b830081f840976005b07348227c1c190aff8ed087c0403e20afe80e5c1f8438b203970cc287d14358a0985026287f640142020506f88072c0ba20c0d0da0828c413420e710306876840102088106a0809fc340219d10d3c80ccc169f041902a4409fe36820a3104d0830641d620dd503068680434f2054904f283ae203970e71051887604134207e10ed080204064204a104408348408020d410f2082b8439421ce1029086f840b121f9100008072c341a19d101998283404fe0bc5033486794041a0b4f0e06814043fd20be0813fc6d04146207e102dc81cd40a920c0d0d3c830843402040d013f4072e02821c4105a781404039601ba8525c069414950b4f8cf081384396209008203c66d434010a4b8da08050414961bb1020382d3c169600d10ea88037e1ce200de85a7c05041b0207e1012486c9411f20d990ed080c8409420d210200873840a42) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36f00f242c8e0c02197503e0802dc06921de506f240dbe146209a103008700415c61bd1001a87c54140a19e50106809e41b9a0a4901b7813dc1b9219d10f50871941645036f81e68068209af0a3104d0818040c920c450d86870041cd21bd10238829a43b9a04d70f8a8679413ca0f650106807941b9204f701b74135e09ae09a101f7813bc09e607e304d087c340d9a0d71047b806240a5f1a8102978360211ef01c9040a406be0fc219850fa286b14130a0745026287f64035e0416856fc28c4134206010e0082b8c039a19e5056f8373411ed01af808f80c4c05ae0ae28189c18043e2a03130dda81f043399031384d0818041c9a19d1018981f04035e03488189c1804380219cd01a483794039a0ade808fc18040fc20c450d86870041cd200870f8a80b6c1bca011f0cf287834181a0313072681b340ba204b306b8806241c1903138ce682732023f0a3106e68047c1d4205cd036640b6e134201cd056f816e433a20e4d016d42aee07820abb0ee081a94025700a503924021e146209a103248021c0e4a00a5031a80a943e4a1dc103dc80e44110a1b91053a82b340dea0bb906fa81334371a0d1502a482d64339a09cd06f2869d4039a0adf0ce887b3410ca0f9505fa8372416521a4503ea81cd41d990087851881a94106a05490dc8878143b8207b9037887a3438aa0bf5000f81b320f470a3101f2828d43b8207b90dc8818d40f4504d78de88135c0bd60725031a8021c025505eb851881a94359a05ea8095c28c4134200a5031a87c94072e1dc103dc8221413d21b910586834540a920b59027b86744381a02db84328372209af09a10d3a86a940c6a1f2503dc82214099a0a35076482b7c0fc719d1043283e540e010ae385188180415c607250052818d4054a1f250ee081ee4072208850dc8838d4128a1a35056680b34016a03c107fa87334199a04cd051a83294371a0ec902a4870040fc207e3020b828c4134206490de880e5c09ae19e50d3a80b6c331a01790ce887fd40256031300f24135e14620c410324822d409ae0a49051780b6c331a01790f8c82dc4164705f505fa8759415f50a2f851782b7e025608cd00664135e0c92010d0fa6807920fc70b59028680b6a0adf19790ce842b8e14620c4104d0818040fc206a5041a8152415761b910f0282e4408761c010ee081ee407220e69079a802941e9a06f103a687064369a012105a683c3407ca1e8d01a686a9417ea0ea5045a82b8c03920205000f867441ba201a1035882ed40b410a5386c08294c3792008102508220408020ac102b78108433020ed90340409ee3d020473013d8232214a70d8106b080d5c33010ae382388029c14d208950e2c82b8c13d20a53009582cfe1ba20dc88529c268433a21c0d07808372215c704ef01f7813cc15c601c9025842b8e0d7e0df1057141afe03920ff881f7c072408b10ae384d082b8c33a21d4d01f7835143d021b010464822041a42056f0d4881afc09560a52835fc19240d7e0d4d059f825d40392047302a68653215c71a0d009580c4c15c606bf04a687fd215c709a102b78220436021e8106a280fbc176a0ea082b7c05041b021ca10560871043302010902b740c4e029a096e816bc26840c0202d70d8686744341a031280cfc28c41b82019f001040c4e146206010189803ee0e4a00a501528770407221b91037a82ee4004219c102a482f041e9207c101a486ed41bca0b5902738779408e104e783f0866143e8a1ac504c281d14098a1fd9070680814031205768189c28c41882014103f081a94106a05490dc8810ec3b820947005283704024208950d5282f041d4a0f49023883834330a1f4503a2813143fb21d7500c486ec41ce21a810f948111c0d021bc90d8087bc4022502d78518831040fc21e4d016b8251c331a0e4d02a486e443b8200a5009086a940e4a0ea5044a811c4082f01c901024251e14620601016d87704014a0dc1039282f040d4a07c104a38152205af0a310300869d408761aa502a480294054a06a50cc68770407220bb9001080b5c3769090f8518826840c0207e1058f866143e8a1ac504c281d14098a1fd906f88243c082e031302378139c01f6197503268339408ca05c90ce882b8c3d620bc103e08251c0a9206a503f14251e3c0a1ec9021d81ee4110a1a4d05268251a01f700fb026b82b7a09cf0a31030a874543b821a210dc880c540f4502db851886e440dea0bb902a4837940d4a098c826bc2684351a04d7016d8674208df01290ee8803643b8203910d1080294104208d9057540c4e0fc205750189803ec1cd2046f0eca8139c322a0885042680814382a04ea8273c1f84109a02050e0a83394188a07b50eba8640409ce0b230f924139e0e4a0245013b869e43e521b410744813ac110a024d0e2682f043ae20bf5077c8139c09c604010d0082c8410020b270315867c4054d046f8518826840fc2046f016d867440252018d006c877040f721a2100528715411b2072502a4872940e1a084d067281454040902db8e4680b6c08c9046f8518826840fc2061506268645409ae1dc103dc8221408de0adb0094828d41a2a072502a48674402561e790e4681684109a19c906e48081206270a3104d0818040fc2197501898185418ca19150e8a87704072208850d1086e4402520021076480c540a920bc1039287f543cf21b0d024682134040a0a230ce8830540e0103138189828c41342060103f08151c354a07250d3a82134040a0943060a83394374a1b0d022683684178202770010879e407221b2906e44250e134206010ce8804a43b820dc1078682f04032a1b0d02324151e0c0202a5023780e44361a05468189c1f84071a0ce50e0a8213404090417862083a94082d06bf85188192403ca004d0fc687704110a1b9106fa83e340a9206bf023842b2e0722048e85a3c6d0413de1a0101468340214970a4b058f82d1a121f1f150d5280c5434421d15048742c8e110a04ea8487c7c54354a00a50f9287704110a012907648097a163f0a31058f800d43e2a1aa50052818d4054a) (ReplayFast.packedGroup 6 0x5c103348088c03de05490121c16e40e5a1f2d04d087c340b9209338cdc837220447022302b78096412661a81054083c94048600990d3c83cb20adf09a1021f83ec43d021b010464822041a42005107e0808d4027e072d0eca815ba04470d8101d78088c33020ac10440825441201022387d88088c3d01043f86c0866041582043f00634009e0c020b2d0fe086cb2075f02590d408088c0d0103a78518826840c0205a50eb2815243caa03a700b2865d41cd20b2d0fe081b8c08e2032d0534810dc32f219d10eca80ebc004e052f017c40ebe1b02093300638660413e201010e96424ce39f20ec1012c414be004e1cf9012c866c40a5d002786c08031c33020027022b824ca074f0a310324829c407be03a7025f817043cb2017900ea834b41b921f950413814b4075d000b8092821640562000a8287c26840b72192d0cbc8143a05b70601005982f0407b60e69047a865c43a1a074901f980b6c024a0859049680ac43f92054e816dc0b6c0562045a81f9c28c40656012d06e6832d20a9f042301a14295e065609f7065a40e4e05b603928525c310414f20c1101588292a011f09a10ce481ac403410b338d52818d4054a07b901c883fd4338203830cf242d1e02820b470557827bc11120d010f168710214970c4103008292c0eb21e350e38811a418e20b330d5280294054a1dc101c881e34128a03c10ce087004011e0df10f9481b6414ae07e10cd482f24098a06f902a780e0c13d21bb100928216400170423073887f243b410a5780a0836040c020a5702a780e0c08e20e2d053482b9414ee000b0162805fc07e6003387a08343400661df881f9c0b6c0e521bb1057fc111c15fd0a5783f08243201c70e7502524023e0fc2008f01c18243214ef0a7705184023e0fc2090d0ec0818040a9e04710e2c82b94141e008f00c4818b4345a01a9036c87f34357202c503948085407660e7101788156400021da10e3c828b4045a00810cd88038c1411008f8da0876041ad2008f019287d4419521b59052b80ae2011f090f00d48023c385a06d905fc80fcc03ee0ac90ca6806be084601438dd882bfa07e7009102834023e14620a7700a08023c118a1f1104e4837e407e60bb100a14023e02fe035b0283807dc102a1bb100474141e36821d81024883aa40a0d017f8da08050407520b4101a083bc40b52075100bf4243e34520695009282c9408aa0aee8525c292c121e01af016b8222c141f0a0f00e481a52141f0c2d05074222e3f921a29001480494164a0df10f948310411160ea50d5280294054a1dc101c880f04004202768445c31041342060103248222c13d2049b051782f041b8204b50010818843b8207b901c886884186a1921071a825141bea0145018680a94144203630d5281c9408e20495045a80d6415ca197505238280a0937060101e08126c3b820dc1009082b3a1117088b00e082f0402421d710ee080f040fc5027785e0828be3ae207e38518831040fc61aa5039287c541d4a1a75045a81e8c02f60a2f013b869e43cf201d70fe4870a203af060100eb83d2438020e690fe48050413420d310738816c414a602510d0680b9c05f209e904db8029c01b601c101c880484328a042d0d948774407ea1dc103dc82ca433a21d4d071a82514146a1c650255829240be502e78da081534184202e70f40868041192040d069086a4408e501d78fe4834c4332a0e7102d88069c03ae03cb017c839a4105a0a53061081034029501d784d0827a4014e03910d9487744165201b100168075a145f0601024781d9407221c010dbc8670412c503cb84d0818040c921c0103e0811c4024219450ee081ee41c6a014501868280e0e920a03016d41f8e188206010052818d4054a03970ee081ee4072209e9071a837d4028a030d0ce08258c380200b707a4803240e92032b016d405ee3f920a2883d1c7f2408a902db8fe487f3205af07e10fe4815d2035f07e1023782aec035e06a5041a8138c033e0bc10eb880b5c330a1f450d62826140e8a04c50fec875d40b6202db03d18105a05b709a103f087c54354a06350f9281ee4110a03b9068a837c405b61c5902e880284181a0205020c8279406660eb100bd83ae205af0601016b87c54354a0635015281ee407220ff50266867040fc603cb0de88779438021b0d051740f2e146219e5023880834359a0fcd03e6828ba0fc7060103f18255e12ae1b0d0e0040b5e0c0202d702f5c2b8c38021bd102f540b6e0c021f150d52802940c6a1f250ee081ee4110a0acd07fa81334146a0ec9068a80b6c17ea1b0d03f181434079502db830081f841e921c01020b80f2c05b60ade80cfc0084033e03910f8a80a94354903cb830081f843ae207a3023c87c54354a00a5031a877040f720acd037a82ee408120ff500a28379407960e0d07a4870041cd2027b06068783413ca19e4813dc1f84121a0601013c867943a1a1e4504ba839c414a6054d0610809ea079709a1030083be4034e0bf50d3486c340f8205e5072686744341a044701e582b0c33421ef10de441e8e0c0202d703d187004010e0ae28271c0134371a1dc101c886e44324202a5055b86a92145f093b04f4828bc09ef060103248700415c61bd10f8a86a940c6a02a50f9281ee40722088507fa80c3415ea0a350ce08345433ca0471013c8225409ee0d4d0ea681682145f06010cba83d2405ae094b8f8a86a94014a02a50f9287704072208850de681bd4177200b707648252c1c9a03cd05e681c0207970d810cc08099c079507e38620818041646197507a480b5c09cf1f150d52802940c6a02a50ee081ee407220e3500a280c340e9204e7005b803243c52032b00e48005206df05e107e042c8e0c0207e10e0082b8c3e2a1aa5031a80a940f72039107fa86e34082e095781cb86f4412ad01af8300819240e4a00a5031a80a943e4a1dc103dc80e44110a078d071a82514346a0acd037a82ee41bea0c8d07fa81334146a00210dc6867041d920d1505e0875c4035e04d781cb8716409ae0b230e0082b8c37a21f150cf2827941eca)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bb10da0831040a0600810190812841b6208810690810040e420d41017087384164204210d9081a04088a1a8106fc816bc0db209c7029b80e4410420041006381ba4050d0a6f805f80e44172202a50d9486a9414de072484a7c6ec41be21b410ec08140c010203210250836c411020d21020081c841a821e4104548748405c21ce1029082c8408421b21034087a04088a1a8106fc816bc138e094f0592827ec13d20799051583a540c1a0001018b8680439620f8106da86b0214570a2b0cf080cc40aa20b2684fdc28c4017e040f01c8810b4054a01ad0d9486a940e4a0107851d8041a129f1fc904a7416be18f207e706b8815641d4201db01c8823a401d200210178816bc1781094f84e38253c0f3209e9005f80e4417220dad021680a94035a1b290d52827ec0e49094f8ec08253c1d2a060d000080c5c396207690116814c2129f0a2b041687e22138f1b410557827bc10da09c68013c009c0bff00bf01c882e441b5a042d0152806b436521aa50392829bc13f5056f8698814ca14df0a31062081694112605490020879e4324201b10ee0834b414dd09fb84ca828ee14620035064a80ccc036219b905d2820d4156e0a3b04fd4009e14620c410e2c827a41c5a00270d5281c940ade0a6785d281a9400820821059fc0e441722051b8587815221487198106b086f2206ff06010ca480dfa0adf056f0495c24ac1486051b050d802bc14620c41030082cfc3d2a1e55005980f6c17821d0d06e0812d43b8207b90dc8872b400da0549053382a943c8900af862083c941ae200ae828dc1d6414620c41053182cfc396a1e55028d877043722192102a482a94077603910010835643382049e8531c31041e4a0559053180102167f0a31062080104324204350ee081ee41daa056504ca800d40929051b8756804840a350023809280ac43f9204c68521c28c40b4a0a430f2a8008c0a920d2d0dc88781411b21dc103dc868840de21c190fd6803641342001f0ce8866e4167d0a4385188310400821921021a82084090a09210ee081ee4072208850d1081bc41b82012102b28181435ea0b910247835543c420549054f83f54148605ff05e04290e148606008495c31040c02092b04a78031c00821921021a824843b8207b90d108370402421af50f1082f0414870f4905698290a12570c4104d0818040c92092b0e5a87a541f7203d700bf811c4024219450ee081ee41c6a0945005a81ad41492077100b283dc436e2197505b840f5e13420601032482f0401660dc10cba877041c6a03d68495c28c418820649002086484086a04850ee081ee4110a06f106e083ab402420e0502b2818143d1a1af50d02835541492092b05e0835c41e92049507ea8241c003e0b708495c18040eb20513053b824ac08e1056f86f88145c0ade03af0597c1d64165e0b0684a7c1804129e0893001180e443f8206ad00b24253e188200410c90810d43b8207b90f568048435ea094e8011c3104396a0023044942cbe18820a7105978169400be050f00208224c072204be8287c28c4134219210410812143b8203910442870641f5a0f0d05c881eb43ba205490056879e40a1e0dc90196817243e59005f8518831040c020f5906968017c00821921021a8208412421dc103dc80e4434421c190d0287154375a0b910247878840a921c010f3c824cc1b921a710413814b200bf0a3104d083c943caa089302a480e4437221e050fb482eb407be1dc103dc8706438aa09330d38814b40cf2082706e4424ce1342064906ba8209c0c8a0dc88597c28c4188209a1032482cbc0a260ead0efa83564075a1dc103dc80e44110a1921071a86ee43b5a0dad02d6866b4135a004103a48265414ce1e5505528325412650b2f851883104134206490597872d43caa04bf023880e440242194505c8806b436521dc103dc815241c6a0145018680254154a0c9503a4824ce115a1ab10f868672412650b2f86208010432421dc1076a82cba160f0c41030082c1c00821921021a877040f721ead07568048435ea094f0289811c406b2197500b24253e0c0201650cba87d64129d0b078620872d43caa0b07044980e440d5a19c1002f80592160f0a3100bf811c4024219c10ee080e4437220b0680bfc18043f82051300b286ab434420aac81d7c28c418820a1b01d7810fe17820dc100108770407221b910c90801043caa0b07858381522075f0c410300875c43d2a00410c90810d4090a09210ee081ee4110a1a21015683b5402420b4d0d7a835543c4207490569811c40cd20a570d5c806a4165e1f590e00869a4056203af0280810fc19f103af81d7810fc1f621e8104648348400a2036e81d7c6ec4075d0ad3856981802004f0c410300802940c6a02a50f92877040f720391044286e440f1a192105ec838d4128a1a35072c86ee40dea0bb90094802d4191a03c10204872b4028a06b50266877d43b72030d057a8008433820ec9068a8010406e2045b0056837c4004e00b305e080f6c32e21d0d03a480fcc02fd0027837481d64004e05130238812fc086e0a7100bfc0b1402fe052e8013c0e4c0a2e002702b7c3d4402ff19a90158805fa004f1d81029780e9e195203510d7c80ac4074e02c5001380f7c097e1a690334815ba08b70a3104d081804174a1df102388116c018e1f59050f8700411a60af700f7815240b4a05b904458674412b60173065680b5c0b9201a08445c209c1c9a0dc8816bc268433a2095b04b287ae41ba209b8857bc28c4134207490796800d415ee0b59065a87934139a19d10256837241baa19c904568059208b7060106f282a6c0a26194904e682f0432ea0e4d0005c23d40d99052f8056837c40a1a051f030081d240a2e052f005982f0407b608f50e8680fcc3572000b02a7c16c41459052f80a0836040a2604710534800cc3762000a8063c02cc3eb203da81c9c180432e2043700f782f0408e21fc101214002e05b606e903ac8002c072502438518815240b4a024281c9c0ac404460513025f829c407250223851881804074e00270e00812fc34d2) (ReplayFast.packedGroup 6 0x881020082b0409420a428555c6c04119204210208822041a42040103908790439c204a1040882aac37910637831b818cc3b020d810cb680ac4145e0a030258825a418620d110e10811ac11020d210200879041582052105908108437020f81024d87a0214070a5304f482e440722062e8517c186c3bd1049b85c4820c43302000107248698402221d848319c18cc0c4f061b030340aae32d2061380138122a0a7f04ff029f40a0e05061e808149c36041202029303094186e0c3601e90155835b412d606b907448189c39220d2102b6821d20c4f0d690313822041c2a087484b5c12c432d2048b0cb640aae0ad202ab0258865b407aa00290cb4825aa07ef1c9502584186e0bde0d69030d815a407ee1c950cb640fde0962196901fb409de3e920d450c9840b5e12da09c384e18114a02e719a905e48177a112700a504908224a12b70a6901cf4222e0bca19548257c790415821d090257402fe184200be8005c02a40a91008f83248023c356108938eea8224a0ba70c410300805b4360a0bc08499c28c4188207250d528127c12650a6f82ac829ba11a704df04b980f5c11a5050f86208208411d200e900108356436f219c10fb48143c0ba60c41053c811a40015050f830080e7c08e2197507a48143c329104af8ec0831041b02060104e6826343be207d106228010438020c1107348000433020b8902574234e0676039106ac8670411a50af7808a81a4211a70a3106208248c0a5e0a4b050fc1c94093e0afe8545c6d040d420a8b0110414be1dca005a81d5c292c07550437824f8152208271d210114822041a421b0104b0879840825048b85258122a053700270f364224e11261aa484edc39b413b5002785258009a13c71aa1059082a8411020401032087284132202a104f14242e146209c1048580e440cda1a6d014d4163e0382058e8413c7704369a0a6c81cdc0e6c008100df86728037c374909338d3a82bfa01bf09a1030081934351a00de826fc2e44124604de8287c11a4178103178f3880c5a00bf06150e8a8770434421b910c9080c5415d50b07855d8001a09f70d61027d40ebe396a03588483c0e441b5a02a500bfc26543549085f85c48217a07af1921041087704072203d68295c001c07820abb0ee080294354a01a5029540f5e0de20615018bc774404bd0a2b83d18158a090707a302414224e188208930d3a8010206e7005b01b981c92050f09f10d60416be07220b910491429be1ae21f94827dc39c437910b3b846482cec1f8109fb80a0827ec39e10373862083c9406e604fa84a7c66443a420f3106584298e1ae20a630057427ee3b2219e081bbc67440a0f0c1907584226e04da09da857fc01043caa05488229c294c13b70c4104cf8276c157e1aa5039280e44104219c1005382e041d4a096f8e5a8010206ff0e4d05ac86744093205488529c294c1461083385c0878a410650a538c9a804d40a910abf8ee883194157d05fb8e3687102157f09a104cd82afc374a0b290758819e41b4219d084cdc266c1341090380a087c043b421e6504814037e33a21c8d0e004296e3f920a64816fc0b7c14b5035b8507803aa075700270f948122a15370ba5039282a6c01490927849383102091702b102868122a06df0d810d808232411020d2105608014433020fb101b741c2e0e160a308005c2b4c178102078ff880d0c1451035386f880d4c040e06808245c05041b02048b00058264e09f208c501248712436b209c902798016401020db1044081c841a82051106f88264c06a5000b8da0805043762000b01d482d0406820ef107a8866a40ea206bf011d4002e1be2000a854dc77041535026381d88098a121f0371002042bbe1b6a1f0905044002e3682014106c08002c15de0a0f0487803440ca20d510258800a4105202830618814443d020881039082b041b621da10f80869840755090f848780d6c031f015f00f1402fe1f6204ba8577c28c413420601023782aec15de00bf00c78103c072202a50f3886a940e4a0835035282adc0a921921004a82a943b821d55009080704170207d10e00839a43f821d0d05e08791435721d710162835a401be0d950738817ec14a604ef8d068674201bf01c900fb42bbe36820a3106208050415361dc1005281bc4369a0ead009086a940e4a01a505d2820d40d4a0041021a82084090a07b901c8822143f5a1a4d05c881eb418da054906f280254192a0aa50577803443aa204b100e48037a15df0aef02778072413420d9507388111c37920c4506b087bc406fe05fb0ce8805d4011e096f07ac8179206ff0d8101bf865341cd204528577c2bbc15920afe854dc2a6c1881000b8620874e4179206f9022c80fbc0016089b0392802943b820a9b8c9082f6415360040844dc3104174a00410c9087704014a089b0d524002e12ee090e844dc0694098d0a9b851882684174a1df1039282a6c014a1dc10ddc81bd417720c8d06f2827340cf2089b00bc805d211370099044d8002a09171b410ec0832441e12049107548160401221f110fcc8072409161a2d02834122e091607f107388768406ee032e8013c6d043b020027064883c240b0200910f8880ac437621f290286811b41be2044704c7827ec13d20f9904a786c240fce0a6e84c7c11540f46015f0f80429be1882046f055d820d40e4a00a5031a80a943e4a1dc103dc80e44110a1b9103c68648417b20e35037a82ee4191a04090e56805140d6a1df50edc8008433820a6e84a7c3104129e046f055d8263c0e4a00a5031a80a943e4a1dc103dc80e44110a1b9103c68648417b20e35037a82ee4191a04090e56805140d6a1df50edc8008433820ec90537c345408b6004084c7c31041b020ba50020864843b820ead009080dfc1cd204570340839c436021bc9044083584131d094f822a81e8c068502438052818d43e4a1dc103dc8221437221bb9037a82ee402520c8d0266876e415ea0ec9068a8116c015a02428013c05041b020027027c8231404921c490d92823e407021b59062880ac43e52094f06f8829bc13d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a1030081a3c003219f5016a873543dea0a470dc8878143b8207b90090838140c0a066302ea80b9a13ef0ad503474291e1342060103478307405aa0b9d0e6a8335409aa081d01ce828ea047f04ed0f0c801741a3a0b990fb686b540d0619f5000c808fa0a0f0c4104d081804136e089b80b686c14160a011d0f0e8141411da0d050cfa800640426039103bc803a4063607250d528226c372208d90ee0868840de21c19006c8007c33a20dd102834226e11361f9d0518814cc0d0204450523827da11370a310352827de0a9209f70eb640c6e014a1f250ee08221437220129068a80f1a136f09b7030c80c6c33d909b784d08272c01af00ed010e83db401ad09cb8518826840c02031b07aa83e740eaa079d050e80e5433ea0a4f02f98183e0e4a00a50ee082ee413561b9504c680d2416b21df102a4810640c1d05f382f980b8e372a09ab8fe48063a104f0c41021a8333400821e29045a86e720be70a31041a81a94174a035502a4810640c1e05f3041342aae1ce20aaa8307c3104014a06350ee081ee4324202cd0666801043c5209e503074209e354a0827055b81214110a0c6d07324293e18821b910f0282e443b8207b901c880294369a0121012a82084069a07250d528198c0baa0a4f01aa826ac174a00410732878a4116a1b9d02f9c39c41a8a0aab0f40426ae372a1fc901a1c111c06850663862082e04396a0a06818dc26840c02031b0547c307405aa0b9d0e6a87bd419aa04d5040e80e74003a0ad50cfa8006414761b910f02877040f7200a50702818140e4a02e702ea865c4140d02e7862083dc4148e0fb90502428ee147602a1032082a8405ce05d50547828c4014a06350ee081ee4128a0ccd07b880bc4148a01d503d8815240a8a041905364209e0e4a08270d5240b9e05ce0391015282a3e0e4a1aa5041382a3a05cf08330547c14cc0aa90a3b862081a043d020a3b0052818d4054a1dc103dc80e4432420945066686704151e01c105c0878a400821bc10d2483dc2151f0a3102ea83dc405e201d502a48106414da1d9d0676428ee02820d81039286a94147605d504b780e44365203f506ce82a3c0b3a082702aa81e543f92199d00af87c04133a008101908067411020d2107f087d940b121e9d0ed283a740d3a1a9d054e80a74393a0c9d024e82274013a1f1d078e81c74363a0b1d018e8747408c21a6104604209e146206a5055b8152432420419004a8209a12df0c410410803a4156e0f71052380bc41f7205590193428ee18820a3b01c882084338201c105c0878a412dd0a3b8216806b436520a31051d82e241162054900c581a943f920554818dc1a3c343202590cfa800641387064f001340d2e39420ac101a541a3e188206010cfa818bc123201190eac80c640032068e8555c2aac148509e3815880c0413c5066b84cb832e4350a0c39014c828e40b3207050762866640d1509978158819dc0cfe069304cb8030e36820a810d4081ec433e209bb0cda87c2401861ae1006083f8408920881020086c043482016f03404130e146209a10e0c834541b721dc1044286884372201290f92801e40a9207250fea8130c0e01062f804b818ba132f09ef02a08265c003502b38300813b43c320d1d0159418be0c9e062f011b80e440cd50473828e811cc133e191d048e80214023a1e1d0476825b41385099f84d08267c1c3a061d0d0e82bb4143a021d04f4825b40635099f84cf827a41eda06c505cc82a1409b2001d04b680b9a018719610274834840c821c1d0e7487694079d099f84d081804133e0c1d0e6a8107435da0cd5040e8007401da096d0061426ee36821a0104dd821d2133f0a3104d08267c03321e990ff68349409b20fed04b6818bc07221b290136806c2133f099f04b680bb43eda0f6d0ef68198c00ad099f84cf826ac0be5091b82fa81fb437d905f38518831040be60a8505f680fb412361dec8233c0d2c08cd04738620818041232011906f6817b43c321cd9070c81864343219ed04f4839b41a3201210239867020cc7192104108770407221c1905c88198a133f0a310620827b403da1eed077681bb435da0aed036280bb413d20e6d04cf873b212370e6d04cf809b40a2a0abf0d52818cc072219c104e08029c1702091b062681ee400da0994818dc39b40636061506328770407221b910ce08294c03821e2901714278e3682014102c986e041f0209e304efc20c41262065f049f8277c1162034b0e208272c08421a0102008264411f509df8da081a0408ce04210d0081004022a09de82c7c25140c0a1dc103dc80484086a0a5502c74030e1cda026d028a818cc19da0f29006180b8c374a09b700ca80e4407e909e3856086504110204010644830043482093f05a34164e3542059304f140b9e1cda02e682f9c17cc1eda0e6d044d417ce046e099b02b94270e138604ed04d5c2e643eda09e90736809b4135509c384e1823b41eda09e9011b8266c0be509c387368270c0a0a09e90eb680f2c1e5205d281e5c3704004204738ee080e4437220a53055f4270e138609e90173c09b405ce0477826f80cec07ae052f04b980e440e4a1aa506ac86de43382047682f9c23b401da1f6d07b6827a40ae500db83f083ca4121909b7862082084338201c105c0878a4008202e30e5a86e940e4a0195031a81ee415e902e78794833e20ae705730323418de3682063700a04075e188206010cba83884075e04708087c28c4134202a503b6879c43ba20c65018b8043c0e4a19d10dd280064176a0d290fea86db417990acf83f080fdc0e721b3903a2802e4038a07f905b6865a41ff209e90e4a809b433ea0ace81fbc0fdc02de07e383f08276410721fd907ec81f643bd2196d0cb4867d4096209e9013682b3e0c9e064681fbc1f8402de1fd90cb6865a407ed049b879480db210670c41041086704106601c08517c3ca43ad90abf8d9482afa0c671b35039a807041d62091f0ce040e6e0fa21df101cd4245e0c021ba5067281634122d063780688194434a21d51076880b440c6d0a4386c086c040842) (ReplayFast.packedGroup 6 0x237034180e44054a035d0f3883194062e1aa480bbc0ac402ed010f8792823d43f29059f808680a3a062f0a3104d080c5c1e52059f0087833943e1a0f95069482a941569028f8f14811a433c904cf87948261c0c5e0cf88395c05041b0202490e24823e43b3203810f888726402720c5106cc837c40e561c850c9487ca4099e0059003f4133e03d204cf05b18184a099f04cf0015832041a82009f044087a040582028f046041cae0e5601e90cfa81c6c022504cf8267827220227002b008982722051f1fe905b18234a0e5719f502b981cac051e0d4106008220408021aa1061880b04360208010dc083e040442020f013a823041601020f810787602051f028f020083ba4384206a10da0809fc36820f110eae821c20e5709c901368044e1ada0b6300134133e16c6047682b9c7164321200a103cc815cc1391072f83978721412ba0df10f948057432ba04ce8397c6d043b02072f0e2c8044c03d2072b00ae8657412ba0df10fb683fb401de09ef001586b9413d20f6d0045835743762026e8045c6d043b021a8100458045c150207b10e6080cc4000209bb0f7087c2400e5026f877c8006405620c4102a186c04082208810390815741022026f0d32835c416d609010f2e814dc07220821001080f7c17821a6902348243c02e10b6b837482f040042039100fbc14dc3cb90aef857786d0202270df1008942a4e152601408089c7ed402ba095d008dc657401de073f06c08171c35ca09e907b6817bc0586006f008d4171e028205c705458088437020eb5008986a820697034b034042d7e02520ec90367405ce08b20173042c41cbe3eda195d0da0876040e5e0b5f0d16825741fda0b6700fb86b9216cf0b5303914006e1e52001b04d342d8e1e5206d885afc257402ba0b5787f6837c405620b5700d982d6c1eda05730d7280284147d0b5b8c84802fc0c7e026b015b415ce046e06ef02b942d5e03d201b3001586b9402160f6d0c8482d2a16a70f290f2e42d2e0562044b0353409fe08161a008519c7ca41502011707c04269e1e520019010a4006e0036008b008b80adc19f109d3846c8274c134d08ff879281c9411fe1f948223c7ca4088d01cb83048699204df0a7b07b64297e1f620501052f404fe027e05d102258132a027f1cf9022e83db214f706c702e88108c36020a7b0ed082204027d08d78da082c54336a0fb4829fc38b410ba1b19029f414ee06420d210170873840a750a7f8038816c406020cc101b38158203ef071900fb404fe3de20d61009f4285e1882072505258285a068f08850642424be1ae2092e81d1c22e4138a000684ebc28c40e4a03630185c7f5417990a93811082a2c1525026386c0876843e0209030cd08098a06670515072e83392031f05d100c7426be1cba08a6850bc7a5400810857842b86e44172208d90ee080e4434421c190da680d3401b20a170732826ba10af0a3103248152410ae07d5079a832943b82039104a2802d436520f71019982dc20f5707ab038c81a9a0f57071902234132e09961da0814bc6d043b020d810f248140400261cb1000083a54324a05f1014b81eac022a018104704019e3b0207e102178134c147e0a0f0fe481e8c14b609550caa8697414ba057502aa81dd4372a1f9d04b6827a405f2047b02a186c04054208810320879041fc20161055080adc03d219f500338156e332a1a81054081ec401821cc102ad87d0200cf0649000c8009c094705d505008001c07820a5504e0832143b8207b901c8822140de206050d0282e443ba2037b01dd83554003e0b7102518019a09a707e1032e8021c135709ab02ba4021e010e0a3f0507809b414b504878136877b2010f0b0b004382c6e13561a5c8585c26ac14b9037b8cfa814da010f0087004181a9c141e1fc9052d8255432aa055503ba86e543f3a096d04e18250e1e521fcc8043c021c0a8f09ab0caa4021e010e0a2b84d582552010f00870dec828ac134605468515c6d043b0204910754828aa0a8f04bb02838288e3f9200190cca4141e0d4e044b0283412ee141e04bb012e8005412ee1fcc8043c021c3a32051904b68296c0d4e00810250836c41102040103908350439420421028881a043d021fb5047681abc0722021d04db815bc089d09b780768084a010f008704e5c26ac3f39008781718021c13960e2503ba87f2405060977005f826dc38b909cb84e582b6c096e0a23052d8270e33ea09c28225c05041b02008102508220408021ca1056081084089606808511c1a9c09420401021087a04017e0a3b07b6412de141e06a702508100408421e81005f83e6405f204b70ca642b6e0216061e8227c113c0d29056f84bb86b920977081504fc825dc332909cb845c815543f92028304bb8695401da00bf04e54021e13fe00870241c26ac0aa909ff862081804123201190eac80c6402420f8d062e87704110a1b9104ff4021e09fe03910d948021c0c3f0a0f051f4021e0d72008704858001c0c3e0ac384d580be2147f044703534242e0782090b0ee0809641e6a0a3f010a4021e010e0007048582b0a010f00870f40830841f620483025d815bc14b5008782998115414ca056f8309811740a860aab02b742b0e332a053302a140dfe146209a1075880dfc1651061f8ff48187c34720ade830fc187c06720ade830fc187c04f7066b02834187e15be087b842e831040c02016d0d82823b433ea087b030f4041e020e0a30856fc37c40ce606970f9c83ce43762014b8293819ce37b20219014283ca40ce60ced03174149e0d2e0cb9025c822e401720fd90293817ce12da00ec8293c0ac4148f00ed06b6811b40cd60ad505238149a169f0a3105c8879c436520701059483ac43e320b4e8307c25b433ea0724851dc6864143a001d012c8006433ea064f03094149e1342060103478006433ea0c1d016a82e7439aa1ef5066a81354103a039d03928149c14750a4f8518826840c020f5507ce81d540f3a0cf501ca867d4149e060e81e5c26840c0203cb07aa81d540f3a0cf501ca867d4149e05f281e5c27dc148f))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5a803dc2e4436521dd1037780dfc14b5052785b18270c12b90a4385218149c15be07988521c2b7c10b1052782678149c13860f6c8267c0a14099d01438e2c827a402860a4302f3801ec33320f9903cc80064050f0997012c401ee046e0b6302af8234e041e076a8521c290c11a6007b00ae4290e00f6095c8469c234c08460a4302fdc17ec32b9007b8cfa80eaa148706c70d808232408220881069081c843c820fe100b08738400a208110521801ec004f00270fda4160e0b0601a0803dc1dbc0116002706ae879740a6e0391001082aac34ca0d7105e080f7c0dd204690538869a406de07968521c6d043b0219f503048290c112207090cfc86c2400f60287006e87bc4065e0ce104a7401ee35020a810760801ea148701cb0253839c4148508d387b6867d411a50143850c80864000e03c104e0832143b820391044281bc417221dd104df81e1c0136014307cc81bbc0a9706cf03358096201370503025081bbc080206cf02108026c1bf109d784eb86a920f0f09a103c3806a202871b410ec08050c08270413044881c24077606ef036781c0413f21c7902a581ecc3611078781dd81bbc0f0d014383b78022c028605c780fb8357202870abb0033426fe02820d8104e88089c360206ef044081b3c0e0201610efc871e40f1d004b84f780ada0e0f0a5f05214041e0bc601068143c6f240bc202868021c27bc05850b07850c82c1a11270a19000380f0413821e210ee080e44344208928143c74841582028700214278e3e5200ef04f78278a0bc70b9102f18281a020f0c41008381c1c054a004b01c880e6c0f4507078d5281c94156e07a28083c6484086a09210ee081ee4344200a50e0c815943f5a1e210d5281c94000e010703d141cbe0e5e1d25050c80864000e051d05008080407820a5504e0878843b8207b901c886884014a06f10e0c87d74349a0b910ee8824843e52014106c081c1c04921c490ecc80e043e221c99009c831441b3200590250836c4080207210590810840a220df101a9801fc139201e90343c2574004706ef02b5c6a940d9e070104ebc22ec13ad07078da0876040e0e04910754816040122056a8383c05041b02070707a081d040532059907ae81084080204a106f88027c1592020780ae8294c15760363010341c1e1be20707054c814e432ba09230d5282aec376201a5001141c1e0ede01e9038381a1c077e09bf01578050c0e570f6d04f480f1a02870abb01b18270c068709e90e7c80d0c05f109bf8dcc86b941576036306ca8640400cd068785188268403321e99026c81a1c137e0e988383c028c08f6044b04f780acc0116070700a18222e3cba1ae5029b835720e0f0a3104d087a640eba07070dae86ec43e02018f06228222a0e5f0a3104d0811b40e5e072b0f948171c02261c3105ae86a641532029906f88163c03d204cb0051811ec13de008b0d6a80064056201ae8043c126c0ef504cb81df86e640336066b011f4163e0ed60b9902c78177c0335058f82c78132c0aee008702cb8172c09b61ad505228173c123504cb8dcc819ac04da023e82e3c28c4134201990f4c824e40a72059906f88171a0b9f044502358173a0b8f073f00778171c1d3204cb0549c136404da068682e3c00ac0b8d04cb8dd880ac4084604ca8089c05041b020113054983d040e82009106f882c04013e1b01015082b241102064104f483504154219990161807a433ea0237046942a4e1be20a9302ed8158c0ede05fb822c809b40bf504338f208390408660881032086c041482038a82b1c07a41d1205fb0cfa8158c05620a4b050bc261c13d20373833581d6a00b71f0904dd4292e14620c4106c08180407560a4b02398653409be0973002d80f5c06e603910d5281c9400820a17055b8365436f219c104e080694396a1e5504d78075c08e205490c8081ba438020669023c869a4150e1981033a800fc0ece0d21046480d2c1102034e801fc00fc03020b3a8543c050415821941044081004120a1b010d2087a040d0208b10e208118416220bc482b1c7fa4011609a70469c234c075505fb822c867d403520f29023b80eaa15271b410549807a409820c8102ed868041a82073106008150411020d2102008190414b21b010cb0808a4328209410cfa876041882014106c08119c156203990da4873140ea6001901d58292c00b603d701b980104354a0725049680694048a0ba50c80827ec358205fb00924176e3b02058102ed42a4e36821d810549812441d52058102b142a4e05620141026d81d7c11021ca10549870840a2204010390810841b621e810340822c4388204610dd8876820bbf0087026d8165c0e7e05ce8043c01bc158219410440810041802075e8089c19741be2011300f48280c010e192902ef82a1c02e604c7849181c4c012e026d0ca642a1e028204db03af8220439420ac100b982a8e0b2e05cf0e10811ac080204210f4082a8c150e1c4082efc248c04da00970fcc8177c1f31008780b980ac433ea09d304918103c010d09d384e98248a02e7092301368025c02e50a0380a0836041e820741044c80244013e0b01056486c0405420a0304408190433320d410f2082a84056d01138cfa8281c022606f9026387fa402e609db0137c179c004d04c7842c81a0c072202a50d5280694376202b102634044e0226026f05648276c004e0237879486ae204df05db0137808dc3fd2047b074480ac4022e03ab05ad8141c0037008b000d42d6e00320b5b004582052022f0453008b408de046e194d04ed828ea046f0237034180e44054a035d0f3883194354a02b100a580c5c07560019040a8020c0995026f8c9483a2404de0453008b801ce0e36194c808bc7fa4130e08d28137c0eac130e062f051d809fe0e26020f84d383be41e52008b010a428ee0cd60a3a8095c1c4c08f609ee82edc6d040bb61d808089c027c376201128503c310437220a07012b87704396a012a804fc05041b020f4103a0802441602042101508027c080206410640870841542016303504044e36821d8102ed805da0e37) (ReplayFast.packedGroup 6 0x3310d00869e43e120db50502824bc145a1cb10193416fe18820601002081eec0b7e00c7023887f0402c907bf8ec0831041342064900d580e4407ba1ddd041083de411d20779007481ab400420d590dbc8670416f21f6904e082eb41596005b03df817541402000705aa805bc394209610d208250411020d2102008190412a20b850114865040a8202b705b8821fc008203710000873040f620a45073c8156406aa055103e78240210ff1b4106208360414f20c11059380cc434021a790f84836d4140a0e7902ac80d540f9e032785048129c070d094f80d08253c354907bf8da0831040c56039f00b787284348209410440810040c82095105c2865040a8207bf05e0835c432e21bf5002081c04182206f1076482c9c3b820885019886e443e4a1a01030786a9434f20ab7019341efe0dd204690ebc82404034207cf03f380d52073f0a310620818040fee039f01ef82f0432ea046902bc875e40b560041028f81efc03420f590378807bc10fd039f862081d641e92197101cf80104166e0ae70569418ae188206010315811dc166603df05e0829dc32ea0469057282bc40b560041028f807bc04861aa5049981c2c09860d2d0f02837240f721fad0cdc42cce3b020c41030083d2432e21c0101cf8010437a20ad3060882b9c00020b33041882c3a0c570c4104d0818040c921b5505aa837740bba0b710d58805bc14ee062b0d20865c408020041060882c9a159709a103008307405aa1cd5002d8273a14ef0a31062083dc405e20bc1053b8291403aa046907dc869240f620725023881514014a051303df821fa161f054503d84273e3b020c41031581ec4148a083107b88000432e209ce80d5c06ac1461062b8ec08151439821f49000081d6406e20a768191c1924102a1a550e2e83a6433ba0b95036b80e44371a09c10003807940e3d09f784ee80e5413ee025881bbc007c06ed097b84bd81fec0acf067703498030c05271b41054086a040f620f810e6080cc413761f090cda800ac110209510d80864c43df20fb101e780a4c39d20ce10320813a40acd002b8ec0879041fc20161001580002132f001907948265c00b7013b04004265e042a196900b7819fc0d261ca104b08690411020d21020086c0432c204490ca0876041b0200c104cb8016c3dc2010100008660439820fb103d8807743261005b85408221e368207b1044380cc400b50aff854086a0414d60fb10c9840bce1b020e7101794004e188206dd0d6e801020caf0c4103f080ac432d2016f042480814394209610d2083024128208810690810040e4206410d508696414b20951004086584100204490ca0870240a820657070681a4c121a00c107948004c0e4a1aa5057f80c8c3dc20ec10315875d418220f25002082c3c15960820857fc6d0438f21f090380868040de204790cf8877040f620aff0fc0830440c550323844380c8c3f02062a8009c02943e4a1dc1044286e4402520ec903f081c040b061c790eba83b040026026700ad4195e003206d701c8820840cae1aa5005287c943b8208850dc882d7a0caf07e1048682b9c0aea06568573c11bc0fe606f1076487704110a1b910f9282b9a15d709a103f08019c08de0a5b010281bbc15d61dc10378810aa14b701c900bb423fe0ab20f25047f8296c0e490913851883ac416520c9504894130e14620db9026186884154a007900d040c2e0ede00ef04f7422ee1176030a847bc31040c0208e50e5a87b72071f05c50762865a40fad097f84bf80f2432d202b100e486ec4071d097f84bf823dc12ce0e250cb4807240e5d08f78eac865a411ee072e84b3c05041b02096704f383b741e8207410cb4809ca13cf09e70782813cc0575097f83f0866143e8a098504bf8383200bf0abb02378017c01bd002b806081d0a0b5f05af000340aee32d2072e84e1c270c05761ca10d208250411020401032086a8410020541001580ada0b5f05af04e040ebe075e0724848bc1bc43ce20ec90ee080e44110a03c10ce086454122e0470853dc07a40c6d018f822c81dba0b3f1a7502cf428de14620c41008687674146e00408385c10ec0e150113851883ac43a5201a08105c082c02dd07078363823241a420e71002881c1a15ff0a31062086e4432420afe8575c6e4432420129037781b3c1d9208850f9282bac00cd04238363817440846074b0d80823240822043302cd822041a42072104548728419a20ac10e84872443522081100898063c0a320a7b02b4804fc0f6619f50cf6404fe0fc219f5046e41ece0a4e19f503d9429ee14f6013e8089c6f64022607c701978262a022707e1000c838321317072f02938270c1315018f83f082404031e032f0089813ec11ba0d5d0cf68015c104209c301c8807dc35c904fb862081f8412da06dd0d6e87dd41c1a004104e182084040a090d01c880dea02270c4106c08180402260119017a867b40eea05010cc0813ec1eea083500ab831140aa204b280c7c6d043b02014106c08063c10be198107d886d443bc20151000086f240ed21e65056e814c4388202dd0d008737415ee0cdc8089c760418820d8103f08044c0c260e0d02ba82aec08de0aab0eba835c4106a072500528770432420bd9072c8163c08ae1981058987d8409660a69060882cc400820099052281ec21627014104d083114162601590e208137409dd058f86c0818043c920e690ef08700437921959058987042022707e1046e81cbc0a4e07b380e486b9210bf03b1042f4253e1d9208850f924184e0e5e052701378184a065f056903534296e014a1dc10d1a875921387076b023d800aa04df0b07050741dce3e52059b0077827bc0ee501df85c08388403bd0527835c8050a00871b010150822040c820d4105508010a0b6705b301504290e08f609ef03b54127e1daa00a50d528127c1329014386b6837c41d1201430f948197414860527003d867d40c9e026e8293c149c13850aab855581b1a0867043306c04270e00f619f504e18041e020e0237013f401ee1882007b01c882084338209c1000382e040736)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef103b9c2ce404760b6c8421c6d0402820d810397806cc392a0f6907f68797414ca053301d98098c010203210250822041a42040107f08058415c21ca1056082cf4067a02e10e70816243f2200c10421869a43c92077300dd87104108e003b0f008040414d60ca101b3874f43f020d3d048a82c4434020153029e864f2108f0d5d042380a5c34c901bb80a080944037600cb023140a5e1ce20a828421c360433020e690cd083a24108602970d324210e3b020c41030080764108600e701c882084004209c10003870040eca0bc10374811a4008219e101b882a9a047719f5011d42a6e014207d282d5c09b4392a03aa845dc7de432d20049045d8090e392a0014845dc29dc0fb7026d049187e64057204b104e482b2408b20b9100b780e443942071f044087164354207da853bc178c38b206d9053b416ce15021a8102d9864c214ef0d69053b4178e1462071f02f180e44054a076d0f38877440dae060f0d5281c040b0608ba853bc29dc0acf0df10d5c805bc394209610d20822041a420401070a86a84366219610224807bc0352056680f7c1f0c36810567810a803040e521a81053f8159a14ef0c41077c81b5c07221ddd0410823a401d206ad0ce087da4002a053f0323816fc14f21ab90da0805bc39421a4104a08220408020641070a86a841002054106f8829dc0f871ed103c8821d40f850a7786f88092c03520cf903948117a049705b100d4833e40e5202b705168224c04950217877c86ec40646021683edc07a41be207da8599c207c3cb9000b840f8005205e70339071c81dba031f1f9900c740fde03921f98857dc248c081e0a0e82d7c10e41bb20bc906a880c3c0b5e0a7a8287c3314350a19dd041542b9e003205590497825140c0a1dc103dc81bc4031a06ef03804050e0286072e8499c27ac354a093305738143a13d700a504f587c920a7f093d029f4293e072206ae8293c149c0e5d04d38d2a827a40039038f879482f72169f1f2905a742a0e1b0219b1014b8660413e2036b02a882a0a169f0e8905a7837c408da038f04e180ac409a60d6d0dd88293c1df20323057d4134e3ef205150dd882bec149f039501e5c19fc05250afb838380d540ab20afb041a8019a169f0a1d0236837c4071e06b90239827a40cd602b1032e827dc169e1f790dd880f2c149d0b4f85a780e4410420113030786ec4188204d300208304407ee016f01e540fde3b021ca10d208220408020af90d508200400021b410593820c41c2219f107c04134e174a1b95026987f2407ee1ca10d20830241102040103908696414b200810ca08702405e501138518802943e4a1dc1044286e441d920d1503808044c0015038f81c782e52042f0c4103008085c329a0259023980dec0ffe03f701c887284348203dd0eee820841ef208e903bc803a40d5a002106ac86de433821f6904e082eb41102040101cf86a8410020b3301ef82f0414ee1975023482b94008207bb00f78090c12650217862081d1c102a01ab01c882084027a0779001080d343c7a1b7904e080de41cca021703ac811a414e2004102d5823fc366a0d6d002482a6c06b502178620826840c020bc107a4865c4042e1c010020802ac15a604ab0132804340b3e028f02378017c37ca1e450f8a812a433a21d4d0275822141c79032385188310413420d81030087fa40646045f00cc87a643fda1cd9066c818f40d320be506e4870643b5a1b29068a836e43b8207b901c88221434420c350c908251407820145001087c9400f20007030786a940e0201a102ac804ec17821d7107a4865c437ea02170e0080104153e0a690734822d4107a1f4906a28235a02770c4106c081ba40eb204690538875e407be004102d5869a41f72066907b8811140275045f8518831041b020601022f868f4147a023d0e1e81074343a0c3d04ee810f406f6039103bc803a400421b790ce082de413820007019581ba40eb203df07b8869a4088a0ae50238819a40277013b0cc083ec406de193084f5c7704110a0129076481fca129f01a50d5240cae1b020bc1019587d243ae200b70238835141cd20a690569820f411af08d70cc0804ee02761940846bc760402820b890c9886c04082202a1044081c840c820d410f20800f439021d09040882a84056e1f6104808235c3fba055100fc8000410620fb4822fc6d041882060103df8246402320e19030c83f740fba1d59062e81b5c07221ddd03bc803a433821f6902388175433aa016f0e5082584348209410175822041a420401032086a8412a21b0105c286f741002194102a08224c0ffe045f023c8253c3402054504f54117e146209a106c0819240a9200a9022f81c041cf2077503788111416e21dc10c988191414ea0fb10d2286604394a03b10db483dd40f9e1f6084a7c1964129e0a3106c082a943c8a0a5f06a286604171219308449c2914140a07b10d3c80cc4137507bf8da087604188207bf021bc2b54072a0215021b8224c02de1ca10d2080bac110204010d50864141002049f03a4829cc072203dd041081de416f2004101b880004398207b1058a826ec08f20a89065a81e6c0dd20a7103cb817c20f37032b01ed429ce14620b910152879c407760a7303074127e1c6a08e906aa87704072208850052837041d5a012105c8812141266049e8449c001c112603c10ee0802940d661aa4821bc310414f20c110234810dc000e0b0701e08295413821dc103dc80e44014a06f102b282e440f360b2b0307410de36820a3100b787284348209410440810040c821b010ca082c9c0a82054501988680434f20437019381d24166e0b3f0474410de14621d5500a2866b43b8207b9044286e4432420635025a86514075a04368193c28c41b020cc90fa4819641a8a05490c9886e4417121dc10cc081bc4169a0e69004741efe36821d810620836040ff607bf067682f740dae005b01c887774104208e9007481ab433821f6904e082924000e016f0e5082584348209410175822041a420401032082544170a02290ca0815040b7e0a79060880004164e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x704e080e4417221bb105a3815a41246026e84f9c25b4392a04708173c65a416da095d0cb6805743f6a07d682d5c22ec0b550adf82f980072063709e904a94003e02821e010007864c40d7a1abd0e204270e321209c30d72427de0fc2051b06064290e32120a428331c688401b206ee828dc04fc0a3606630dec81f8413ed06cf800c81b3a0cc700db0331811bc06361aa5056f81bbc3b8204c30378820ca0cc707e1046e4146e0fc20575044b8036c0fc2051b04fbc084c072208210009823720a3707e1046e80c6c0e4a1aa5074482b7c3b8206f10e0c820cc01b21a21046c8146a106709a1037783ac416520701060c81bca0a370a3103f087f241ce203b3013180204064204a104408348408020ac1019e80b8439c21f910541875d4394a0f25028d42b7e025203c703778130a159f088f044181ace10720953844183104397202bd0476825b41ada02b104a9828be3ef219f5018d86a94145e04c301e383ac43b820735035941aee056206ba82f9c26840c0207e1065c8307405aa0b9d0e6a87bd4157a04b9045c802e43e720fd9079c81354073a0ef506f8817cc159e00ec8185c7ca406150acf823682b3c3e520adf032e42b3e14621f79056780ac43a021ca10604822040e4219f5052c8702437620833075882ca4083209f70dc8878143b8207b9005281bc402420e050fae818140e4a1aa50331879e4034a05d5010c80b9c0e0201a105e6825d403b200e704f9427de146205490f3c87ca40e4a066b04cb8044c13ed08338518870643b5a1b29068a836e410661dc103dc80e44110a1a2102ea8086437221bcd0f92801e40e4a1aa503808209c12de1fd5079282f3210670c410e0c86ca41a2a1dc101c8822141bea19c1041987c94075e0b80835dc31040c0206bb048c804640bda1e190e6c819bc10cd06bb835d817641bb209d9041c8087c120e196c835dc1adc12a70953019c834e415320539036f8042e32ba096d00854254e146209a104a9806643d320d25004283fb41527096d05494254e376209528319c09b43f69095380a08360412a61d990dac87c443c721c99071c831441b320503031981e2a12a70c4103008254c360a0b05031c868e4123a04ed051c80af4060a1d05035d825b411d906bb86f881aec0ba61f29013d819720ba7026d047641aee0d76085d018d8174c1432021301c887774194a1b790ce08038c114a036500e3877041daa1c1900bf86cd40e6a031900d88215c0f960b8c80bfc05fc11d901c7851886e44025203c702a481bbc1b7201d50d10801e40e0103c78dc8804a4078d05d382e9867d411d905d382e98071c0425095386f88254c04721a990d9e81c7c015f1f6d0136808fe047e07bb8f94819aa0e3f096d0fb64254e12a6071f0e1c830e40ee5071f8427818ca12a7058704a9870e407bf1fb50483c25b4012e0a5284a9c1dcc0405063380a18192a00cf0a31062082ccc397a0cbd051e808f417da03ed0ef6825b404da0ae70ff4827a433ea1f290335827740032006702ea82804000e0a5503dc81814340a05d68033c019c366a063300538254c0ddd006780338241c03bf06010ce08270403be00a68573c2a14321207130095867d40116070704ee82b9c09790b338518826843e520b3300cc87a640eba08bd006a87d541fda096d054987fa40e26012b013682f941e5219f501ef806c438321b290ee080e4407820007038f40f7e188206c7004586c041192069904408348415c21ce101ef81eec015e03910410812bc34ea004103838249c11fe1f048257c6a940c6a07b9026682bd40f9a072d0fac87cb2015f02a50f3881c94354a01a50d3a81c1c01ce1f0502ac802bc1d4206e904ba873c20f7702010003802f407821dc107d683c343e5a032c81efc019c07be0a01000386d7407820a550ee081ee4014a1a4d0e2a81c940bca0835036640f7e07be060f005280a943b8203910c9082ee4078200210ce081eec095e03830eb882f0207bf0835038387c1216670b3303b7827a403d203df0fb683db40286012b04698054e01160519002b879741aba0153041040f7e12da014305cc804ac11a6008b01b686b5433ea02af0378879c41d921dc101c882214324203c1001087c94000e07250d5281c1c16ea0d71058180f7a1667065d0599825b404da01430043c67d406da0087079482804040202b28599c7db416660f6d0389807a43cba01430527c3ca43a32051905278084a16671fe90099807a415bd09e38e4a808743bda084683b9c28c4188209ed00f687bb41dda1f3d037680f643bb20aed03b9815a405da096d0cfa80a5c39da00a50f9287704110a012907648345413c60377813681bbc3e5209a103f981b140cd609e901bb83cf20fe70713039e81fcc01160f3c83b9c0bb412da029703b94211e0ad21c950176879b411da0fed0fb68211c168e0519002b86484104204850ee080e44110a06f105c8877440c1606ef059980682108f1bd90423405de0fc205d90ec4810e41b120dd904ec820e400721fd907ec81f6402ee096d0cb6405de02ee04b101878212c0ad2196d02d7867d414f6048b000c825fa0b5f0a1902d7809ba02ef017702b4865b40c0e052a80bbc181c0ee5084784278211c02ee00cb04c34211e36820141039c8211a0197072f0e4a82d4a052f0f29039e4054e072205368429c1bbc10a5077383b981ce404721b3d04ec87db402ee072f0e4a86e620ee7084f03b982d1c0bb20dd90cb68212c392a052b8cfa809b40a5605aa85a3c06ec007507738da08050407520b4101a083bc43bb2077280ddc360403660177042181cbc06ce026301d980204064204a106d8822041a4204010390872841582033d0170873840b121f910d90867d4037619810cd082d1a03770d810f24806ec168f0b4705418072a06cf03670e4a80f540d2903678d7283da414c901bb80a080e8403761c408421c67d405d9003b801d8111e3bb21f29022381a9a0077003b03978210c14d701770d7280f540d2a04470131405de01420176801dc6d040282084781d482d040682) (ReplayFast.packedGroup 6 0x1961000880304110d0b3384ad807a41666094f0e9c826a433520bc9029c81be418b20a5b022c837c40e461c5904f48216407a605fa84a7c6d040562094f00028296c1ff2078f813682db2129f014104a7813e414b609c9053bc09b412b9094f80a08253c3592035100488166414b6012284a7c253c14ee0a2703c78209c09620df10050818da104f0a5b04138237a0f1f1b4105a88296c05710a278da083c2414b61f9884a7c37c4129e03ab813683fb2129f1b410ec0802ec0c6607230e2c818dc04550b3384ec8296c3732077b813687db212b70a3104d08256c0e72023105ae808e435320a9904ec80a6439320a5b0dcc837c41d1202af03bd81bc410f20ec90e2c8066c3b8207b9044286484028a1f2505998253c3ed9095b8da08050412b6000505a080d041672082505688296c1ff203ab0fbc874040fee1c5906f882db4144e1af103c782a0402c20881070a86a84106d03ab81d582db212b7095b053b822ee08da0df10158822ea00171f79000580682117708bb0187825aa11770a5b056480ae43f3209c9022c86b940a1e1f790e80822ec0bc61c590dd88085c12f60814853bc176414b60e9884adc1ae412b60a7703a1c176432720939029c8166402720699040180624321202b10025816ce0cfe06770133429de3b020d810236837c405620a7701cc87314179206f9062c865740756075380b7825841a42196103a9429de3b02014106c0829dc05970f4104e880d4401221df903a381fdc33321c59016586c04150205b30440873043c82016103a18000214ef1b41053b82d4436b2029b00f7c05bc3ef21d010e508191c11021af9070a86a84321201ee853bc6d0402820a7700688194434a21d5106c480f241da202d10cb680eac3ef207e30c848186a14ef1b41053b8063c3e220df904ae815cc07560747045d829ce3ef20799053980e4435020a810410823a40ef207490015822041c2a1aa10d8081ec40cce19310198809dc3df2087504f0866d4054603ce8015c3f8402c2002b006081d8c3e820c110e3c83b040e0207e7063c409de3b020c4102a2873040002002b01b88220400821b010234809da031f1b41074481d1c0fee1c5900c787b5433f209f90013816ae0cfe0a8100b78728411020e15041bc21d41f01018f823f809641aba03ab0fbc86ec40f7d047f833f819dc0cd6026783498022c14ff1d8100248212402de1ca104b08690411020d21020082e14366219610224803040526007106de829fc0b7a08870133836143f020fc10fd480002001f0d8107f08161408920011044083484080207210d808658434821fe10c988003c08fd095b877c8256c0a72195d01d587de4031d095b84ad824e4012208370fda4256e12b6013902d583fb212b7014104ad83b740b56015c84adc6d043b02083704ae8050c16a21ca90e8882b3e1be201f30e2c86424159e1af880a1c65b405620df1053b81fdc0e8e1c5907b686ec402861f7900b781b5c394209610d2083024072208810690810040e420821001086a8414b2095105c2810c4100219410e0480bac3cba095b0e6081ec412620a6304dd4256e36821d81062080004164e0371041880cc4008209bb0234836d417821d7107a48256c0a610a778180874040285082b8ff482b3a106f014101d5820dc3ef200f9032380ac43a02082b053b416ae028208370d6482ae4053205990762835b4075602b1052d87de43a020ac902d58191c1057082b036b420de134206010236820dc1c3a061d07aa81d54338a09c500e281afa106f0a3104d0820dc080a0739011882d7404721a9904ec83954337a09bd00de837c4064606b903d581dec055e1c5904f48066c0de208790764801e43b8207b904428688432421bb900a282c343e4a191506dc86a940e4a01a505998145406661ba5048b870341b921ebd0cdc4245e12f209168599c6d043b020c41015882ccc1092016f0e5086904181209410440810040e4206410d508696414b2095105c28200432821c0902a080bac06da1bb105318680411c20b15011d81ec40002054501b880b4c008107ab83d58740414860b9900cd81aea0f571f290025811ca0647050b0dcc420de146209a1041b8176403321e990c9c824e416720df101918142c1d310323835c8200c3212004b0191835b405620b338dd882cca06471f7906e4836e4344200790380815643e0a02b102d880c8a00970a43049f872843482004b04a0420de1ada03ab0fbc8289c106e03ef8e2c8178a144f1b4100028296c05570ff9032381b5c072208210010835643382093305fc420de106e02ab03f1812c41d1206d7045d80fde3fd2082a841bc20dc031f064707448063a009708810200819043542080102a08012a105703910410800841ab219c104994063e0dae03910410800841ab219c10499822ee056208ba8499c1ffc12650a638da080cc43e6a0a890593808ee0aa209010e7881f3c01cd0837841b83a2414b61f9906f880ac4042e08ba8173c296c1ff106bf83ec82d3a14b706b9052d4142e1be200a102854296e3682014103f0835b405621969052d81ce407520b4101a083bc41ea20f4502d48776433521b39059c810940e8a0751005c87fe4038a06bf04b6837c4014202e6835fc2db40d7e1bb1011d4296e02820d8103f581fbc14b60a6300c7878941055018f83f08143c358a082a8531c1f840c4a050f02624296e0fc20e2504c28143e104e050f04b6879b43f6a195d0415c37c41055050f828780ce40c721a3906f88028437620a5a8287c37c40a1d0a6f86b8829bc1782046905314143e0a1e1e6d0fda865741055050f82878063c387203d9069c820aa0a1f1e8507428143a031f018f054d80fdc13521f3900508289c07de072e81fbc0bfc07ee1bb103d540bfe0e3201c9017f80efc03fd018f8ce2827143d8a082a8513c15a407aa0a2700924209e3f3202b90d72869541d7a1b99074c82e54163219dd022c825b41be2082704c38063c37620b4702b4867d415f603aa80c7c7164031e01e90cfa80eac3762056905a34209e0432))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72f0c848012c05da073d0cfa811f401a600a50f9283cf43b820885033b819fc02520ec90349829fc0dde07f281ddc1bbc1342087d0d9480eec1d6204a90e0641bce13421e710d94877440dde0b29075881c0432f206f28415c20ac13ee080f05998125c110e19f505b642cce166607f70cfa865b216670b3307cc8194c00f6088684fbc68e43672083904a942b3e36821d8103f087d4416a21ca90e8880f64159e1ac48359c2b1437b207ed003e83a241e5202c502af82fe41ad2073d0359810f4376207e104a983ef413ed06b38c84835b40e7a043d03598186c079506b38620818040fc20b050c8e83ef4057a030505de874140d65030b8518831040fc21c590185870e43dda03d90eec834e41bb21fbd061c878e413d206c506f88012c0ffe0f3d054080bec0b6507ff800c81cf40ffe072f84b680bb20fff02ed0069c67d401a5030b86b6837c406150663846c8198c0ffd030b83f080c2c06720cc502628179c32ba062784b68256a01b70ac10ca08220408021b010d20805bc0d8d030b83f0811b4061600c5071c87d140b77095d04b682d8c12b5030b8da0805040fc2030b05a080d041ea20f4502d486ce40e8a075104f481fe40b761af1000c81b4c16da095b8cfa8256a06171b410ec080c2c076e07e1006d8362410721fd904f4877a432da096d0cfa8256c0432062684adc256c0047000701e08295413821e210ee081ee407221a21005281bc43eba0b910ee882484004500db83f08036c14721985011b8057412da19f504ad8001c160e03c1052a827043c42017b0ee081ee407221a210397815ae014a06f10fae82e443ba209210fbc815aa01b707e1006d868e4130a055f0fda825b433ea095b04eb80e8a01b707e104a983ef4056203cb046e83a2433ea1bb1006d81f8411ba0657000982084090a0391044287744077606ef040f4195e0fc2065704a78166c121a0aeb006183832079707e100258237433ea00db0dd881f84121a03cb0429c004c1042048501c8822143ba2085281e5c1f840cae0aeb01e5838320caf1f79032b40c2e14620c4103f087a14147a023d03de83a14087206850d4280c2c13d202b105428233c3bda096d0cfa86ec413f60293814982b9a13f70f29021e4207e103e090c84a9c31040c0208bb048c80464377a1c5d04a9827ec06be01210ce08770407221b91009486ca40ded09fb8e2c838b413d21a190025867b412da19f50dd880ac413f6033702118233a13f70f29062e4108e052606c7004586c0411921d590211822041a420c5d067082b8405c21ce104fd8034e354a00a50069827aa13f71b4100d281c1c01ce09fb04c1873c205271f7901498117a066f051d026f80cdc13e509538136867b211770c410300822ec02da1b05058280af4060a0bbd0e8282c640d661c5902e8814140ba609528359c3a24056206b306828006411da05d304b6867d406360a5f8ff48297c04260e2d01798166c3ada053701c88777401d21f6904498175a0427021301c880f740ef20b790047811b40935008f84d081924011e1ab1003c867240f421a2106dc83ac214bf09a10fbc805bc0dae1ca101c8822043bba00e90fb486a8414be0113030786a9409860eb1048986e4411b21dc10d1081bc401b201a1000f825aa14bf0e2d02eb8224c05d5031b818d814120d670677033f8174c04ce050504f481aca117702b1059987164117609e90dd88297c37b2096d002b8208407220b9107448050e0c160f6d03698233c05260d5c852fc297c1d1201430cfa809b4110e099702934050e1b020f6d0467807a40a4e016f0e508258434820c0904408348408020721052c82544170a02290400865043812029304d383574028601cb025381f3c14c6198104dd8358415dd0a5f850c80864000e09d781e08295413820c850f10877040f720391044286884014a06f10fae82e443ba209210367c1bbc0c1606cf038080684103e09d70f2e422ee11760a5f050c81474000e03c104e0878843b8203910d1080294172209210d728143c12461aa5039280124160e026f0559803aa14bf1ae50cfa8297a1177096d0d724297e130e08868599c2ccc02d7051904b6805ac35c90b3385998297c329a1ae5004b81a0c07221e710ee883a2412460d6d0287867d411760347810c8001c068e000a845dc22ec070f1f2904cb4297e14be068b813681a2c1ed90a5f84a981eee1eda19f503fb800640f7602588599c3a241ada061b028786b9433ea1f7900b787284348209410440810040c821aa1040081504321202b700f4829fc130e0b33040a4186e32120637003d807a4119d0637831b81c8c0c3609a6803dc3604390a19f500e58149c00f6016f07388728434820881020080204170a194103c48297c070d061b8391819dc0cfe01eb053f8083a00cf0a3104d081f8403321e99004287364124a0e99015883fb412da026d0cfa8019c12be08868033c1474000e03c10ee0802943832060f06e487de40e5e1fc90caa8019c0537083502d887c120c6f0007031b8193a16670887039d4034e01a606ee824dc75b43e92012d032c832d20e3f039104e7c77741042077900748273a0ef707e101de86cf409da1e190e7a801741a3a0a5b0dcc81dec0e3e19f50fb641dee392a1f6c838fc1c7c0432020105008296c3732077b015941c7e1ada071f024d82cca042f1dc10442804a41d920d150419425ae095219d0841bc28c415ae0c408459c6a14116502fb8c94801bc05f605ee8313c6d04028200d10328869443aa20d51076880b440c4d08df8518831043dda0eed0ede80bb212f7029303b5817bc00de097a831bc096c13810827813682372129f094f04fb417ee014a1f250ee08221437220129076481bbc0b05094f8e2c81dba008707e1052d8081205af0e6d016b40c2e02820d810e2c827a40616004b07a081d0405621d01002183282061719990e8080c2a110f0d6d05994012e3212004a8149c6a041502008b017d8003c052600c10d5082a8411020641015082bfa05f70ad9016c801bc05f61e610ff0834840e42) (ReplayFast.packedGroup 6 0x1ac902cc8057414b602e70564401de00ee06b90513865a402ed00778033824e400ed00678033824dc13ee04b1045d80d9c02de02b10dd880b1a126f085304fb812c202ef1bb100bb4214e0fc20853049b870e407b21dd90fde86bb4024e05f3828583af2024f06b904fb424de0fc20937059c810940e8a00b904adc296c12b60ff8849bc26840fc2093704fa869f4097208b9077a8049c12a7050b0d2a4049e0d72012702698007412a61c9500764254e12a605f2849bc1f84126e04f50d6282614124a01a3035c81f8402ee08dd0e4280c0412a608ee849bc24dc1c4a1cd9030c81f4c0d7207be849bc24dc12720a5b003bc289c00ee0706849bc213c0a1609f7049b405de056201768429c3104387a0f4503eb405de1ada0177052d8019c1d1208530d768695412a600ed0cfa825ea10a707e1042981c7c0409085383f08214c3f7a1f7503634214e18820853053e81dca10a707bf03634019e0fc20925066c8019c1d3109f784a9827da0d8f07e107448254c071e06c704fb815a41f7a08dd0cfa803d410a6057483dfc18640f7e1c5c84bdc1f8412f606b3065c81c1407d619848359c1f8415be1d8906c482f243fb20fd904fb425ee0fc20f05079c80fac3e890adf830081f840d8e08ef0f7a82af4097208b90f9c83bd412da1c95056f80ac412f506c7830081f840f3a19c504e287b1413ee04f48477c1f840f7e038f0e4a83ef411dd07bf8f12838940c4a07be8477c1f84071e05690e4a803d4358a09850262815d40562085383f0824341e52085303f086ec41ce202c70477805bc01020321025081b1c0d6603b30440834840802037b033182b841582033d0170873843f220391054182084027a0f79001086de413821d750073817ec0ab20d71007b83a840de21dc10d1a839643aca0a6f0cea8043a01ef0a3104ba8196410e200f702a44043e188206010d1a839643aca1d350fca8043c0cfa08f7041b8010438020a37044f41ace0fc206b30706427de13ee1c9500338270c071e003905a74019e0bb2006684fbc087433da08ed07f6865b43bda02ed04fb80e3c0562056907b480d9c3cba0f290369800ec390a01bb03048082c05bd003b8dd88225c007506d3828c8015c0da608210242835740d660391044287de40df5095382438217c086605bb04238254c104d08478136865b212a7006704fb8254c0f7e0367015886ec4112e084682ddc09b401d909c38620870f43bda03eb8e4a80e3a0867026d010e4019e3fda0d25031e8019a169f061903df405de1ada01768093c7fa432120126856fc134c15bd06b384d0818040fc206b3070e818740f3a0cf500e281f6409ea021d05a7815dc05cd06b384d0818040fc206b30d3e807d4183a02d50e6a87bd4157a041d0d76802e41fb20ef50076815dc12da1a550e4a80ac404da0433056f825ee3fd2097a8359c1acc0d7203eb04e1816ec0ef709d903bd416ee3682014103f0816ec0bb206510d28800e43fb2196d0e4a80e3c03d203c282ddc1f840b760d2504928019e00ce030b8e4a83fb20b7705bb03df80c2c13c602b1036387fa41d121f2905198166c018506c783f083034321206c684f1c1b9405621bb104f141efe0fc205ed03df87dd20b7701e905194209e0fc2082681f5c1f840e720b39021281d1412b70b6d0173c725404da038e8359c6d040d660005017341ace138606b306b680ac4376201768359c1dec0aee093685a7c1f640aee0b9484e1c3104387a043904e1427de13ee0b4e842fc09b405d909f783728019a126f07e1010283a6434aa1c5d075e82e54126d07d7820e8270a0fa707d3074c8695438ba1b99015c837c4126f0937045d41f4e1be200a103e981f5a0a1f0a5b022c424de14b60ac9049b80ac40a1d09c3851881f84397a0cbd0f4283a14198a068500628270c14b619dd0e4a877b213871f29045986774090e038e8383c18cc071d0127862080ac408960127053e86bb41d7a02ed0e4a81c1a024f060100938270c3dea041d0d2a81b9413ed09c384e18217c33b909c384e18186438ba0b4f83728254a138709c3006d8076a138706e507728270a024f0127038fc71740a1d0127842f8049c1c32061903dfc67b4392a09528093c27dc0ad21bb10353427de13ee07070076825b401b6097a842fc3104387a041d0d0e877b4392a00db018541c1e01b6038e8363c1f84130a1cf5049280ac40086044b03f0823740d8e0707006dc07a40ed506c783f0815a401ea05750353801c41b7a0d8103638036c10be08c90cc08348400a201268383c068c0d7209ce84bdc26840c0201db060e80b5439aa097b0d2a4076e12a6038f05ca4273e0fc20ef5027a87dd40616020484fbc1f841f7a011d0f0e827da12f7046d00258642412f504338e2c8134c13d20e2d0025825ee01da19f504bd83ca419d9097b8676816cc15aa097b0fbc8166c08661bb104e780e4403b60707046a4076e0ab201da84bdc25ec0f7e05b1046a425ee12f60cec83dfc06ac1ae2055901c8803a405e1097b84bd82b540f7e01ab02cd810cc0e3d038f84d0818040fc2030b02e283d540eaa027d0ce286874138a0aed00e287b140fb20ec5027a80e3c12da021c81c7c087433ea038f05a740c2e0fc2030b035980ce4198a0d3902628203c1ada05e704ad865720d6707e10359803143c720e390fa280fac072209c10003816ec05ae095c8359c1f840d661a85061c828e4330a0d6d00ae808dc0c4d06b3815881acc1be20a31062081f84159e1c7d0f42868f4147a023d03de83a141e8a0439034282fb4187a08330cfa877b210670e890ef6825b410660a85037986424376202930467420ce0c021fe9041980e4401d21b790ce082704014e000707108077c17021c010f94819ac15a60ae507b8827720de70c7d079a832943b820391009481bcc07750acf83f082b3c105609850fde81d141f7a1fd906b680f2c3762051a81e5c1f84181a190901e5420ae14620c410415870e43dda0eed0eec837640e5e06c504218237c014a02170f92420ce3ce21b290ee8820ca0e5f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7590e7e80ac404460513025f829c401f90b438620829e4182202b105a1811a401f90b4385a182c7c08de1fc90f7e411be08de0abb026b81a94106a04e300cf82f043ae2013f0300803ec3e2a1aa5031a80a940f72039107fa8133433820b2304ab86f443bca1c010d86824ea12af0a310cf2811c4041a1acd07e681f3412750b23830082c8c12ad00fb8300803ec0bd5093b849d827a409ee06010cba83d2401f6094a8591c31040c020b230cba83d2401f604e6826bc18040c9207250052818d4054a1f250ee081ee40722088503c6838d4128a1a35056681bd417720df5064683fd4099a0a35001086e3433820ec9068a82f043ae204d703f0866143e8a1ac504c281d14098a1fd9020b8047c06260ae3007dc1804361a0a310300803ec14620c4103f081a940a921b91021d87704128e00a5009082254354a0ea5023886df2163f013f058f42d0e0fc20b430d52802940c6a02a50f92877040f7203910442838d4025203c107fa80514146a0021076482f043ae2024f0d1686df4072e1c5902d88123c39fa0afd0d7e875f405fa0a268247c180437a21c0103b282df2144f19e5067e8289c091e0a3104d083734036e057c8127c6bf4027e03970e2c837c4368201410127805041b020a13012480e041b321da10190834841dfa06fd01b54284e39fa1b410ec0805041b020a1303a08343406a2009101138289c080d0a1380a08180414261bd10e00869a40316025101ab42d0e188207e10f8a83a9436fa1afd057e875f405fa1f290247873f416860df101abc33f406ae01e28247c0504345a05b10e7e833f406fa0b7d05138123c0afa0391001086de4338200a7005b82f0413d20e6904b1835c409fa04b3041e863f406ae0a810128830840516021b00608060a06af0c450cfa80d5c11fa0af302ea867543efa02cf07be828c4134207e1058b80f8c027e051d05008001c07820a5504e0878843b8207b901c886884014a02550e2a82e4418aa09210d5281c94156e0247050540f8e02820d6d012380f8c0ec200750f3281a0408d61b0104648108411020d21020087d9439421a910250815fc1402000701ea8295413820d3103dc80e4404aa1c5505c8831540f7d03e380a0836040fc21c410e508258411020d210d80806440d021b610e08820f436fa0a01000382954138207b901c88095438aa0b91062a8282e16fa07bf85188759401fa07bf0371810a4141605488579c7df415e6013f0e4a8230a15e70f7d03be82bcc027f07e10dbe42bce02820d810579871043942096104408348436020191034086d84027e08c38513815f2027f0d810300804fc0e4a00a5015287704072219210d1a839641bea03c1020486704048e1c11041e866041cd21c0105be831041186076500208170407c508c386208180414f20963046187002027f013f01238360433020e69058182b5c324208210ee080e440de21dd1029d42b5e14620c4105be82b5a16070b9101c882c0c16f9013f8d52802943e4a1dc1044286e4402520ec90123814ee1342053b0ce883c040e020c2905be42bce3b2a1ef1051382bca1607060104108008413820b030e0042bce13420d810f328198433020e690579804fc1366004303924230e0eca08c2809fc2684354a0043805287c943b8208850dc8804a41d9219d1029dc28c41ba201a10380835240a92042905be40f8e1b020601022286d8434e203e30cc04289e06fa0a978ebe82a5a002f00170fda4214e10a61d8084fbc65f4358107bf862a835f43aca1d3483ebc65941f0102bf8cb4815f21417000705054000e32fa0270817bc050405ee06bd0001409ae028206bd07984000e368201410d00835040e620c0104408348408021b010d98865041e62006f0cc481a0201ff197d0658423ee368209610604825041a4207210320808a4381205410d00865f414220cb084adc79041002088102008322418020ba90da0805041dc2095b0e20823ec3401050f8da08143c11021aa10618803fc370206a1011087b040e22083100014143e3b02014106a08790439420ac10000801bc0a1e0b210550809ac080206410e1080a840d420221034080afa0a1f1b410ec0803fc370206310730868040e221e1103508143c0a51002f8d4082a043e520f810140800bc354108538078824020ef71a0102c883644000102e78da0825f402fa1a008287c24440e42051084adc79f41751082f8e20820ba126f07e1049b81ce41e8a1dd90cd481d14017201c504ad424de3b0207e1049b870e40b020e850d4c82614117209c504ad424de0fc20937054c82f240a720625026287ce40a1e06b9017386572126f093702b481dec188208530e1e810e40fad085383f08214c07b20dd90fde830e43c7205f30e4a80bb210a70853070c81efa10a707e104298249419b2063d04ad4214e02820d8103f08214c13ee05c501248712411f20c510fa28289c3d120e7d03f8868b40a76078884fbc1f8413ee1985027a87f640fc20e89002180814027e0df103f082374104e08ee8021c1ae4008509f784fb805dc14b60df1010e8289a14b71c95052d82b2406ce0b95003380ac40fa61a2d044b4214e0fc20cb907ec83ce41dea0df10429803b400ef1c950cb486952126f09a1049b801dc34fa01f5065c8107435da0fd9079c803b41be208530e80867d40a161a5502dd82b7a00ef00770f0c81efa00ef077b0518801dc03da0dd9061c878e40a160ebd042f80e3a00ef07e1003b87f64124a07e1052d8273c104e0204803bc01dc03b609f783ec8256a03b709a104ad838740b8a0ec506f88142c172a043300ed401de08721a850062868741be2007704fb8677200ef00a1003b424de0fc21e8501ec808e4358a04b900bbc671412b70df1051341efe1be207e106f6817b43eea06190513401de116600768513c289c084a00390e6c81c141e0a0a5b03df4289e36820a27000282ce412b50a2780a0801dc09f2013905138296c13910a27835c8289c392a095c8513c29dc071d00778da0801dc16a21939052d80ae405ce1e6c803bc050400ee) (ReplayFast.packedGroup 6 0x1b01015082b241102064104f483504154219990161807a433ea0237026f4177e1be205df067e8119c0ede0477822c809b408ed046780f483a2408ee19f502338285c1186047302be4119e3fd2008b04d38137e09be08c2823bc116433ea01a90794811dc118505df8da08177c09820c81067e868041a820c0102a082204080206410d808650412821cfd02334177e19fa1cfd02ef4281e0cba0df10503807a4140609d30c9480cec09b6052f02634136e028204db03af8220439420ac1029782a8a0677092301368025c3f32033b07cc4274e0a5e02b10cfa8274c1246040f0585414be1246026d004b814ba140f19f50503873f400c5007382f3817fa00c70063003982b2413b605ff011b401ce19fa007303bd87fa408f60e8901588114c11860b5b02258006a08a7045304c941dee0ef6194d04ed819aa0ef7077b02be401ce32520e89013f8114c00e609938ff48261c09bd027f84618261c0c5e027f0335c19ac13250063804f833f400c608c302bb8006431f9006380518018c0e3604df03ad42d5e16ae1c85057e837c43e52014106c0808bc1e820741004880574160205a70d808073c0385022f8117826a432ba069a8117c08bc13fa05570387408be36821d810248822443f6a022f039342d5e16ae1c590037833f40b4e05a3062c865740ead05a380a0836040b4602490e24825740e9d05a780a0836041e82074100ae8169a0b470df102a9c155c13f9006f86f886d043b02006f0248822440b0200910f8887ed4045e055302d1401be00de0afd039b401be02820d8107a081d041132015d058086c04054208810320835043c820aa100e180adc3252006f00b18033a0e6f07370c948046c39fa05970389801be0afa09e9027e41cde0e6e011a8387c76040e1e08810f2082b0400de034b01508053c0c820001055080a9a0a5f045902978216216af077d05ab876041b020ab101cc826a432ba073285abc33f416ae1a2d0714825741fda0b67054b86b920b2f00a102cb8143c009e073e85abc05041b020b570124871243b320c5106cc825740dd50b5780a08360416ae0f4103a08166402ba0df1036581b9a16af0b57037f837c4030e1b410ec080ac402ce0c6105b0878441b22012f0440879043942000107308266410d20b210f9882a841a4204010390819041dfa04a1040880a843b421f0104298106c0df9012f8f9481c3a030f0187015886d040366012f0d0041b9e02820d8107a081d041132015d037342a5e0e320a968205c38a43ed9073f8da0805040e32073f02058170c105e02208205c1c640e7e040a8217c76040fc2042f04d5828fc141e1fc903d18116c12aa19550d2e829740aea055503ba86e543f3a096d04f480be408f605430d8080a84110206410f2083f8402c20aa1015b807a433ea055b0251c1924003205ff0251426ae0fc2065d04d582c2e16160a3f0507809b408b50b0b858582c6c0a8e008303538283c3f92045b04aa865540aaa07750dca87e7412da09df04a14151e0a8e0a2b04e586f6419fa09a3025d8288c089706a7022581a7c113509cb84e5874640a32096d022d81a9c0c7e00810250836c43f420881020081c840c820d410e50810840a220061034087a04002e02e3035780e44136e06a302278057c0add09b78dca8057c043906a38351826da05c71f9d00af823b2139709cb0171827fc0d1e0e2503ba87f2405060977031f802fc38ba015f006b41a3e0d1e0adb025b8120c1f32044b04c74120e0906045b04efc67d413bd04838353818fc09420401021087a04017e02f900af8264c1ed9068f845c815543f920283031f825dc02be1a550076802fc0d1d09ff84ff8120c09fe03910d948187c0d72053304858001c0d2e0ac28299c150c0a661efc834bc7fa40d2e1a39033941a5e0d2e087b019c819ca10f7087b03358226a10f70673043d41a5e0ce60339034f419ce0ce608fd034b41dee0ce60a47834b832e4097208b9005c83f64148e096d007680ac40d3d0a4781588291c0d3f0629035181a9a02bf015f0f80802043f42069f0440819041a82006103bd80ffa13271a19050e8007404b200190cfa8193c1325089b8620826840c02089b006bc035c0c320a8f0cf64035e134200d70347c7df4151f09a1030082a3c0d1e1a19012c867d4003209df8327817fa0b2702b101808164a12e71f190380400be1502002f07c08769412e61aa08029c1454180905938da0805040b2600530dc083e0413be0ac10f308650411020d2102008696419121b31060086904127e09c68029c3e043b0200530c8c8197c127e095b00d38013c000108a7813680064114d0aaf8cb48264e0bfe099284e3c3404368201410dc08271c155e01150128807f20a5f19a905e480cee39fa0cfd0051425ce11021f64826fc137c12e603d7019d41dee36821d81010881dea0677033b01c88356433820a3106208248c0a5e0b43050f4170e0b8602e705454230e168608c28417c3ad4105d07d78f36817fe168605fe8557c6d04155e09ef03eb812220aa71fb502948154c045f1929003782b04045e0016822dc7f240c520a648461c17fc3e5209938158805041b020cfd04c986bf41be21cfd017e8230c0392057c82ffc33f415fa05ff05188310438b209e907168116c354a07250533824ac165e0a3106208286c087e0c410f4a80104324204350242877040f720885015680484169a1af506aa81d2415a60471052b803f208b70c410300802940c6a02a50f92877040f720391044286e440f1a192105ec838d4128a1a35072c86ee40dea0bb90094802d4191a03c10204872b4028a06b50266877d43b72030d057a8008433820ec9068a8010406e2045b0056837c4072600b305e080f6c32e21d0d03a480fcc0a3d0393837481d6407260513025f829c40a3f02c50d7e8147a07270393028b86bf43b0203a7028fc02b41be2050d028f818040e9205170371802cc178203db047a8743407e61ab9016d8153a0dc7014106c081d640a2604710534817043aca06e3001980b6c0b620b7c816dc0b6c0dd2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b840d8176432720599009c8200c05620303015583fb21037014106c08206c35920f4103a080d4405620df1041180aac02b9082387148291c1045081b8da08760405fe0afd040d82d4439521d1100f9c37c403e61c590c848223c35f1081b814f827f2137f03010e80826fa053f0df10f9480bf4053d05378ff48223a053f07f703a380a7c0a6e0391041083de4004219c104e08206c09be0716817fc17f405571f7d03be867f41ada08c30fbc80aac05fe03ee8155c6d04000a07eb015540bfe05fe0aaf03f1812c41d1206d7012180fda05ff07ef0499c191c1d1206d701c88208400420d590ce0824cc048702b1012141fbe0afa07eb835c80ac432d21afd00a0836040fd607ef054dc15f41be20a9b0e7e833f405fd088384f4828ba1027190904094223e111e08830439c18e43472083906f8828be158e08830620872e4057a08ed04b6835b405620a93051742b1e18820e290441872e406720a39071c82b1c3a4a051d043942b1e158e02b10439c21cc15250ac7828a83974158e0abf01c886704078e1bd9000c82e040ff60a690017804dc0e620c010690810043cd21e750ed2800da005f1f29001740f1e078e1c19068a836e43b8208850d10804a4322a0079012f425ce05621d01054940f1e146203c7075882ca43b8204190378825cc0a910673830081f84157a0673077a41ade05fa06b70549c2a4c06721d39069c82a640a7206df0085838a40c950a9385188268400e601990f4c864e412720d2500428166402720a9300a383fb200e705870e42868b41c52030102d8801cc0c5e05d3031980d4c13bd007385188310413da1c39037680f6400e5062f8317808e435321c990205825b4047d062f81fe8277c3f6a096d03174161e02820d8102c38766436b21f110f1c872641c720c5106cc8140c0c96078a82c3c0ff41be20587011c86a64367a0299041d82d5c0c5200ae841dc25b410761f6c82c3c161c04061c39061c806ca0407084f03254161e03d205870da08760404061c390248822443e520443005880f7a040701b301014192e137e064a8099c37f43e5219fd009981dbc13d201e9004387db41eda00ef04df804ac0ed601528043c25b40efa09be8099c04cc12da026d04df8021a02671f6d009983db40e2601e90f2e826fc149d01338ff4804cc03d2067280d9c28c4188209ed00f687bb41dda1f3d037680f643bb20aed00d9815a4107e02ed04b6867d4052e1ced005287c943b820885009483b241a2a09ef01bb406ce036602530176825b4109e02fd0223429ae33ea09fc8223c111c35fa0b57053582d5c0fb71c9504fe4090e3ef2196900248090c0fb605e30e2c81b641ad20567062083be40dae03910eee8208411d200e90356867043ed20015029f8191c0b7e0a790d5c86d0402de1ca10d2082504110204010320838543542080102a0837c40f860df10125806a419f20729021b4277e0d72037d017e801ce00e61a650ef680bb413be039105c8879c43ba2060b03778193c0b061bd905b34277e104209c1002b8001c16cd007384b6809b415fa0dfd0efe801cc046e09de8039c01cc3e52064f013f426fe137e0b56848fc247c0d5d0a47852382d5a12070d4102a0822040c82008104a08240a0ff70d050eac81abe0d5e0682857fc3ca400320215033386a8415420881032083f84054200c1057f410de1bfa0f7d0da087604188204370da087604188207fb00d5833b417ba06d7002d80e443bba08210474803a40d5a19c10fb4827041492000700b78258434820c0904a080bac1a42040103908190404521c0902a0816fc14f20c11000082c9c06621a010d3c87c241b6a0a050497828b4396200fe80d5c06ac072203dd0eee820841ef208e903bc803a40d5a002106ac86de433820b790fb482704175a0acb002d818ac3efa00068315c18ac3efa039e84cdc05041b020d0d0ed242d2e0c520b4a8563c2684372208d905638770434421c19006c8266c1d620b29060c819e433a101bf85b8839e2148f06b904df4137e13d204de84dfc35b41be20e8904df87ca40cba0a4700df80dfc00e719f50327801ca037f01bf01bf817f433ea09df008340dfe1882037f01c882084338209c1000382e040736045a81bfc2e4436521dd1037780dfc08b501bf80a0836043b321f110628836640a060b630040822041a8201bf04ef82572148f0a470267819cc0f310a47833982162099f06730ccc83e64099e07a705238277c1ed909bf8e2c827a4137e047702f381d2c33320f9903cc800640ede0557014341d2e046e0b6302af81d2c0ed7076b009b8083a08ef0477026f8154c012202c283bbc1d2c0eed04df8ccc8137a05870553011386c0405420881032083504154202c303c38169a08ef1f11028181e64010204a10440810041a820b210161804dc0f0e095c82a9c137c0e96055304d481dde0eee04770cae41e1e33ea08c282a9c154c0f0e062902ffc17fc3f69078783b7804dc0bfe09fc82a9c67d419fa055303b74137e1f32085903b7803bc026e0f6d0cfa8137a137f0a19010c8001c078209c106428770407220885037882e443ba209bf03c38026c08260f9903b7803bc0dde013702a54104e0e961b410ec08104c0ede013700458171c1576042e84f7c7ca401de09ef02c942d5e16ae1d25050c80864000e051d05008080407820a5504e0878843b8207b901c886884014a06f10e0c87d7417221dd1049087ca40145035381368102a0e4f07270fda4028e02820d8100518092438921d9901c087c443932013906288366400b200810250836c411020401039083504164204210288837c406a6007f04e4807a4026e06868051c33f402820d81005183d040e82029902cc83d74360204210440810041a8204a106f88027c1592078301034028e1be21cfd03b7807a4014619fd02ab80efc0afa02af039582aec06c609df01a14028e0146047b009b827bc0566008b0cfe8222c0afa04a30c7e42d5e08da0b5702fe82bf43e5219fd03be805041b020a0702ef83d040e82009106f882c04013e) (ReplayFast.packedGroup 6 0xd3906ec87ef418721e3904f481b141be2004b006983cf4150206ab040580bea0d5706ab02d94034e0032073d0069825b4083d00d380698107e083e02ec81dbc35b41be21d8106c081f84076e033901cc873143a720cc504d4866a4179204c504f480ac410b205e705b1865741266079e85b1c25b4103503b780a081f84076e04f9046286d64018a1f11071c87d1416c6063704ae42d8e12da0b63040d40ede35fa03b6840dc67d4103503b78da0876041bfa03b7017e828ba1037081b0011428be0fc20a2f0048828e4330a09e9015886664100e023700ae825b433ea081b000382c1c07820a5504e08788402f61dc103dc80e4434420b5702b5428be19fa0677809f80afe1efa0c41030080afc02da1b05058280af4060a0bbd0e8282c640cee1c5902e881414145e097302e9809b40e05097386b6825ca0cef0e890158819dc1a0a0019033f823b40ba6096d0cfa8297c11060504833fc38a411c50677833b819fc10b605d301338141413d20872815fc0ac402d61c59015f827a40d9e1c85003880c0416a60e2902d88102c37b2037302d98269a081709fd04b68102c000e03c104e0878843b8203910d108029417220921052980d8c16f90b53828e82d4c0bfa096d032381fb400fa099f045383ca415fd0b5383818397416a61bd9012d41b3e0d9e1bd904b68015c1042039105c883a2411c601428367c1b3c1d1208e304fe867d404da064704cb8291a11c705fd042d8238a0d9f0a19010c8001c07820a5504e0832143c421dc103dc80e44110a1a21005281bc43eba0b910ee8824840d9e063782fe818da057f02bf054d405ae02d60046831bc3a240e07085b0381405ae02d6063703458653435ca0097034180e443ce21dd107448248c1ada0a9b0cfa80d1c061e03868345c1a2c145e07ba831bc3a240c6e0a9b0d72867d43ef2016f0e5086904128208810200819043542080102a086424056e01e9053f8261c0e760814831bc642414d60636840bc28c4134207e100cc87a64010a1cd9049283a640562081707f6825b404da19f503078257c0c8d060f800380f043b8200a50e0c8183c1b921f7905ab87f2432aa0133014d4205e102e04d904f48247c10ee06b6848fc1474123e0052842dc2bf410b6070504378686413d20ac7043141c0e1c5208e385188268411c601990f4c8021439b20599009c87ff43eaa0703034c81f7c03d21b1906f880ac4066600bb072e818243e0a03ab02018136411b60a92805dc35b4017603ab000381364078208db035b823ca06671d1907fe81464088200570c90810d43b8207b90e0c818541c0a06050d0280ccc075604d9046d81adc0efd0333832481454374a03330029808d4188a1c5904f481dbc09b20a0502c5804dc3e0a05590226806fa11c70afd047141cee0c8e073a8471c05041b0208e303618228c0f2602b106f880c0c343209e90563404de026e05ef033386a8410d21f310440834840e42199105708748400a208110291827dc1422026b0001404de026e0ba10dd0835040e620c0103fe80bdc11020d21020081c8412a20b8501148650438120003029141e4e1be202b103c981d1c148e00f301818100c04b21cf9000c81824053d00f3850c80864000e0403007941b0e03d206c3030586e4417221dc101c8837040242082104e080bbc38b209e906f8823ac11ce064300038191c0c1202b10181873e40806076e8177c0bbc06be025702078029c012e00070f948180c0c120df101fd80ac408b6022f020182df211c70c41030086c14160a0a390182874141a0a00190471837c403ce050504f482b1c0a09040383148100a00070ce10001427de19c209f68201c6d043b02016f0e508258434820c0904a0822041a42040103908190410c2190504a88241401020b850114879a4008a08010f3a865043812010502a08100c36821d8106c081f8416c20bf10544868043e120b15047d8338413e21cb10cc08000404c2197d0249866c437fa1f8507e08148c17fa0d8504cd80a0204b700570d7283fb404b603d685a9c2d4c0c8d0aff810a82a0435020aff00f58022c3e82000f00604096e00ae025b041041c8e0fc207eb01024191e1ada040a80f5c6d0402c204e90440819041c2a1aa10d80873a403d607b10c98867c43df20647043a4102e103601e90205802ec3a7209a90cd482f240a7206f9062c80ac40fd6045906f881c8c38b209e9042c80f4c0eed00bb815886bf402820d81005d813e404921c490dac87c44027207eb04e4837c414ee07230e2c827a40f32026d04ae818ea14ef0e29053b402ee028200bb0d6480d440122059903f58048a017700bb017e81fba0f5f1b41078481fac3f3100bb835c837c4146209a1005d8176403321e990c9c824e40f5e03ab818180eaa0f5f04d904f481adc0f5d00bb8da08760401761b410ec0808ac1e120491044880cfc3fd206330119408ae0e461c59017e808aa08170a3104d0810140e7202310e18808e435320a9904ec80a64393207eb015886e6404da1f6d020580c0c1732019b02c38185a1037077d0d7e8206c0af6030f86f880ac4061e042703f58232a061f07ef0187865b4155e04b082bdc17640fd60e98840dc1ae41036057b03a1876041b020df1015880b2c07321cc505e481be418b2195d046181d4a05971d8100a08360405961b4103fb82d4436b207d700f741fde05fa1b4104df81fdc3e220df904ae815cc118607470121829ca0fef1b41074481fdc38b2047f0f6a867e413f205ff02d5411fe31fa047e8323c66d414a1057b82fe86d043b0202b10714815ec16a21ca90e88864e406a21b5900f9415ee1be2057b049980bf402820d81052387de400920647004982bf43682016f0e508258434820941044083484080206410d5082184360205f90f34820040a8208af0cfc827e41f320017045f424ce179206f9062c80c7a1037081b0e9c82f240a7206f9062c80ac412660df1018f424ce32ba08c30fbc824ca063f0e29052380c7a10371b410ec08206c1e1204910448802443e2202ff015887ed40db5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6730e4a803b4056208168339c19cc0562081702434213e0fc2084f027a86b14130a092500d181ae40fc202b1032d82374090e030a8427c213c1c4a1cd9054d81ae4103702b1040d4213e36821d8104278124411221a39049c827141ada02b103f581ebc0e4e01b302af807a4120e1fb507148074c116e1909003983e62120f0907008141c9e0ad21c950393406ce13d201028427c213c0a1602b100d982a6a10d702b1032d41e9e18821c3d07a281e9a102f0e29040b4206e0cb6081a80d9c196c12050817817e81fac102e01b30d768695410d6048702f3803b20367057d03f0806cc3f7a013e80d9c3104027e0a7d00d9404fe0cb6013e840bc1f841a4a0925066c83a640cb608168481c121c1205013f82438240c027d081b830c8206c38b9065b82fe838a402820d8103f08196c15720f4103a080d440b320ec50e2880744330a0ac901138740411c601fa8113c089c0f6e1b0102108220408020d410790817dc11c6056900cb807a400d5065b8d7e80df40cb5006b80a086b2419720351004881c1402ba055f00354179e0fc205fd02f38211c19720705015f86612108f07e10219876241b120bc90fec83f64120505e783f083c141e7202bf0fa2410ce0c0207e1021980c2c3dea04b9045c87ce41dea1c9502f3410ce0c0207e103ce86714138a1ec50481813d20617030b040dc78941c4a0625040d40c2e0abe1c95009f4240e13fa1c95040b8240c0abe003901854205e0bb208168243c121c10be043302dd8211c104e081703ed4240e18821c3d0ef680afe392a055e83edc1f6c057d08178ff6834940c7a08168185c186410350b4b8c8482d2a102f081701854206e0fc205ed040d87dd204c71c9501368157a0f4f041d03d342a6e0fd60ac9015882a6a0f4f0a3103f0872f4197a1e850742833140d0a1a85006281e9c0ad207eb0cee83da4392a0a5d0ef680ac41c520263048187e840c82006100c941e9e1be21f290459867740abe026d0ef680ac40f4d010382af807a405620633008142d2e188202b105a5829f435da0ebd040980bb4392a031e85a5c2a6c169603b7006d838640c32081b8cf687254057d00db83ed8036c0bcd03b78620870f4083a1a1d0ef68725401b603b6818fc157c01b50b4b871482d2a0bcf08fd015f8157c1729080f83f083bd409ea1f7501db808120abf1f7d01dbc1f84076e055f019c874e4198a0d390cd482f24098a06f9062c837c4101e0d6d01588179c063e081b0cae4157e15fa014103f08157c35920ab901a886a1401220c39051c866140a6e199906f8835b40562080704df819fa100f096d0403805720cff067f00ae808dc16c5055f81588157c1be20dfd00f9804fc3bfa0677040786bf405fa1b410ec0805ac0922089103298191c390a0a6b0cfa80dfc115506778d1c86ce4107202be80f9c6d043b0207e10fa882d4439521d1101ec807cc3589055f856283ca4058a055f05fc835a40e7a043d033b40ede14620c4103f087164076e1c390f7680f643bb2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x30a8391c1ae40e4507a783f0832e409720fd9079c83bd41be207a7003b821dc01d9086b84d0821ac102e1a7d00fa832e4083a1aed07ec83ce4118e00ed06f88142c34aa05bb02194205e102e1e1901314205e0efa0a31040b807b41bb20c390f1c8231c0a160ebd042f8157a102f07e1040b87d143fb2092503f081fac101e020504638209a102f067b021c86a14018a081706f8817f4116609030cee422ce014208b2840bc205c3bd9086b83f087a1407b202390d62812e40cf70df1033d4205e0fc208c7021c8376413b200390fec83f64102d026386f88098a102f0df1040b4231e1be2077d0463832e4350a0c3904354098e0fc20ded02f6819ec3ee908b384598098a0cf7067b07128109400721cd9038283c140fd6081a833dc6d040cf6000502d482ce43ff2078e833dc2bf404c71b41040b80c9416a2193903f580ae40562065b0131879b2102f0141040b86b24012205990435805740fd602630564421ae0fd6086a840bc205c05fa07ea840bc6d043b020817078481244112209390fcc81e9c0cf61fb50e4a818cc0abd067b8714819ec10c20bf102b48157c0c450817840b815f405fa090302db8196a102f07a7025880ac4102e090283d3c1f840f4e084f0e1c80f643bb21fbd0d76817cc0d72090301834213e0fc2084f02d482ce4084a0745005c81e3e0fd60ff903c78725410d60b6c83c7c157c0562065b03c74213e134207e10427827d434fa04b9045c83bd412a606b905a58134c003a) (ReplayFast.packedGroup 2 0x10d707e1043581ce41e8a1dd90cd481d140172067a8435c76040fc2086b0e1c816041d0a1a9904c2822e40cf5086b8e7e821ac0efa0dfd0efe81f840f4e0925066c819ea0f4f07a7057e81f840cf61985027a87f640fc20723010280ac41be207e1032d82374104e)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x4002000002000000000002020000042080020020100102020000, 0x4002001002000000000002020000042080020020100101020000, 0x4002001002000000000002020000042080020010100100020000]
private def outputSlots : List Nat := [499, 1179, 1077]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat}
    (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w)
    (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56))
    (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 44, 53, 65, 79, 85, 90, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h44, h53, h65, h79, h85, h90, h113, h121, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b22 b26 b32 b39 b42 b45 b56 b60 b84 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b16 : f 16 = false) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 32, 44, 53, 65, 79, 85, 90, 113, 121, 169, 180, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h32, h44, h53, h65, h79, h85, h90, h113, h121, h169, h180, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b22 b26 b32 b39 b42 b45 b56 b60 b84 b90 b96 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 44, 52, 65, 79, 85, 90, 113, 121, 169, 180, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h44, h52, h65, h79, h85, h90, h113, h121, h169, h180, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| pos 16 ||| pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b26 b32 b39 b42 b45 b56 b60 b84 b90 b96 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)
