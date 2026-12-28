import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,false,true),(11,false,true),(31,true,true),(31,false,true),(59,false,true),(59,true,false),(3,true,false),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(11,false,true),(31,true,true),(31,false,true),(59,false,true),(59,true,false),(3,true,false),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 738254851) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341837570051) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44532435656719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015049) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109330011298504329281668)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454287)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952352403462) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131404458745999)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))))) (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841239) (leaf 135802505322675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 1646665) (leaf 128106595131529))) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 44535388872717) (leaf 100344827939109294114947140))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 114912724033677))) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 52232238784527) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 131406606491847) (leaf 122609439662223))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843418129)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 114912858317001) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 48933972369429) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 65426915254355))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 136904298930391))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418591) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930162520101) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 1908841) (leaf 62129454243881))) (.fork (leaf 62129454227497) (.fork (leaf 136904835915977) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856913489))) (.fork (leaf 62129722695761) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210959)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4342033) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4342047) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4211019) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4227413) (leaf 4260183)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349))) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 4260207)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4260215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4358527) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4555173) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4489649) (leaf 4506033))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4473303))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 9866182672) (leaf 10939924496)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13691543628)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 12550766636))) (.fork (leaf 13087637548) (.fork (leaf 123156845821996) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 13087703092))) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13691740236))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13691805772) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 15772254284) (.fork (leaf 16309125196) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235)))))) (.fork (.fork (.fork (.fork (leaf 97) (leaf 469803011)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))) (.fork (leaf 2348965891) (.fork (leaf 11545744547843) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 12645390409731) (leaf 21442020302851))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 117877573070759544562450567)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 24740957888517) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136398098442))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293082253) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 88520417992841)))))) (.fork (.fork (.fork (.fork (leaf 97316510998665) (leaf 114910844559497)) (.fork (leaf 45631544647683) (.fork (leaf 98416693764227) (leaf 46731190542357)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 84022336846697872777953286))) (.fork (leaf 1253401) (.fork (leaf 48930482233365) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 18143888236557) (.fork (leaf 15944730714125) (leaf 51129237069837))) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 35736342749209))) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 125905692565637) (.fork (leaf 100617059360903) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 31338833174565) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 130304007577765) (.fork (leaf 61026049810471) (leaf 61027123585063))) (.fork (leaf 61026049777679) (.fork (leaf 62126769446957) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 134702322573477) (leaf 34638307680295))) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 35737953443865)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 134200063987519584241811612) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 12953575585) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559201) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 127008023109831))))) (.fork (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 44535120453701))) (.fork (leaf 57730333810761) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 59928551710789) (leaf 59929625469003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 59929625468941) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 61029271330887))) (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 122609573945547) (.fork (leaf 131406606508239) (leaf 122609573945487))) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 123709085573325) (leaf 114912858316945))) (.fork (leaf 140244250521373594038632592) (.fork (leaf 102158438020455122562727954) (leaf 51132995625029)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 65426781003847) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 48934106505241) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 51132995575837))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 105785658228184424664121374) (leaf 123710025162911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 16309330147))) (.fork (leaf 16309346531) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 61029942616163) (leaf 61029808365639))) (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129453998121) (leaf 147497805479605312215908520))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 148706731317236538923385004))) (.fork (leaf 140203773452495) (.fork (leaf 62129856946257) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 112434676557187077582389300) (leaf 139104664461493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 16980599003) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 16846119099) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 139105067245757) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 4227333))) (.fork (leaf 4260103) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4227361) (leaf 4292897))))) (.fork (.fork (.fork (leaf 4276517) (.fork (leaf 4358441) (leaf 4292909))) (.fork (leaf 4276531) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4292939) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4342097) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4243797) (leaf 4342101))))) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973))) (.fork (leaf 4211055) (.fork (leaf 4292975) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4325755)) (.fork (leaf 4505987) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4473225) (leaf 4424077))) (.fork (leaf 4424093) (.fork (leaf 4489629) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407751))) (.fork (leaf 4473287) (.fork (leaf 4506059) (leaf 4489681)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4424157) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 483339)) (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 9663832080))) (.fork (leaf 9663963152) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 116557896908816)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 9664618512) (leaf 11543085075))) (.fork (leaf 483347) (.fork (leaf 548883) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 876563)))) (.fork (.fork (leaf 942099) (.fork (leaf 11543085091) (leaf 11677319203))) (.fork (leaf 12080021539) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 14227767331) (leaf 95669054717996))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 11543666732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 11677491246)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 11677884462))) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 12214689846)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 548923)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 876603) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (.fork (leaf 876611) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 116561923440716) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 14227955796)) (.fork (leaf 14228021332) (.fork (leaf 37716295688) (leaf 38387613732)))) (.fork (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39595999320))) (.fork (leaf 39730249820) (.fork (leaf 39998783592) (leaf 40133034092))))) (.fork (.fork (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879))) (.fork (leaf 5128809) (.fork (leaf 5210739) (leaf 5292669)))) (.fork (.fork (leaf 44162933309) (.fork (leaf 5472915) (leaf 5554845))) (.fork (leaf 5636775) (.fork (leaf 46981849669) (leaf 5817021)))))) (.fork (.fork (.fork (.fork (leaf 5898951) (leaf 48458424905)) (.fork (leaf 5980881) (.fork (leaf 5997267) (leaf 6062811)))) (.fork (.fork (leaf 6079197) (.fork (leaf 50471936591) (leaf 50606170703))) (.fork (leaf 6243057) (.fork (leaf 51277341265) (leaf 6259443))))) (.fork (.fork (.fork (leaf 6324987) (.fork (leaf 6341373) (leaf 6406917))) (.fork (leaf 52619682389) (.fork (leaf 6423303) (leaf 6349397)))) (.fork (.fork (leaf 53290852951) (.fork (leaf 6505233) (leaf 6431319))) (.fork (leaf 6587163) (.fork (leaf 6669093) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 40, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 4 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 36, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩, ⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩, ⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scPropC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3507d541ea80eab0daa05aa80d50755706aa02aa86550255601541e55072a032af0d2a052a8095071560c540455042a002ae1f940f9503ca0dcac1728072a1d95e0d9405950cca04cac03283d2a0e940695c3528152a02941c958325012541128012bc3e281e2a07141b1582c500c543a281a2b8145064541228022b0f0a070a81857c3428142a02141c158305010541028002b87f903f940fc837cb05f201f287790379781790679413c803cb0f72077281b906b970572017287390339604e408e50072f0fb207b281d906d960b6403650eb206b2e0564196504b200b2c3cc81cca06641a65e0a6402650e320632c08c810ca00641fa5c1f480f4a1ba40ba580e9076941b4bf02d20cd28269006961ea40ea503520d52e0aa402a50e520652c0948114a00a41f25e0f2407250d920592c06483a4a0d240525c3248124a01241e25838901894344bc1448044a1c240c2581090209400483f8b83f101f143788178b01e20ee283710171786710271403883d8b0762036286b102b1701620e6283310131608c400c50fa2f83d101d143688168b01a20ea28351015170ca204a28051079160e4406450d220522f01220e22831101116084400450fc207c2e07841b8505c201c2c3b081b0a0585e1984098500c20f42c1d080d0a1a840a85c0508390a0c8404858221002143e0b83c101c143608160b01820e828341014170482008287810381606041a050502fe02041c0506020202c1008000a1ff80ff9c0ff037f20bf803f9877e037e40bf033f3c13f003f21ef80ef981be06be415f005f3873e033e409f011f3007c0fbc83de781de06de416f006f30ebc06bc815e065e704bc00bc879e039e606781a79053c013cf0e3c063c811e021e600781fb907dc03dce1bb80bb901dc0edcc1b700b7219b9f04dc00dc87ae03ae606b81ab9055c015ce1cb80cb9025c045cc01703e720f380739e1b380b39019c0e9cc1a700a7219380939c02703c720e380639868e028e40473c3870187204380839800e07f641fb00fb386f602f6407b03bb306ec02ec867602767807607b641db00db30d6c056c80b607367066c026c8236003661f580f5903acfc36b016b203581d5983560156432b012b38056079641cb00cb30d2c052c80960716783160116410b000b30fcc07cc81e606e6705cc01cc8766036660598199904ccf00cc0f4c83a601a661a980a99014c0e4ce0c980499044c004cc3e301e3207181b19e0b1803190e8c068cc0a30323209180119c3c301c3206181a198286008643833e0c180419040c000cc3fd01fd207e81be9c17d007d21de80de9817a067a413d003d3c3dd01dd206e81ae982ba00ba439d019d3813a023a401d03ed307b403b486da782da00da43ad01ad302b40cb4825a005a70f340734819a069a60a6802690e34e0c68046904340034c3f501f5207a81ba9c175007521da80da9816a066a41353fc03503d520ea806a986aa02aa405503953832a012a4115001530f94079481ca06ca782ca00ca43a501a5302940c94824a004a70f140714818a068a60a2802290e14f06140214820a000a61fc80fc903e40de4e0bc803c90ee406e4c0b90339209c801c9e1ec80ec903640d64c159005921cc80cc9c0990119200c81f4983d201d243693e0b4803490ea406a4c0a90329209480149c3c901c9206481a4982920092438901893c0890109200481f8983e201e243710171380e2076241b100b130cc404c48062787a203a240d1035130544014487220322702440444802207c260f0807090d840584f01840e848342014261908090900840f04e0e0806090d040504c041038120c09f81020202400103fe307f803f886fc02fc701f80ef8837c017c619f009f100f80f78f0778037886bc02bc602f01cf106780278e08f000f10fb807b8c0ee036e20b71e03701d7106b802b8c32e012e201701e71c1ce00ce21a700a71809c071c418e008e3c10e000e21fb00fb181ec06ec417600763876c036c40b60336304d800d887ac7c1d600d621ab00ab180ac072c419600963822c002c43e601e6303980d9882cc00cc7874c034c40a60326304980098878c038c703180d18828c008c61c300c310218f0418001887f403f4607d01bd105e801e8e1dd00dd102e80ce8c13a003a21ed1c1da00da21ad00ad180b40734419a009a38234003443ea01ea303a80da882d47f01a80ea88354015461950095100a80f28e0e5006510d280528c04a038a20c500451e085000510fc807c8c0f2037220b900391c3b201b22059019918264006443d23c1d200d221a900a9180a407244192009238224002443e201e2303880d8882c400c478744034440a2032230488008887840384703080d088284008461c100c110208f8204000443fc01fc303f00df082f800f870ef006f081780678609e001e10f700770f03700d7082b800b861ce00ce102700470e00e01f6107b003b0c36c016c20361e1d600d6102b00cb0c12c002c21e600e61c0cc034c20a60026187180318408c010c3c00c03f420fa007a186e802e8407403b438368016843340134300d00f5083a87e06a01aa105500150c3940194204a008a1c01403e420f20072186c802c8406403a43c1a400a42192009218048078841c400c43868802884044038430610021082087800807f041f800f830de005e080f00770706e002e086700270601c01ec107600360f0d60056080b0073060cc004c104600060e1f400f4103a00da0c168006821d41f06a002a086500250601401e4107200320e1a400a4101200e20c1880088208400041e1f800f8103c00dc0c170007021d800d81c0b0033020980018187a003a040d03c3500150202801c818320012041100010387c003c040e0036030580018087407068002808240004061e000e0103000d00e0a0002010e000600c080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13248f72c32b43cc916e586e585124146112e5846c8354c34520eca8c72c322c146110e5856d82f9a3ecb095306ad8336c16b60adb06ab8295c2cd1116587a4822e23ccb1e850500827743f4a08b5065a87f6230cb1ce904934419619060bdc8fd2c28041e1216250549844941992172507f18214c3ef2099705ad8236c1ab60a470460834641c8917258e9282b6c2e0913258ddc8398a3a4b09dd05f3842141b7911258b2882b6c2101162584a9865142d8a1651056e8411415b60f67047383f8c1b2e0b5b046d8604410ae0b570b3445b1613ba0953044e83f4c10ae0a5705ad82b6c088e0e9705f3836f41fc614048ca2c277412a60fdd04c984114113a0fd3084282b6c14ad104584a98594415ba0adb07b38714416b60be3042b83f4a3d0b0e710684873e423c20dba8e42c2d6c1f8d1485852b85c141fa5108586cb87c1615060c528b82c339c27d11b05854983f4a260b1db90ddc474161ca6171907d183a641a360df30d02c24ac1d36110106a94501614020f0904ee8254c113a0cc90722834641afa08c107c98336c15260adb052b83f4a39f30a0104ee823a41dd20f848fbcc3c2413ba044707b383a5c15ba0a530664835f41c891679844e867c234f30f0904a98252416520a5d069883f4c163a0d908ddcc394c1ae615608edcc3a6c1b360df3050583b2c3b920be9066c44ae616b60ba705e6452e610a60dc50522442e63fd20d3a8f9cc3a8c1d4e04170c2c44ce6348209f50a9cc2b6c164d193985638371c178e0b5b076d8376c18f60d3b07738760220730f9d07e947f661e1209ed04fa8249c1e4e0b5b076d831ec1f760d090484839c43d311cd98f448337229b31b59059a877a4178a0be3042946d6612a60de506c283f4c1526085288acc254c14a60c53069982ecc1fa51c59868486a243481185985e183e3220b308c10688825222f330a0107ad8291c11820dc104e083e122333089d07e947a661de209488b4cc42a41cc51a99863e837ac17d60df307f983a6c163618288b8cc4da41db91b1985ad82e9a26330b09075482aa41511191984dd82d6c128d1e198f60824222c330edd07298360c17060fa28a0cc6ca41101181985058372a20330c9905a247fa61db60ae68bf4c2b7421220fd289f4c217419b91de987848254c152a0e9504a483f4c1af60ddb04ab473a616b608568a74c394c17960e9b056c85da619860d528db4c4d041c5513698f5482f741f4610a90475445a614160dcb066c459a619660fd28d34c1004262208808e34c24141c49146986ad8336c16b60adb07b38295c318113a9856c864023b530fff07d682dda33530df30a94446a61eca0e328f54c394c1a4619610a488354a3953092b047586584177110a986f98346a3e530cdb046045ca61be60eca8d94c386419b1132987f98272c19b1152987658336232530949059a85b4418f51629856d8336a34530df3074d448a61aa60b0b05cd450a61be6092a8c14c3e8c20530d2306a947f2614160aea8be4c27741efa0cfd0659477260802040b06e5847262bc208808f64c2474169116c9847582f72359309dd07da83fd413ea1e490481836f23e930c8b04c5837cc161608eb074d8326c37c111498761822e23c9309dd07fa827d414fa08cd06264512614160e8a8c24c254c1d4617108fc4c270c19651789869d849c41db60b1d0ac4c2b9c15b9198984a4828a41a611e89856e82c7433e11a89856d82eea25130f2104584722612a60c7b06bd82d6c1bb60ac707b38255c166a0add066e82c742fa11e09878483ca437a20b35058e82f1c15ba0ddb077347fc617ba0b43073146fc61cc613f186e58282c1e3515f18ea08252233e3085d07e9447c61e120953073d8271c19ce0a570b288252419ba0f29052e82cd426e308b307e9475c61c3e0c91043f465c61e720add0f38c6784160d1671856d8271c1669127187848254c14760d3b05ad83b6c18f608570573825241fa60a5d066e446c615b20bb88f58c2b6c2ca116b1850082774116a0ab5071f83c7415ba1c91042645cc611b60ea68d98c3c2412a61ad1056e83374163a1bd104a4831ec1af60b5b06ed82b1c12ae0b350be8c29cc1fa51bd187848254c14ba0f2907e982cd410ae16d185ad82b1a35a314d1078444b4615b60ce68e68c29741fa514d187b382b9c1dce0b5b076d8376c18f60d3b05e3825241e620d29059a4594619ce0a570b0082b7238a309dd05f38365c1b7a1f9184298380c14a51b9184bc8341c3b230b5b06434564608020b0906b082d841fa11691872985d042ac20e628e48c67841d4d149185758282c1b351091842b87c4616b60f668b88c24cc17851b11821983f4a26230edd0729827cc242216608888c3b741ca60d8b0ed0848461be60d8305c187202302309dd053e82df414a517e1878a836e237c317410d7044f8608021a01058445786153208d88cf0c236c11cd11e1846d8291a3dc30b5b06ad8230235c30edd072987d841706196108608354a3ec30edd07298218c14c60d830ab0c2dcc1aa51961876e8394c17061d208b30c3b741ca609f302058342c1be60a0b05858346c1b3609eb0850476861dba0e5306c583e2c18960df3050582c2c1a360aeb05cd842862e820d5305b98430414c61d21871182f722a430b0904ef82a2222430b0907ff82b7c15111a21851882b0419b11c2185ce8337228430cdd056e8408618ba0f1d04a445f061e120ba90634825223b830aa90628810c233830ea905f0828c23d8309bb05dd82d6c15b608570673863062c020cdc8860c2dcc1a860e628ba0c35cc1a460a6289a0c3fcc16351d4185ad831ea2a830bdd0440827ac16160d0a8b20c332415b91a41852b858042f011c4185008336c177608c106f8824222f03093b073d8339c3b030cb1045883c2419ba0add059483b241291128185ad8356a39030d1b0431452061eca0f25046a4420614020cdb05dd824241a120df10a80c25c411811901857c826e222030f15069183ee22c03180104a94680611020a8902058282c1f151801847982bcc1fa5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x857052b8255c16b60adb06ed826ec19b60d7b068482424211708c104f885c2e14e209488d85c3c2412a60fad0e2c8528c34e6146307e9827c41f3a11428e05c2fc41181140b868485944199211f08ff9c277417ce0d9709f9c36f43be70c53073e8214a33e70b750460447ce134208c08f79c3b1410aa0cc48d79c2d6c137512f386cd8354a39e709f30205837cc14160d1b0a568398a36e709f30ab98102a3ae70e130201455ce1be60a0b068d8366c37720a628d39c5e04351209088e39c288c12460d53076e83a6c1b360df305058346c15d61ff08cd9c2804121208a904dd833443dc112b38768839e239670bdd02118298a31670edd07298248c14460d53086082f723a6708d90ee1864ce1b320bdc8899c33743c6712b907b3458ce1a8a08d48d19c26841f99123384ee87f4c12a51433878483a5c37a615f08fe9c358c16c608528de9c3c241b2e0f97056d8376c19ce087b066e824a4121112d384298314c1cfa04128c69c254c11260db3072c83de236a7106306a944d4e14020b3b04dd8341c1a121c53059c83f0416e1125386c98214a38a70a0104e082dc230a70a0107848356c18f608c104a482bc412120bbb056d8271c19ce0b3507948337239270f09068382c1c16b608db063d836ec1d8e09490e9e8242232270f0905f28404c1e720b07046d836ec11ce18138b208342220270f0907a483b241a120add096882eea2bc70a0d05e64678e1e1209dd045e832f41de60ded0bc082b6c19b60bbb04848342439fa1463051d834ec16b60edb063d82b9c2a7a09488931c73f412111c6385148252228c70f0907a484b0a20c708c3073147e8e14020981059782f941dca0b710e2c4668e12a60d3b093883b6c116615888951c236c1eb51ca382098214a2947085704ab82d6c1bb60a3b07b3835ec3b011d2384a9836541b660bb304bc833743e220c868911c215c14ae095705ad82b6c1bb60a3b066d835ec33f91dc3850c833622b870e53049583a6c1aa60d23078a82ee225870cc90abe832c229871a9907294630e340a0e528861c2c241ca60c65070246d0e22d20f1a89a1c100416120eb106d88221222870949066e87c4418f51a43877c82d62248717810b148420a2887089505444610e12a609c7052b8680c16691b83878487224129209950f0487cf223070e53049583a6c2ef91a83874d8354a25070e9b0e41c42a414c51483873186da4087110838500822c42bba0e51046044c0e18f60d7b05ad8376c1ece09570b01c736412a51a0387f283f4a24070d1b07314700e14ae140388cc85942300709c9059a4400e1be208c08ffec3fcc139517fd87f982aaa37fb0a010750832841ef115fd87d58235233fb0a010784822c419620e5106a88416239fb0a010458832c4194209c1046045df61aa61b7d869185f8226fb13190518475f619220cb08abec34ec3fd20adc88bec394c11aa1e5d06dc469f614020909068482bc42a01187d86fe82f7220fb0d21021847ef6263204308bdec230415e208d10454476f61da208a88adec22c416f211bd8ec8828ea3d7b04130e2845af61e1211f1056d82eec12120929071487cf619ba0b3507738376c178d1d3d871482cd22a7b0929066e464f616120d8b0cae8314415111a3d87848356c19b60b5b056d826ec1ece0e7b06848623415b91ddd847e8370a2bbb0b110658467761a121a890b2847b7612a60c7b053d82d6c11b60ac707b38231c166a0cdd053982e5226bb196107d1475761dae0ff9049b465761796092b09d4479761a460ae506a9469762c6a1ccd0a2e47176322a1d148a2ec5b341401185d848882b0c2b3a0be90816833641eaa1bf08acec1004243a0a3107aa8398c1a36181d078d4727613760bbb043d82d6c15b60ddb04f38215c19ce0f970c6a4647608020b0904f98362c343b17e504404487608020c8b0745860761be60a0b04f98372c3d691bed88868236227db0c8b07458262c1be60a0b0585823ac1d360dcb064d86ee431db0edd0e8a8336437ca0a6309b6c23641f7a0bfd05ee465b61a2a0d5288b6c249c164e0f2705ad82b6c1db609e7042b8339c172e18d48bd6c362c1f160df3050583b2c15d61d15066c47ab6198604388b56c1004110213e10e6a827ca295b0d9b0ddc462b61a9209488856c27cc08160d0b06f98282c16160d1b06cd827ac37721ff08b16c3b7419161be506f982d0c2d91182d8d1082202205b0be907f085b9419b11bcd84ee8276c211a0ddb074182a0c3d9b0fe706de45b361bda158d0d7a82302399b0a0107848277412a608e90774837b43d0a0949063d829ec1af60b5b046d8376c1376044707b382aec12ae090902228337408120be3081c456361e120d5b066d82d6c15b609bb073d859441a12188d866482522211b0d5b066d851a416b60adb074b8295c22b216508886c10041dba099906cc8220413e60d0b06f982c2c1d9609eb0e8a86dd227eb09ab06d5837cc1fe60ecb06758745411b11af5883a86ad225eb08d90b94853d61e5609ab050282d123eeb1375020045dd628520eca8dbac6e5419b11375867583bac13d60ff3048582c2c1b5608ab06858281411020cf105a2441d632aa1fb587848254c13761ec105ad831ec10ae167904a447ad611020999046c46ad61e121651056e82b6c1ece08e707c382d6c11b60d05063d82dec2f32094906b8837222c6b0a01078485e5412920c7b053d839ec1af60b5b046d82b6c1bb609bb02238351c19b609570f2a8655411811cd586f98284431c918d584ee83bb415ba0cdd08ac84d5615060e8306de455561fc60dbc8caac37b412e20d088f2ac280413ba09530474833a41dd20445051282f8c3609179586f687b92372b0fe905ee44e561b160f8b06f98282c1d96040b0b4ac2364352b0401076e83a642bc2141905ee4425613260dbc8f8ac2f7432c20f9907dc44c561e860bdc8e8ac3b74110610648c8ac2c2c13d511158729823ac15d60df305058346c1b3617410bb485a423fcb0be9044045f961f220a888df2c322c13160df3058583a6c1936) (ReplayFast.packedGroup 6 0x354184ee83a34131a0cb306f182e4c1b7a0b0306fa4d9061ffe0ab3074a8365418be0f1f07928326411b20ecb06e5837cc141608eb074d83c6c35c1378185848254c1ffe0b051b4082f8c1fa60e9506ca8317c1e3e1111054482294193208f1097a4da06148a14b906824ea0613ba0953075183ce412720b330eee4d20610f20dd89240c367413653881863e83a140836090b07554fc061fe6085a9780c71cc1ca5370184a9831ec1af60b5b06ed83d9c12ae0cdd056e8217426e1390187428a40626520aaa9880c1024121121018500837c41d420d7905ca4980612a609bb05dd87b0416b60adb05398215c28052401850083c2413ba095306848242414e20e7106648230415ba165106f883d9c15b60b5b075d83c5c1b2e1ff3063d8321c1e8e0c530bdf8280c257e0b5305ca445fe1e1209c705e382b6c1bb60bbb07738604a30ff0f0904648272433b917bf84ee856fc10a60fdd0209456fe1e121ff3097d82b6c1a120cc90d0344afe14020d0904848476c3bf61b3f0650835e2367f0a010750810223a7f0f09062e832b419ba0f67067382d6c15b60ba705dd810b4145209088fefc24741c6517df876e827741ca6095307ff8284c1b4a1c2b08fb83cf4197a0f8307218374c19ee043d07a982bfc2b9e0a5f06898354c1bda0ef30b7787bbc273e0ee5070f8330c1cc60d1b06f9823ac3b35139f878482e7c33de0adb073d8339c263e09490bf7824241b76087b046d8376c162e0f970e5144c7e16120d4905f28387c19860e63068d8226c1be6090b06c5821ac1512091509e745fbe1e120929066e840ec2bdf09ad043f467be1e2e0d970e5147bbe30de0b348b77c28041e120ac707638271c16b608db056d8356c18f60b1705dd8365c1a120909042984fec11820af104a4839c40825186f876e8285416260bdd047582bac20760df30505821fc19160bab068d83e2c1cc60cc3070f854bc173e1481098c8223c175a19e28a97c70bc15b60f07079c837843ae2137d0447470be17760d9706848214c1ce20b850e49834e2279f1481098c85e3a2b9f0f09076e825141bda0ef30b3d837f41ffa0a63068d837cc1b16092b08c782b6c1cf609c709c782cd4142a0a95064a82524113e0d4907dc8548418a2178f844783ab433c5138f866a8443c361e0ef10e474463e17760f1706cb8710437f60d088e47c3c241cf60ce704a482724195a0adc8d87c242413760b5b05c38251c38d1110f87848420413ca0adb073d825241de2090904dd821ec16b60ddb04a383e5c1c4a09850429447de23ae15d7097b45bde1a121577048444bde1ffe18f70779825fa31ef0fff0bbb83bcc16dd177785f683bcc32ed13778d3e839c4129115778e5b83c2232ef0fff05bb83c2412a60fff067983dcc1fa60857052b8255c16b60adb06ed828ec13760d7b068482424296e0b13062f872de30761c408a5bc3b741ca60fff05ee859ec11d60aeb0689840ec1be60a0b06a983efc1d960bab068d83e2c1cc60a3306618287c114a184b0c9383c3a2baf0fff0779827fa23af0edd04ee8394c12a60fff0b8b83af41da609ff06f684e5c17ba08eb06f98346c1cc60a6307598354c11860c7f04d6848cc1b2e1433056d83c7419ce0adc89cbc48cc14020f09074b83e5c16b60ddb06ad831ec10f60d09048482c4c310e0e5e8b8bc2fb41e12095307ff8505c1fda041d04b7825fc11ba0ce7056d8412a282f0a01076e827741ca60fff0edd833a41dd2043705b783e042f8e0aaf06898354c30ce090904dd82eec16b60adb063d8215c11ae08a50a258283c36560bdd06fe83ff414c6146789f88236230cf1e27058983b741ca60bdd047582bac20760df30505831bc1d960bab068d83e2c135a17890731828cc198608a505978612c141e1927898c858cc11b11e27878483a241cda103b0204831bc1d760f1d04d687ac22f8f0b09076e8394c128a1a870b3d837f41ffa0e1305318354c1a36089b0219837cc12160d8b0495821ac270e0a25050a83354192a1de90f4283cbc1a9208af07dc82a241eca0fc9065282352270f094705a382d6c15b609bb0f83834222d0f09e50f4246a1e1212191904924721e113a0cad0b284621e1de20df10d6d47c1e12a60e7b04e38295c1fa60f09077883a54129208c9059a4681e12a609c706738295c166a17d1046e47fee1a1211db048446fee10a613fb84b88104a3bf70a0107848252408120a71055d84a8c118112fb84ee826ec10f60b5b06ed8279c1f2e13f28dbdc27741ab609db05ad8376c1d2e0fe709f9459ee1dba0e5305ee823ac19d60df307f98346c15360a63075983c4a3b770a01078483ffc209619cb056d824ec1cf609c706738295c15ae13ab0684824243bd60b77096d83c3c39fa0dad07df840ec2cb60c5f0460860ee1de2170a881dc3b741ca60d1305898354c17ba08c30b4c823aa23b70a01078482fc421151adb8b858230225b70401050083c242bd61c5b0b2d8230419820a7104408252436e60e290494851aa2cb70fff06f8877ac18bd1c5b876e8394c12a60d1306a9810cc1fa6159b0ecdc2c4c17b9159b82008280416120f0904a983ffc11d60aeb04f5837cc14160b0b05d583e2c1a16131904408330411820af104a4835241ce20cc9046482a24166a091505398520411ba0d9e8ef5c32b43b9515eb850083c24124208c10538825c412920ef10714824a41dba146b05318346c1e360df30505823ac1b960bdd07fe82c4c153e0ca5046c451ae1ca6095307e183acc1ce61b1106a944eae10f616ab06ed82a0c1f2e0c528f55c22cc1d3916ab84ee826ec10f60b5b06ed8279c1f2e0dbd07418314a365708eb0575837cc14160bab068d83e2c1cc60a6307e18632a38570edd074d8366c1be60a0b068d82bac30fa0a628ee5c3c24393a140a8ce5c27741ab609db05ad8376c1d2e0fe709aa8314a31970b0907848394c12a60d53098c810cc14660fd3046a82854122a0e730544829743159144b87d68690230970dad0ebe4412e1b2e1f050ff945e2e1c2a0fb88dc5c28041e12))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9489c5cc3fa41e860c7c985ccf8e417e920b986de821d433e52f3984cc822026e730a010de68ece617420c6104604cce611020b9905ee4f4e613ba3e390825894e614a60bf507fa82c0c19fa0dbc9f1cc4d5413b92e3984ee8254c13260a93151cc36f41bc60fd2911cc3eb432713c3987848dc04129134398200823641332182c941cc216408053039850082774118209a11d744df661e120ef1064a864a257b317fd04e54cf661b321ef291ecc7aac12a53dd9878483a241a923619052a8355416aa3f99186c832b45c3136d986f98282c1d96040b05758946245b30cab0555837cc1fe609f304758272c4a3130d987ff833fc1dfe0b7706e7835bc15be0b3f0ddc83a6c1b360df3050583b2c08160aeb1a8c839c413ca0d0904dd836ec1776087b05ad8236c15b60ddb05c38215c148e09c707cb8de0416693f9984a983ffc125a2e19067f83bfc16ee0dcf06b782b7c167e1bb9074d8366c1be60a0b07658102c15d62d190738827941a1209bb06dd82eec10f613ab05ad8236c15b60ddb05c38215c148e09c707cb82cd41f66368105f183f4a5a330fff1a8cc367c4a330edd1cb48236417320cd9050c82f725c33187f1f344d8661e12095310b482324082a0ac90684826ec1b760fbb043d82d6c11b60edb06ed8356c13ce085705ed83c9c1f2e0fd30500827742756089306de83a0c14a60cfd057e837d41c4219f29374c4b4c13b93ae985fa827d412fa0c749174c394c1aa61ea909414d3a6192a0e5906bc4e3a610ae1b8b05ad82fc41376090897b4c2ab41e1d376984f382f9c1fce0b5b056d8376c13760e7b04ed87fea4ad310ad076e4e5a608020881020c8336242d32a691fa44f9a622fe3e29059a829c44c020d089534c280469520c8105388342413760bbb043d82d6c15b60ddb021d8229c174e085704e383e5c166a26011e548277412a60b5317948224c14e60c7306ca8681c18a60f1d0481828341d5a09d107164f2a6715209529654c2f8c1c8934a986568f8a249531f9104ee4e2a6390e0fd29454c10041dba0a19020c855025e530f0904a982d4c2b7e0fb305d982cd4138e0bc7056d8376c17760ee706848332411b93e29850083c2413ba09530809845fc347a0b350460898041a12090907388332419420df105f88594415ba0adb07b38239c13f60be7078b82a5c16b608db05038321c1e8e0b071d6483f743fe60fb306c94eb2613ba095306de871441e321ebd0499832e416a609d910808340c48013f49850083c2413ba0fff067f83bfc16ee0dcf06b782b7c167e0ef91c8482cd4158e0ec704e38371c16b608db056d83b6c1ab60c7b06438279c10ae0427058b82eec164e16f7069d8342412120c5f0538839c419920f4907b8823041b3e0ca506508268412620f0f1e44824b4165a0fbf04fa82fd4176a0a8306de4f22613ba095307ff8cc2416a61ebd07ee82ef43fe617df06d986ff41e3e2b09870a8b242661309dd04a983f4c46a20fdd05418ed4272130a15050083c241ffe21a10438829c41ce20cc907a48367c4d6209e706f382f9c1fce0b5b046d82b6c1bb60a3b04dd82bec1a0e0927068b83a5c1aae0a87046383e9c1ace0c97073d8381c194e09db048482304134211db0650837c412620c5f078783c947ce2092d059683efc13ea0bf505418a5c41aba0b9506c9828b4179a0853063c8223411c60f3912584a5c612a60a730639828b27ce309dd04a98b1c41fba327107d9877ca64e3249106c98378c47212c7184ee8254c5f620fb306c98924415060d0317684bec612a6085304718104c16a6093307ff83c6419720a1f04ec835941bd22101074283f0c15561341053149ac613ba095313088f24416a6235107ee8f8c4616124b1850f835941bd239009858c2a0c14020c53074b8265c172e0f9705ad8236c1db60ddb06ad8109c1e4e087b04608242413423b509f18c280413ba0993074982c0c1c060d031018823041ab60f5b05ad8236c13760abb1880480c66ea20adb070383c1c1d0e0cc706538219c16ce0f571768824241b760fbb046d83b6c084e0f271da84bb4614020ca110808276479a21f8905068cd0279a309530499832e41e320efb06fd8236c1bb60d2707138ed426ea30a2705938ed4617ea0df50456831d246a309dd06de8378c472224510c08832cc3eca0d5705ab83d5c16b608db056d831ec112e0dbb0e208242423b60d929228c28041d2e0f9705ad8376c1ab60897043d8230412120bf106f88364a47230a0104ee87fcc25f61b7b042982b6c121208c105cb83d5c13420edb0be4832cc1e4e0a7d06fa4f2466c8224909648c326427ea0ac49248c277412a60fd315888215c14ae0fdd05ad82b6c1a2e1ebc9588c280412a60fd3042b8315c14ae0b5b046d82b6c13760c97066d871047dc21ff29308c24b471c209dd04a98c044150636e107d982c0c1fa6186505fa4c046140209dd04a9836f41d0636e107d983f4c10ae0c57052b82d6c11b60adb04dd8325c19b61c411f70c242438160d929b70c280427560c530ce582424172e08c104d083b6c1e4e0bf49c70c280413ba095305a98d5841aae0b5705ad8236c1ab6099704608ed0470c20dbc9ab0c280413ba326106de82a0c70c208c106ad8672c16b60b03049382fd264c30e831da085f24172e0ff51230c3b6c1e4d38618500827741eea0a8305fa8249c1e4e0b5b076d82e9c12ce0fbb05cb8242418a60bf106508340c1aba0a2c90d0c277412a60d0904dd836ec17760fbb043d82d6c11b60adb076d8376c1ab60b8707a38279c10ae0bdb05bd82c1c148e042705ab824ec1e4e0f971310824b427560fb307e98ed041b7a0b03070182fd24c43095307ff8de041b3e364107e983294604209dd09d58ed0421293021850083c2413ba095307ff8317c172a3cc10764832741a660b3307df8214c14a60e0306de825f41afa0e21065c82304143e0ad10c2e824c41e1d3cc18500827741b9213ab1da0836f416060e0305fa837d46a820bc1063a4ed061bc60e8305294cd0613ba0e930681835741c59) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0b05858322c08160c4b05188e33408613bcd95b2828c4086235cd0e8a888146b8935cd8575827ac14160b0b07c58342c71993ecd878e8961415ba1e71049c4eb361d360d9b06f98282c1d96040b0575874544a3138cd820082c2414220fe10d0e4fd3608622f4d85848770410a22d4d0e8a84e54469b1a690ce082a225a9b0401058482bac13d60a0b058583e2c1a163a049726c3f842d59364d8518810c414220fe10c8e4c9361e120e7b067382b7419ba0f1d04a4850cc12520a5304848104c1b7608db058b4ee36164e39b895c6c26b463722ff5124682b6c164e2b0c92c6c356c19b609db0dbd82d6c15b60ddb074b8295c1fce2c449546c254c19e60f7307e94f23615ba1c9107264d2361aca08d49246c336c28d20adb073d8295c56f216509786cf8e45619370d8752898124e1b0ee306a94ec361bd204389586c280413ba0ff505fa82ed41f6a2e7906de4e4361e120cdb0a3482b6c18ba0e7b18fa8721c12913a0d865683c247b720cdb0a3482b6c10ba0c5d10fa4e0367b7209ad066d82b6c5fe93ff584c9855525feb0e7b06738295c4c4a165095fac37b445f133f5868e838ca47eb097505ce833741ece0b5b045382e9c2bc531f58a428254a43eb0e7b11224fbd6790a11f0977ac32b41cd226f58de6899e275eb04010584810c41462041107088687269eb116d1b9c8e6e415b630f5873d881d241eb09ed1ebc4fdd672ea0cd897bac2a945a0a0eb693bac2b1c138e2b7585ad82b6c1ab60b271edc8e6e26aeb088f07d68678a72eb0401076e828c46872251913fc82b041bba09189d3ac100453f20edc993ac244c5071227585ad82b6c1db60d5b05dd834ec24c60d08983ac73a41475207586738d9127f6b0f0904a9829941cca0b349ddac324c1f3a0cec99dac37343e220ba69edacfde4128d2db58e798230c1ca6040b12b486dcc1416042309794bad608020b0907ff834041602096106b082d841ec208e106448375c086e09b707db825dc16ee0cf706fb8380412020ef9169a48cd61186300506a94b4d61dba395505928355410aa0e550452832941de60e6916ea83774506a1591076b890d43aba1da911ca490d61e860fe90a414a0d61dba0c8b074586f941be60a0b07de8350c19960dcb07ac8570c18b12dd5876e8394c4eaa0ed70ac88322c15160e8b04c586f941be60ff3050582c2c11d60e9b04658372c19360bdd05318108c17fa0d5307ac8330c1231275586e883ab4472a1d5d05fc82cdc222a1ca90cb08720a72ab0edd114a825cc37720e9b06cd837cc14160c8b0765829ac15d61591046c833641dae09e904b48f65417ba0e9906cc82cdc156e0bf9055283ab4472b0eed1bb24f6561dba0fe907de821f4143209370eae82c34116e0a77077282694175a0c9107768ce92452b2b650ac883b5c12d21da9128a88814126e1d5d077683bcc794a0e63078d8282c1b960cd9050c822dc134a3764928ac3b741ca63a6507798df941d960dcb1e32837cc14160937047583a6c1e360eed05ee8a5141cc60a63021182cdc1aa63fa518b24df9614020edd046c8336411320eed1bb282b54134a0aa5045b82adc1bd20c9906cc824dc166e0bdd0475837cc1a360a6307e183d441ef20c87054382d6c11b60a3b07ad8ece4248537659b9c845b44b72178095b2c322c1d16098b06f98282c161608eb06e58326c31d9316587a88230c14ee0c910b01842e41e613a658eae82fe4166e111514a24f1961dba0ecb06e5837cc141608eb078d89f1417b93fa585008295c24460adb063082e843e5133a58d9883c7415ba0f67047382b9c1dce0b5b046d83b6c1bb60a070583834ec178e093907988d20416693ca5876e8350c1f7a0b43066c829dc1d960dcb04d6837cc141615c3074582cdc2b220df9076b825a419220f51079883bcc1a761789076d83c742b113625856e8989656f20cdc9d12c2d6c154e0c4c9912c28041b42086104604b0961bd20d65066c8af641909282582008236419b209990ff24bf16154a09a5054f49f161dba0e5307318298c19860bfd021184b926b8b0edd05ee8fd141cc60a63066182c241dba0e5305ee8108c17fa08d907658372c1be60a0b074d83eac1aa60fa50432823527e8b0401068d83c6c1be60a0b04f98372c11b20cd905cc87f926a8b0e63053183d0c32c12945876e8658417ba0a63074c8519a6c8b0f0907568e91619ba085d062e88916790a09489e22c314c588b304505294d11615b60ce7052b8580a508b0ac306864c11613ba0953064983a4c5471378586de8224c1fa53b85847589012570b0e6305318230c5e013d8587d68343a5b0b2185059a896161e120953020a827242fd1218584a982b1c178e0b5b06ed8215c1dce0fd3044e82b72790b1c0304a94b2161be60a0b07658102c510b0aeb16824c2161d2e0f9705ad8376c1ab60c7b043d87fea560b0f8707238341408893d058660822025a0b0edd046c864cc080208d90d948bce2420b0d8b1f7c837cc168612029302ca0141a113a05854486704110132058650868ca440b0f43073183fa43685340585f486fb2480b0dcb128c4e01619320ac49402c4ddc1e11300584c5858b416160423064d8298a4ff30401046c841f418b133f9864a8df64166a09090d448271a4bf30d9d0628810a253f30b6907b482d6243f30bbb0b7b4fbe61dba0d8b07c5837cc14160d1b0575872ca45f327791edc832b4379934f996bc8f6e41fc60e8306ad8294c7ef30b5b074b4bde67e020e329bbcc3bcc7af1277986568b1e276f3195508014ade61e122cb904a948de6125a3a789ebcc32b474f12d7984ee8f6e413b619cb06ed8264c3d99217984a482bc411812e7987ba823026cf33e390529499e67b722c789d3cc39a454f33c7906d286f347b713c7986d28b1e61e121c9d08b68e6e41a120909056d839ec19ce1651066e833241252094899dcc36f410ea08c09edcc28041f420a610460496e615b639b985f38365c7a7131b987848254c13ce0be705ad82b6c1ece0e7b052b8594419ba2cb9878e82c7439a2) (ReplayFast.packedGroup 6 0x3273876e827cc1a160df3058583b2c13d61d329439c35ec26060ddb04ab858025f670d6506f483a124f670e15064c845f4327933b384758372c2d293db387848254c1cf60ce70be083fb4083a0b5c90d9c3d442b793eb3850083fd417ea0fb50cf94eace13ea0b8d06984cace11b209991cb44f2ce1afa0b189659c2b6c771934b3898c8ef32496731d318dc8f8e251671f4908888bd343f793f33888a8bcce3b721bb911028a512766716f71b868364c4dd123338550823027a67320505004b4ce1e120a7b07538252452670f1d07a48293242670f09066e824a43479363384848342414020bf108ed8230418f60fb504e08e89248670d8b07c58312c1be60a0b058583b2c1a360aeb05cd86ee414c60e63076e84db42f5935d386738295c2c02160294e9c295c51a531d395c6892342c020857052b82d6c15b6092705f38ac3245a709f5049382c9c16b60adb042b8a34e2c022ff49869c3c2412a60ef31ade8da4c174a0a650732826dc176e0b4f05d78357c16be0ddf05ef810fc147e0f5f04d6839a41b4a2775059a885f412aa0d5515c98322c13160df30585823ac19361d150fa48b90c1a3e0df907f74ae4e1462043110818347c1bf20fef1b268d734695a0df30e8a8346c5c260e629b49c277449260abd075e83fdc1a5e0c7f04d6839a46b39249386568e24e13ba095318d1822f4197a098307c18110c14860e43067b83bdc145e09df045f82ffc087a0f53043f839a41b4a36129709c97f41ca5361387848b58c50263db91909c356c19b60b5b056d83d9c1cf614209c09c408419b9281397f182e7c67c60ca5154e4bf8e61c633e3021888f8c6e86089e99f1c255442f923e385c883c2442fa08a504aa8297c14621081064a8378415b632ad073d83a1c134e36ad05bc829341bf20f1d070f8252417922e4c9871c3c0c42fa09550518810c440da0de110818387c113e0df91f964b58e1916098b06f982c2c1b1608eb074d8326c26321bb9154e874543e92089f17218387c1bf208a5065289e8c14be0b9f07d083b947e5a101319fc49e8e140208a506528297c173e0c9507728fcb4166a0a910f7082b1a63470a01058483c2413ba2383079a822d4196a0ab504de83edc18ee0ccf04af832fc137e0e3f0734836945fea341d056d82eec164e0ef50781885f412aa0d55042a82294194a085f04cf8dd0c163e21c306458262c1be60b0b06c58252c19360a6307e184c0c5b860fcd06e682e441da2099d04a4835241ce20a89070483dc408512dc385d383e9c16b608db07b38315c2c0521c38518810c41bc20b910b588ed0c598609d907728f30e1bf21b829661c281c120e0b5b076d82a9c1ece097b072b89894109937438fa48840c08613b43864a8d90c1916098b06f982c2c11d60c9b053183f0c16f20df9020f8b90e48da277c9b21c394c1462043106f085ac47f060df9020f8d934695a35cd06f98346c4bfa0e629fc1c6e0c16f20ee507e18107c14c610a91b2648e0e1cd20a0104ee88cf455fa0ce9057483ba4086e0e3706d7821bc19de0def07c0831bc5fea341d06d282b6c1c8e0b4710be825541aaa08a5065282abc115e3c03021882e4442060f2f064a839e45406042506ea83bc42c69210385848770410a22d4d0e8a8444446992a03864a839e45bfa04249e01c322c13160df30585823ac1d360c9b0e8a8298c37c20fc30797832542606097902128c7f45bfb0dd50504873e24bfb246d0bb44e7f61af20ed5047c4c7f61e1208a5065282abc115e0ef10b438252255fb2a7904b0836dc10ee0e77057b82fdc1b4a217d0452832941d6e0cb71a228f5f24efb0e53064586f941be60cc30d414f5f613ba0be706cb8412c7c7209930aaa8294a42fb0edd1a5e83d5426320d8b05c583e2c189617ad06f983fcc14160b0b07658346c12360aeb05cd87454272a08d907318298c1f7a18b305fe8fbe41e4535bd87848254c1fda041d06bb8273c12de0d3f05bf823fc177e09ad06d282d741ece2b7506734d2f61cd2233d1d1e82584086e09b707db833dc1bee2eb5053b8e0341e062b8c919ec28041e120d4105a082ec41f6208490517834bc159e09ad06d2872741c113a3d850083c247aba0e4104a08338415c20ee104f0829241cee0ef707fb826b41b4a3bdc93eecd11477193bdd911684fb47e9a0d37079b837e463ba09c3058e83f9432e131dd84ee8c7d415b60be706cb8412c7c720a53106e836f419fa0afd076182ce4189a088706ed8369a41bb09dd04a98224c1a060d7507e983f3418ae08db07d34f57614020f0904ee89e74196a0ab505af82afc1b7e0e3f04d683694445a13ed1fa68107c14620431058f8378417220df90b5886e0c6e020949062e844ca4f3b09dd04a98aa741d7a09d3063f826b46b3b0da5091983a5c1b2e0b5b056d8356c19ce3db9056e83c7428652a9d9b8e82ebc17be0f5f04d6836944eea3fb5104e888b41fdd209d86fc8347c27da3f4c9b8ec3694195a0a0104ee8bfb411d20ce9057482bbc18de222d09f68fd34165e0a31021883cbc1bc20b9106fc8d0741cf20cd506ca8d4b2683b0c87054382d6c11b60f67053d8315c6c492fed84ee8254c4dea0f8302218290c1c86093d043f88bb47b720fa107ad8236c445a13ed1fa683fec150e0e1f021888db4113d22ed85008d5b419020fb51476888b41c3d28ed854883134154e13ed1fa682d6c0862089f05fd8321c46db0b9106fc8d3a416f1356d89f6828c408620de105c8888b41c3e3f4d044f837e432263f2d09a982d6c190e1853066a82de248db0edd05318398c084613149036c28c408620de105c88f6b41f6a32ad07fa854e464993dad85008dab45c9a0bc90d1e8230416ea0bf507e686c64124d36ad85008248411821d3f0d1e4cab632aa0fb506dd85cc4189934ad86cd82e6c14160b0b02058312c71993f2d877283ce41a0e0b0705ad8236c1ab60c7b06dd8f6e46e19352d9f6686e0a4a5b0e9b04cd8366c1be60ff3050583d2c1d960acb020582bac3a2a3f749116cef3437720e9b06cd82e6c1be6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dd137a823a419d20ae90774833bc18de287317398d0741ece08e705ad8236c10ae0b7b05838be9c58cf0f09045283294155e08af1e238d11c66f6094897d3c3c245d0e0871102386ee44d8e0aaf121382524179233270457829bc6e4e2ea71a02833625d4f0b09072983b2c13960dcb06f983fcc14160d8b072583eac151208e505088235416920d151f9d4dc9e165e237b07728f30c1e5d332785848c9cc656622bb07658272c1b960a8906f983fcc14160b6505e5838ac1f5608d5050a838541e5e0ed907688bfea484f0b0907848394c12a60d49073883d24119208af19398cacc45760dcb05448282c122a0fab0a40823541aa60d65055982cbc568e0fd29363c3c241ca609531a23822bc788e094906a483d2411922147051282a4c1fa6043306a98cd1c165e2b4784e1822e2668f0b0906b2837a419b217ad06e582a24141608950afe4851e142a0ed51c0582cbc1aca0de9046a8336430320faa9e23c3bc4152a04249a23c3c241ce21b5904a482a543ca92047878483a6c1b363acd173d837cc141608af055783b2c08160aeb073886d642d2a09490f2a826541e5d2e878784838241ee224870ddc8eb345cf608af05578cdec3d31248784a98b7ec155e2e7b1e83822bc39f230f306ea833541fa63a3b17a583cba7a0f0b0907848c9cc656622bb07658272c1b960df307f98282c17960e2b07d589fec12920bc90514838a415120b65046a838541e5e0ed917fdc39e44cf6263a93fdc2c241a922b7b054482cbc122a348c96fdc2c241e120e5304a283bc412920d4905378cdec115e3acd15bd82cbc1aca0de9066c85eb41d960dcb0544837cc14160f2b07d58381411aa2c25044a89c3256f70e91193d4cdee13ca1cf891bdc326411b20ecb06e5837cc14160bcb049583eac15b227b2973dc3a6c590a0d9a933dc394c1aca0de91e3d4c9ee1e3a0be506e44f1ee11aa1ead0cb64d1ee1bde09bf1c3dc369445f1287b86898354a60f70e5316da8b6ec1be60c8b068d8ebd41cc60c4b10828230c24512dbb86c583a6c467525bb94658672a73770be706cb8d9e2637709c706738594419ba0f0904a98fbd423e20a730c0148aee1b160f8b06f98282c1d9628849c5dc4c6475e928bb8784839ec19ce3a449f9dc24741aa52f3b85848394c1f2a0915068a8e4ec1511233b87298ebd4466a1be49a9dc3f8c17c637849c9dc7f7c1aa5293b850082774116a0cb504fa4b8ee1fea21cb05fa498ee1bf20b2e9d1dc328c12f12a3b8596831bc5ce629d307b382b6c16b60e4705a38215c3ca9203b8500827741ba208f5189583d0411d20ce9057483ba41d1e0daf0677837bc13020f8107d68bd6c164a36db873082294194a0aaf045785a1c286628db076a8375468d62f2a946dc88e429461c590a6c869ca5eb70ef907308c46c4472144b0a5182b6c11760ebb07238365c68b60f2f162d88cac38b21a73066a82654192a0f510a3181024370623f4962dc2b547655345b855c8369438b21a730a3183dc416e20b0518cd8d26c19d60eeb07f98242c1b5608ab050285364155e0e15080c4c66e1e120953059787e8c166a1c930b5e811141a7209490499877a43db9349b8982822bc613614d905574c26e1ffe0e15064c853d41be60ecb04b58346c3486354507f4865841f460ac31f5583cb252370de50e664c46e1daa0dd507ea82fe41ff20f2f05978ad2c260a396b06f4835944096354511f582abc68d619a907958430c520208850438834243f6a19dc91f5c3b741c2a0c990d2183b2c13960dcb06f983fcc1416088b04958286c1d360a5b071582fac1f560d6b046a8adac16460fa30bc5836e41e8614e906a682f74122609b295b5c3ffc1e5a3f8b05618992c1f460ae30cb04e5ae115e1a5d0f428d1ac155e0e15064c8b1ac11d60df307658690c17d21f749635c91ac6a89346b87788dcaa48d70fff070a832647d5634f3062e833743c3208e7057383dc411b60edb0a7a83f6c1a760df30698825ac1b220e0d07964faae1dba0b2314b983e8c18de0f4314e982f7415b60bbb048483dc429ea0df3073a83b2c76161a429795c58d4115d372b84848646408493b2b87a8839e4237a08b09195c88e4166a0f5110d98328c4b0a292b8cd1822c262570a0104ee8a12c116a0cb506c08e8ae7b0a2a2b87848398413ea133904938349c164e0f2707ea83fe416b608db056d83b6c18f6085707ed824ec19ce165107dd833741a120cc90d3c4a72e11d60dcb16824872e140209dd06ba882e26d9708d9066c826641b3228a89965c280413ba31731f1c835d416ea33b907fa4a32e1d26258c9865c3b2c08160aeb0b4a4bd2e19320e15097a49d2e12d6234b06b54ad2e1a360f1b11a5c37cc141609f319d94d52e1dba0e5305618230c16860ad906a982f741d321b7c9325c394c15860fa30691865841aa638b907f483394121a0a389425c3eb41b4a34f49025c66a411d53f8b820082c241dba0e5308c18630c1aa60fc9052883ae416420fa3193a84c5253170f0904848f76442e53e8b8581828b25d172a8d059a4da2e1e120953154682cd417ca0fe504a483f4c12ba0ca30454839cc1ef21bfd07e28634a5e170f090434836a412913b0b876e8394c19860fd906dc834ac16560ff30505833ac13360e1b05ee875cc1aa5360b87cd838ca4c173e7304a44e82e14020ca109444c82e1b4a0e089105cc84c1e113c0b846c833642bc20e9919794e02e17ca09389405cfed45fe60ac709408c8925fe73fb505638271c44ea0dc695f9c100411d609eb06f982c2c1d960d0b08e44e7ce1d360beb078d8bbca43e70cd90ffe82faa5de70e5307a18e2e41f460ce308144cbce08020edd05f483fa42a8134f3871882d4412a21a5c9479c2a4c1a4930f386f28b2a241e70c9505124fdce12a60b1d079983e324ee709350b008c1d41e61337385ce8e9cc12ea33b496b9c2e743c663a7292b9c279c390a0c7494b9c34b45709317387768c2e242e70e2904a44f9ce11220d309739c3c2415ba13031c094e9ce15da1c209539c38547009) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5b046d8249c1a2e0e97055d8325c65fe0e0f15bf86ee4759a0e9f0caa823045cf60df107cf4cbfe140220ff187f89ba432aa08c105ba83284756530ff84768364a41ff0a0106f8823041f6a09c116c7827d256ff0a0107518374474e628bf068f837e41fde0bc3193f83e7c1be208c107da8270413ea0b4d06264c9fe080209451c678102411c60413049082dd4160a09f504da8b6fc11020fe105f483b04723e2d050ffe83c2a5b7f0edd04f982fcc1c160d0b06f983fcc12160b0b05b5837ac1b5608ab04f5829b418da38b90502825b467b20bdc945fc3a8c15720aa3020288cfc128a040905ba8f4cc1e1a09f4919fc28041f3e0df104608330413820fc104b8822e41d3e09431d668394c3b922bf3050583c6c18b60fa30cb08348c13c611a906a94c0fe140208a5065283e7c76f20e9e93efc3bcc67be2bdf821a8e87a67bf0f0904a9892cc1fda0add07b38339c16b60adb06ad8279c164e2f0c9b6fc2774124e0f2705ad83b6c13ce0b9705298ffd418a524df84ee8254c1ffe0f8302218290c1ba60bd3049e83d4c19a60aff0734836945f3e0a0107798d63c443e1d3f056d82eec1e2e0a970484834246c662d331d998236c18f60fa705ad8f4cc154e08c107da8270418992f9f87848356c1eb60cdb05ad8236c15b609bb055383e9c1cf6090906848da7c129209290514810b26d3f2933078449a7e1ab61af3048483424471e093519274b27e1eba0d3505ae4927e164e0f27056d83b6c12760fbb1d05824226e3f0e6912468f6e2763f0b5b05534ac7e165a307a998fc36741511231f8500822841cb12d1f850083c2417620d089c8fc23ac13d60df3058583b2c1a1628249b0fc3fa417d233389d0fcee3415b63db2990fc270c1f19221f8784839ec683d2c1f9ed98a74a683f0ce71ed985082703f0f090738825c4129226f7062e82a54336527ef87798d63c10a52bef850082774116a0cb5069f82afc476e0e3e9cf7c3c2413520fa904a4487be1b4a2a2f15774bbbe14020ff505fa8108423e52aef87ff881bc49de0f1f1459825546e8524ef87ff8f6dc559e0fbf045689dd4771a250f056d8f23c1cf60cfb07438295c15ae090906848dc3423b60d9f065289cdc56ca2433050f84c641bf2043114c582e44455e368b1f1c83fec11b60de69837c2a741c99206f87ff83c0c3a2a2ccf047582bac13d60df3050582c2c19160f8b068584c6475ea0a31021883efc172221031c6683c7c143e0df91157c2774115a27751dc68943c15b63c8f1f59839ec19f60e87043382d9c14ae0ad704848249c1e4e0b5b076d82fec112e0b971b458314c1b2a0bc506c98bb3c11463e8a9517c3ffc551a0857052b82d6c15b60927066d82f9c7c7229cf0e8a823ac15d609eb06f98282c16160c8b07c58342c26323af51f6783efa539f0fff1f678f6dc1f7d3ecf84568faca5d9f0f0904a982ecc12520d5c9567c35cc16e60d5507aa8e2da599f38e91bb48c214788938cf92548494a519f0a01079081022419f08eb0575827ac1be60a0b05858322c1f160d0b1c5d4f53e11ee09f7175a4d53e14020f09074882a442f7a094890a7cadec12913e4f874d8366c5cf60df305058c32c123d324f87848356c19b60b5b056d828ec1cf608b1113b832c2409f0a0107fa82fd41782233293c7c28ec1f8e092719c7c8c3c6071238f86ad87c4442652d8f84e6834c26b1f0f0906cb83e5c28660adb06ed8339c10f618129b47c2804791e090906848823c461e08c09e47c26ec1f760b5b076d8279c1e4e308f9f1c8b8ea411f0a0104a98268419420af11e9982f3410e60d5c9187c28041e120a7104e0866224a1f09dd06ad8276c33960b5b06ed8249c1fce3e3907fa82fd4176a0b0306de4f03e1b6639fc9607c26ec1f76240f85ad83b6c13ce0f2717864803e140239f7046083c447dee0d310684826ec1f760b5b076d8279c1e4e1ac89cfbc28041e120ca105788982a7def0f090788829c4331126f7850083c241ab60c7b10bc48bde1de63cf78656893da59ef0ee50b388f5f249ef28bb1c8682b6c164e0be719654fdde16120e5307ca82c541e2a0a8919fa8354a46ef0e630ba082d0c118622e892bbc3b2c1b960df3050582f2c125608eb074d83c6c6a96135c953bc3c141409327787798f1da44ef0f490e314f1de4076347b1d9b8bedc70f60e8f06d7833bc576e0a0e97dbc3d3c12be0cbf06878aede13f23db7186948ede135a22d29edbcb6d46d6e0f550ddc83a6c17360df305858322c18963af49b5bc394c60f6131906c58312c420a0df305858346c17361b529c5bc394c27da28b306a9888b44a592f3785d588d2c1f55273792198d2ca766f092d145d82b6c19b60bbb04fd8101c1c8e0b4705938365c1df2263706878283c506d26378596890dc446e0e8f17eb488de686e2fd7161bc3d3c7b713437949d8f1e2486f0daf04af8a0de7b723c78981bc2b943d912037844a8367408512fd791cb83d5412aa131906c583e2c1be60a0b07658346c08160aeb0b0c8f95c1b4a22d7066c82364352a22bb128c827a479ad22d7871f89bd279af0a0104ee8254c4cf20cb5055a811041a7a293b042f8267c163e2dc314398b9cc1ece0b5b070b8215c59ce30f307e98217419460dcc9f2bc280413ba0ce90774831bc50e62e7307b382d6c10ae0da5046c86a5445762519079782abc115e0c951e238d11c3caa337b1e1c48e5e1b4a0a0107848277456ce08b5065a82ad4137a0cbf06c081104147a0d3d071f8a4ec5b862873173983d9c11ce0b5b046d8385c16f639e7160b8dc5e1412331704a48ac5e1e9216b0998bc3c2412a60ea3062e83734179a0fc305c883b441a520b1f052c82a8c1b660d25042f8326411b217750bc54b05e1e120e09100b8252418ba0a2905e64805e1ca60d49078e8adec083e0b190f9c810cc61e6099f1d6686ee4668e0d529cf3c3c24114a0ca5042f8267c59ce0e090778825241e3a2b7b058c8c3cc3e712ce7878483a8c1ce20a0904a483174152a0dcd05e683b4414b228f305514ad9e1402) (ReplayFast.packedGroup 6 0x25bb05298284c18be0a7f0471953845cf658e106cf90c846d96131907658272c1be60ff304a582aacdc62094905b882f241c12112107b8838a414520c7115848becc1e3e0a1f06fc8634c30856e31858483c2413ba0e53074483524151209150478852041aa60ab3101b835741b260b9106ba8340c14597431874183bd2a8633db929e88336c13aa0bd5049a82b6c84c1703185d583eac1be60a0b04f98ee12bfa309dd04a98356c13b619cb05ad8376c13260a93074b83f9cf3a20dbca9e8c254c7b722d7906ad8336c33960b5b056d82a4c1d2e0a573ce8ced041fa559d1a8e8907441e6a086f15fa547461ad20faf117c507461df20a0104ee91384f72208b5065a82ad41d6a09bd07db83d3c197e0d810220828f41a7a585104968c6ec15b60cdb075d82eec13f60407072382d1c164e0c67078b8365c52760ef5078195d44f6423a2b068755d461c7e341d07308343c5ce6287316e183d9c11ce0ee705ad8236c1bb60a07070b8215c16f60ea705e38e79ca2a22c17098c90644c2a151519b8b83c22c2a30953058f9a58413b20b1936289c944128a0c951e6b82cd4160a3f730d8289ba2e4a30f09118f9b844519e0949158b8c82ad8a309531dda8b5cc66e60fd3053c8fdcc16695851a7c898144195a2a2b1edb8343ac0a30e3f15f7826b41cc23893068753e461e060cad18dd82b6c164e0ef4bdc8c280413ba2ef50474833a415d20ee9021b83a3c19de098107c0832b4ab2331bb056d822ec1d760bbb072382d1c1b2e7290a8c8c2a4c1d2a0a24a0c8c3e2c3f921394af48c3c0c3a2a0c53047583bac14260df3048583b2c175608ab32f05ca461e1249e136488398412126ee106845b246141e0b2d06378d07450e62e73297083d9c11ce0b5b046d8215c16f60b07270895c441eaa1bb910238ba1aae230b0907849a44412920bc91e239b844155e3e4f07979638419320e15046c83b2c1be60d8b098c82a2411aa08e511bd5a446c222131921909d384115d611197438811c4d8e242705575b846132a12b2a708c254c1e061d1505d18268c18a60a530475833ac15d60eeb0509837cc1fe60a0b048583b2c14560bab06d58396c1f160fcb06cd822ac26327be10557997841e5e0ed90e9183f4c17c64ae10457899ec165d7be1858483c241ca609531e2382a4c12920fd306a48b61408660a89050a892041aa565e1864c838541e8a0d59153b8235293c351e107309fb82a3c30909068497b84fdc35b61050757b861e126ee1911c8528c28c6436105b885364081216bd05148a4aa95c30fe504e1834e2a5c30f09045283294155e08af1e2382524e9c30e7119bd5538613ba353b04a9513861b5e095f117c5638617560fab06f98282c13e629cab070c38cc14160c5abfb0c315426320b8b042583fcc12160d2b0215846c2f6c30e0d36c056d8696c230d2b5b0c2cb496c37b21106787452a6c337691f1c8b33a86c30fad0a2586c2c34e61c59056d83fc413e21463045d8a46c16e1696184a99058419460fd3058e8c87a82c30f0907e6837341da22b7904a483a4410996661872e827c43b797a61926f821fab4c30b4f05d782d7c1ebe09ad07769860284c30e7b04e38295c73de2e8aa630c229418bd7461bc309c184c8c30fff2e9083efaf0c30e0d073694284c0c27061917b834d457bd606187ff956841faa04353d9083c3c87425ba1051d82d6c13ce308eadd0c22c4196242a11027839ec21ca3e38a1d0c249c164e0b5b056d831ec127642a0aad0cf23ca9420fff048483424a3420f0f0596887baa3436aa11f1c8b8ec124e0b2705ad82b6c18f608a705d38259c12765aa185068da3ad54309e705f382d6c15b60e7b13c750a8614020f090458832c416a20951082c552861ffe0ca9069a8ee3415b60e7b17858ac7c1e1d50a186ad8336c13b60b5b056d8376c124e0e97052b83f9c1b4a5b20bd90c2cb47b6d5b2184ee8f8e4551a25390ce554c864e960f2d1f9950c861b1636d907c557486f4422a8d2c9091484086a0ef92110514861df25381341056486164a250f1dc68b03c15b60e7b050083c241ffe39ef1b86824241a120d9f07929dd02f4430857052b82d6c15b60927066d82f9c5e19422187ff96084164a0ca512878ee341b3e2c0f056d839ec6e19582186d29a0864a1e3b8d160782b6c12760e7b067d83a1c138e09a7073382d9c14ae47812a6083c0c3a2a0a530629823ac19d60aeb04718284c1be60ff3050582eac1f360e5b07c58366c37720b09072983ffc6e1a090906848367c401e2eef07878249c43de131905ad8268c1b4609e7171c829fc18be2f3b0a40823541aa60b65198f826caa9830a01078483ffc6e1a090906848367c1ee2200f04388476c1e1e3acd0ddc95d04ee831887062f55d061ca6095307ff9f90410a60c5304718f8e41d0609e705ad8345c08260b5302198354c1a262b09078f98504143e2fb3055583fcc139636cab0a0c37e453161842bf20c28041e12095307ff8284c5d9e2b09078f8c9cc6d9622bb07658272c1b96131906f983fcc14160bcb071583eac1db2267b050f837e47bb2298b04a48d53c30860b350578828a416a60db3046082de41f6a0e39183751e061d2e240f05cb56e061d063b4105fa89184172d5381869a810d4771a0adb073d8e7badb03798113ef826dc129e0d5f077c98602f30309af073783bcc67be2c1f021a8b2cac303568107799ba04086a33deb740cd6f4771a0adb160f55a0614020f0904ee8254c1d460ba505328399412ca0ddf021f83e2411a60ad3073483bcc1b4a250f13ba8ee34581e0b35056d824241a12093b078383a1c130e09a704338339c142e091707b8821c415ba0cdd050e8237c607e60011f598249c1a4e0f2705ad8236c1db60cbb044b82c5c172e0a530629823b4e4020df11b6f83f141182041307da827041f820b7d062684524159a0ccd1cfe94002e4030a0104ee83a8c61fe1b3f020483f7416060d0306508104c1f9a39fd05c282a34191a08b92800c34c408096001850083c0c7c720e8305418279c1bce))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e91e6b8102c45754b5986878e8ac1cc20935099c50d662c020cad1c86575661e12095307f681074593d555984b98355437720e9b06cd837cc14160ecb020582bac13ba0953242c83e0c08860e430e8a92962ccb30f09049d839ec1a62101304a4529662d2a2d05128c8336411b2089f052f82e7c13d2089939cc832541c3e0df9077286e441a71485984ee8254c97320b6307b1874542d2a2d05128c82364193e0e5f17e28226441e63db5091952e663a2a6a98b9ccc10046c3e0edcb1ccc280413ba0fff07a0823a419d20ae90774838dc1b1e0baf04b782dbc15de0bef04c083e041c7a0b3d06f6832b41b4a0ef3254c833e413f259d104b48283ad5330e69193b52a6611ea762907068b07c15b608bb05dd8391c168e0b27054b8365c1cd255911a0e83b541baa5ce92b8c83294114a36db045782abc141e2a3b266455c661e127be9079782fe41bf20a0f05979332450e62e7307b38239c16b608db07bd8215c1fb60b7b05839d064bc320aaf021283bc414120949174383d54d2215e1987848254c128a2e7b0ddc9a44412920991333083b4473fa0ca307e98364c719e0b1d04998314c19ea3c8cba0cc3c2412a60f030e8a8368c14a608eb0575837cc14160a2b07e583b648fd208af05f183e141fa60e713f9451fa61aca3b0cbdf4c2ae49bd20bd929f483984141d53e9875183744080a0d87076d82b9c5ce54de9859783fe4141e4cc914398b9cc1ece08e705ad8236c10ae0b7b058394ba4155e0c9909fa96ba483223e4f098c86ee446f55ae984d182e8cbd220bd13fb054ba61e1204250778959a4429d5ce984a68a1cc5ce60f67047382b9c16b608db076d8215c160e0ea7020b8361c58ce72690597837e41ff20f2f050793324aad21d1505d1833ac15d60ff30505836ac1f1613192f4882abc121256690684555a65e6e0909068483dc4acd20aaf070a83264561212f507298eb3486421bb9098c8520450f5566987848254ca3220ef107e98252413861164b934c3ffc1d460bd932d482ae4080a0dd13234984a487520f2cb234c238cd0d20f0307ff94c82d0d30c53050983ffc12120d0907b8821c487520f2d1f998745411d60ceb06f983fcc19560dab17d98a9cc115e3447055750ea612d60d6b06f98282c11d60dcb0e8a8f02acb530f2f05fc8283c16120f0907298254c12120d09043893ca414a604450781822bc1aca3acd21909c0c437721319046a952a4155e5191077883f4c1292043306a48510c1aa554a9858483c241ca60953068a824541aa60a890219835241fa67f2984a48328c1da239fca794c254c11c618493e9483c0c865208af0d2e82f8c1da20fd306518e7f2865322d917d95f4a617ea0c533c9482c1416e2369f046683d3473f9792984a9822bc34ba0be307688f03c1fa561298529811141e0608af088a832945e65762986379ad84141e09692ac883b541baa0ff905fc82cbc1e5e0ac307308d63c6db630f5056d83aec17760e4705a38289c164e09090684821c4e79267c90529811141e0608af06b284c14f39167c9863a83fd454560b9304ba82894081173c9878483a2416a20c5d066e8239c15ce08db076d83f6c1a760d9106985e7261ca60a53022283c0c115e2b4b06f483e8c40960d230cb095b243b720d52ab64c2b8c71020db505375eb261e120953071d834ec11b60edb053382b9c15ba0d33066483a7299936b6118d15d3261a161c5d16da59326119e042f35b05e32614020f09057a8294c1d2e0f9705ad8376c1ab6087b1edc82ec41f62320aaba4cfde41ab56749850083c241ffe4249067082b8413c20a49051b821dc1eee0ef30656935261cc20e6904eb9ad841cee35d316e182b6c17ce104b1cdd8277412a64a492d24836f41bc60bb505be83f4c189a3b1f042b5692612a60bb331245292613ba0d75068183f32c4930db302165092612a60fff342483bcc19e60f73076f83f4c14ae0adb066d8f6e2d09350f12824826bc7af15049bfc48357c1cd22bf4bfc4c3c2412a63d790532825941b120f8905698f6e41cc20a6107348356c1eb609db0ce58383c16b608db06ed8284cd6c20b3b04dd8341c158e0927055383d9c1d2e0abb05438325c1fce217d07af8fed47c72092d052982b7419ba08e304ce82e7411be44f1244484c641b160f8b06f98282c1d96040b0575874544a322d05247852226f8121d1506418368c134608eb067582bac1dd60df307f98282c12160ecb065582eac1f360dab07b58396c1f160d9b0455918241f3e10c31a7c8b5e416e20e9f2ed88c82c14ea0ecd04e683dc41f8a0d6d05b68e7f410da0d1f054283e5495e146098729997845e760d1f046a826cc1bf20d53067283fbaf8130edd04ee95fc41f3e28cf06c98382413fa0b0305b882e141dea09b506c682e3411720fef1c8f82f741fd221f31c5c55fc6161209dd07298d3e45af20b71074f82ef4176a0b7d2ed88c82c759a4321381883b34169a09cd07b883f14189a39fd06f08347c95e20b15078a82a241aa60c71181b8292c1c960df307f9827cc11d609cb0b4a52bc616120e53046a83d9416ca0d530f5482a244bf209b305a582c2c12b544f18ddc82e8c759a2e7b2478c3a7c69f20f9ea878c3ffc1ade0edf059f94dc437720e9b06cd837cc14160ecb020582baca8620c5f0e8a8b412a6e30fff36d88f6e41cc254310781874541ab60f5b066d8276c339625bb07878317c11d60ceb057583bac16b608db056d8376c14266b6106f983fcc1416090b056383a5c11f60ffb054383e9c1ace0c97066b839ec14ae0fe707df83b2c14560bab06a5836ac1f160fcb06cd822ac14a639ef098c95384cbc20d9f078f83b644cf60a1f06fc83c24115a6e3104a4826541da2368aaed8c2ed4e8616db187ff9e6c4125a08ad07df8f6dc5ed179b1b0d883ffcd6c20f0f07309d182a3632a8d1dc6586c61e120fff32308f6e41cc20fa105308356c1eb60cdb04ed83c3c16b608db056d8376c167609bb074b83fec150e0fa706b38325c1cf60a5707f38e7bc551a3e3906d28672cbfa2) (ReplayFast.packedGroup 6 0x381f052383c9c172209cd04a8827d4118209b50660828841c8a08e3347283fa4717214c3307083faad1cb68652ab2837cc6c161ea8b072d3d9412ee0e6f2fb2c34fc11fe6a24a7b2c3ffcdaca0b252db283ebcc4ca0d6eadb2dcd94cf4a0fb731325cd961ffe09ff05bb83cfcfacb0bed2eb2d4194d8896d65b1d282a3c11de6164aab2c3e8c3a0a0b1b06728bde2b2cb0f67067382d6c15b60c7b10fc585961ffe4e6504ff82ddc1e7e6e24a732d99941e6a0faf31d259996b4ca09ef075f98e92b4cb0401293283404160263a4a932c3694b8c9626584f683984e9097c6586af91312b8cb0eed21225b196a8ca0eed223299192a8cb0b2d30e2591962bde7a60a232c3bccc649786584f68e834e90968658200827ccef4a0880a832c3ffc179e0edf37128369417da543126305de96125608eb3e1259e9613ba0ef307769c894157a12333a429e8e41d2d63a587ff926941bae043704db83edc12ee0b77067b837dc7a9e59a5877983bb446f149a5850083c241ffe4e2531cc92a9416820c492752c2f3c145e0ef307769d2141cd20e61387c88cf2954b0fff3152907141e7d62a584ee8254c1ffe6525079e8374c17a60aff077983bb41cd20da53192832b4f4c26b613e228d5d41ff20bf9070f8227c1cfe3c0b07658272c1b96257706f983fcc14160db51cf958c961cc23db904478336cd6c20adb043f857bc443d652584a983ffcbc4a0ed304ff83bcc1dda748506d28f6e4ae921232af12da894dc4b0da53122538961ffe0ab104a783b3c1b9e0fcf071790892d44b0fff2262825fae44b0eed2912d3764f6716225877b97092844b0ded354c5f0963e2a0edcae12c28041e120fff07208250412c20ce105708278414920bd706db83ddc15ee0bf707fb837b41df245c504969d4141de665c52c1c96f16164a0ca50452832dc1d6e0e611ebe8275c15b60b2d06738295c2c060e76b2e2c10d49a9145c5b0e2839dce90a09ad0779933241cc209d6b0e2cb6d4d58941c5855f836fcbd8b0eed26ec5bb161c5e0eed3a42839a4586e0cdb056d8295c86b16ac587849b514e28a095336628374c1dee0eed3c625b316d68a54c5047f91312a98b0ded3c2299d12898b09ed3d9c5e31613ba09533c2299d1408860a4307349dd14195a6b613e22836948089774587308f6dc111d67459bbc9d2141cc23db706475ad161e120e49077b83fdc13da670507308f6dc13ad6d4586aa86ee41d360d9b06f98282c1d960aeb07849d914e28b0c49051783bb4e90a3db707308103adc8b0c95167b82e3aec8b0f0907769c9141c920ef707fb9d2145eea6748b922de114c88a5558b122c2fb4848b67493a425f116e90a6b6104475b1161ffe0aff04ff825fcce09644585bf823fcf671784587ff83b7c17be0a3f31bc5c1161a12090905938bbba808b74c91aba824d417f20ff91ac78227c1c3e0ac322c283c0c19061d150529823ac11c60df3068d83e6c18c61ea90672838cc1c3a0e7ea2c2c8ddc222a0d1b058d83c6c1be60ff30505831ac1cd60dcb0b4a83294114a0b9f052f8420415b60ce7056e83374143a094d0206874fc508a665904da827343fb1748584ee8254c1ffe670506b182d8c13a60ff70697827fc195a5705069a810d47b660adb06cb848caae0b0da513f759c161ffe4fb9298282e941b6e0d4f383082b7aa60b0fff3a8282fdc125e043f077f83bcc74f1750587ff9a41415ee042f06ef9c18419fd6905b2bc83be414020f0907ff95be414820961067082b841dc20a4905eb828dc10ee0f77054082e0413120b8906d2839a4d80a0ef313ee5b0161cee6b6104eb82cc44ee60a3b071d824ec1a760b5b046d82b6c1db60cbb079d83bec160e0a4702138299c082e0bbb05938371c15ce0d09048482b7419ba59f905b89eb2447b20b351d409e7e4088a09c515825e7e6796609dcacfcc27741fea0bf507b6831d416e27ac911ec810241dfa0b3504e281112adf30fff2ebc92be41b9e0bcf06b79a9e295f30a01078494de41562084904c78233c1d0258f9227c810d4146a233ca27cc3bcc1cd26078ac7cc3834a1f20969387cdad84081d50f9877983694771a116d3b5c82b6c19ce0cdd32648103c116231f504e696e0462e6257304fa54de6e0c2637984a7826bc1abe7b38aebcc3ffc1bae09b705bb839a445ed657987ff833e41c6a093507ea9f9e412c20dd704db8f3dc16ed7e79b03c83ffcd0f24679051b826bc79ee0d6ea33cc3ffce4f20f77353cc3b7c167e6db8b93cc28041e127879067082b841492087713ee839dcd6c209d73b5c834c2f0f37b3906af893dad0f30fff05eb8253c45ee0dceb03cc3c241ffe084905e7872745a3d4fb9865683ffc19fe0eff05bb8373c1ade0adf059f82ab41e1e09f907ff9ad84115a0fbeb6dcc3ffcc8c20e0d35b083c3c14d20da5305c9dae4b572093529b08ee3415b60e7b06538219c16ce5aa0bb5cc28ec12760b5b056d8215ca3615ab98500832c411624cb907938927c1db608c107dd827041a114cb990278f8e413ce0be705ad82b6c13760fc7073d83424671e0908b05cc356c19b609db05ad82b6c1bb60927074b8295c1fce5b20bd9cda8e4bc720cad2eac83d9c19ce0ae705ad82b6c1db60d5b04f382c9c1a76793930c082efaf2736b610587825a41de63b8d1f1c83f541962204f0458578e6cc720fad04d682c3cd6c20bbeb31cd75641ece7a3985ad8356c7b716a3987848254c6ef20d89046995f64125a683907af986041de65839059282294194a48f0ac1cc3694ce916839870682cb41c1e0969073083694efb209351dc682b6cfbb177d987798a02aafb30ef3073483694b6c20e0f07d683984771a5a61056d83834fbb30e67067383a7415b94dd98500827741ffe08b5065a82ad416be0d3f079f8360408820a3d069e839a4adb209ad1ec29ad841c7d56d9a5ac9ad841c7e2bef12468a74c15b60bbb04fd8101c1c8e0b47059383bd41de60da507818a1cc5ce62dc307b38239c16b608db070b82dec73ce5151160b84c641f1641910bd690c841416)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8bf05ff82bfc1cd263b504fc9ad842bde087f32328f6e41de6220ab1dac10041402088f07d683984f4c20ef93b2a955641e061d150475833ac15d609eb06d283bcc1be60ff3050582c2c4d3e40451aba8d63c1f360d2b07c58366c1a1609a306d182fe414a6089f0471874fc7eee70b5056d999641722095107dc8230415323d04b85ac2eece08950b5a05a825bc8fa940b5b79a821bc1bde5bd4b79ac28041ffe7d3505a08233c179e042f0497839a4c4ca040f077c9ad841de6233cbe9ac3ffc926a0cff077f827fc1eee0f3f349a83c3c1cc26c44b49ac27e4bac94935ac1a998d4bc6a0ebf0487827e487a95e35b3ea8258c1bfe0c8f04fc92652cc6b0a0107848250414920877057b82fdc1fee09d704fc839a4e90a6b61073b83bcc1b4a30d304d696f14b8c9583585009c0d412826264b81ac2774cfaa0abd3132500d61ffe096106eb810dc16ee0cf706fb99f561df243d4a3eac2dfc1df26bd4adeac33bcc7316bd587ff835dc139e097f047f90f568baa09770767839bc127e0d3f06bf83dfcd44945d5b0ea83f5c151e09af07d783dbc1dde5854b0ead7b54087e09bf272a57b5608020b09366a82c041ac20b6104db83edc11ee76552cd28745411d60df3064583f44c4ca0ed6b66ad93541bbe0cbf07349e192c9ab58d504a782d7cf8c958d5820082c24bcaa0f0104d8836c41e9e765504f6839a4e90a3db90e8a8336c13b608eb067582b6c1bb60ef306d28e9e4a7a20df307f98295c1fce78c90ce58293c19560dab050995384114a1ef304628213c12b20f9509a1579569caa0f352f62539561de620f4bb2ac28041e120fff334a95a5484aa0b410558831241bae098f2752509561ffe7f9507eb82a3c135e0faf0737835bc11de09ef2c2ac3bb4e90a0ef306d294f44b8ca08a506575fe5613ba095307ff9ce541e7a08bd06e982f4c19ee0fcf057f9b194111d739587ff9365413fe0b7706e783cfc12fe7d64a6cad965412ee0ecf2fb259656b32a094f07a79bb12b32b0eed38ca926561b4a67a4b8cac26dc1f6e0df71ea783b5c125a0b2d053b8dc7cf6c1569586e892a52cd2b0a010784829041c920a37311252a5614020fff230a825cc1aaa1bb9074d8366c1be60a0b07658102c15d6531505a082ac41bae098f05e7828bc1a5e09690776894645cf61695046c83364189e2fc5072783e3ce7320bf9372254c561ffe5515057f827fc16ee0dcf06b783cfcbc49551584b48e9d4922a0fb704bb833dcc4c9491584ee90454117a0fcf3b22504569c2a0eed3922836fca4494e1584a783b3c1c5e0eed1895518561ffe521507a783b3c1b9e0fcf31325485614020f0907ff9505416820c4905e7828bcc4c9541584ee8254c1ffe60e5079e822f41ba60bd3067b823bc15fe096907d69b594164a0855072a83bb414020ef304528329414be0b9f07308678cb2ca1081134f991941baa0bf907fc82b7419ba0adb044f8387c143a0e7b067d82b0c6e1a09bb06dd83eec18ba0b5b046d83b6cccb2) (ReplayFast.packedGroup 2 0xfff28ba835a4146e098f0757835bc11de09ef33ea545d616120fff233a82ac411120bd707478373c1f9e0e2f33ea519d61ffe6c7505d2836dc1a9e0daf04af8337c15be09df07ef93952d8eb0bed04ee8254c1ffe4035285a83cf4117a0cbd04c18110c14860dd305e983bdc145e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| pos 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| pos 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| pos 106 ||| neg 124)) (b4 : f 4 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 41, 65, 87, 90, 113, 120, 153, 168, 193, 201, 207, 212, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 212 ||| 2 ^ 249).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h41, h65, h87, h90, h113, h120, h153, h168, h193, h201, h207, h212, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b20 b32 b43 b45 b56 b60 b76 b84 b96 b100 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6a0ffe83ff40ff837fa0bfd80ff077f41bfa05fc19fdc13f803fa1efd077e037ec35f815fa02fd0e7e067ef027e047e803f43ef81efa077d86df02df406fa1d7c0d7dc0af832fa097d00be0f3ec1cf80cfa1a7d053e013ef871f031f43eaa0f5407550daac16a806aa1d5506aa02aae19540955023e8055021f61e540e55003e819507ef78695029541f7a07bc1bbd82ef00ef43b7a0dbc05bdc337804aa1c55062a022ac10a800aa09bd0fca07cafc0f28372a01bd0f5e05ca83af606bc1abd01ca87650365702ca0cca826541578032b0f4a074a81a540578352bc3978197a04bd054a014a8725608bc0c95005e812507cf7044a079e81cf43678167b019e0f8a874f41a781e2be053c07150c9e824f004f43c7b071e031e80c543a28347b8345028f40a2a023c1c3d830f010f4322a083c0915e003c01150fee878503f760e1407dd0dee82f700f77030a0eee868541bb80bbb0cee050a808543828182bf810502054002a1fe40fe503f2c37c817ca03e504ee0ef2e01dc1edd076e83790179619e409e500f287b903b9781b906b940dba0ae41add0172c15b839ca0ce50272016ee08e400e50fb2873703d9607641b6505b2833701377c06c811ba00dd0fae0eb28359605640f5d04b2805901d770f3207328699414c804cb0dae0e328319408c810cbc00c816ba1fa501ae07d2c0f483aba0d5d02ae0dd2e0ba403a50cae8257005761e5c0e5d0ed2819703697e1a5c05a50cd28269006943d4b0752035286a941548054b87290329414ba025c04a582290717418ba00a41f25e0f24045d039286c902c96085c03250e9283490149704920f12838940c48344b05120112870941848084be08241fc507e281f106f14178b0ee206e2817143388038b87b103b140d8a1ac40ac580b107314198a005c08c5e1f441f9d07ce81e706e760f4407450da282d100d170ea206a2815143288028b0f220722819141738348bfc07383b3a02450e220422801160d9c0f8502ce86670361702c204c2806143d081d0b03420d4282a140508133bc0338390a0c8502420442802161f041e9d078281c100c170e8206828241402083c0b07020302868141408380be04040805000287fe03fe40ff3074e0dfc81a7417f007f3877e037e40bf219f809f9807e07be41df206f81af9e0af802f90e7c833e013e608f800f90fbc83de06a77054e014e87274193836f305bc01bc875e409381af3f02bc0cbc825e402f03cf20679869e009e438f20c78089dc08f010f200790fdc004ec3e381f7207b90ddc05dcf01dc078e876e40e38363b058e018e836e40b701373806e07ae41d7206b81ab982ae00ae43a3a0d1c051df0c8e048e872e402383c3a0e1d832e01874343a0a1c021dc383801721f39060e079cc0838103a001d0ff607f6f03f60df682fb40e703673059c01f680ce43a703bdb837b014e43272093805ed804e078e41c72063819edfc347014720239061c04f6810e6083800390fec83f6007b703ec0dec87bb41dd807b306ec02ec8676403b03db3c1db00dda1aed05760176873b60cec04ed036c86b602b67016c0476803b439b03edb07b603b68336436d809b3e08d800d907ac81d606d6416b301ac0eac835640ab032b38256005643cb20e58065986960296404b21c580c59e04580859002c82db00db61d6c1f9907cc81e606e6705cc01cc835b43b301b3302cc0ccc815b432d812dbf04cc00cc805b43d301d32069986a6079b41cda0c980499c11300cda1a6d05360136c38d818da046d0436004cf0f8c078c81c6436301633018c0e8c801b41a300a3386460246402321e180e19818606864143202181c19f0fd6060c8106410301f5a001987fa03fa40fd21be80be9c07d03bd207ad0dd605d6c07581bd205e90cf404f4f00f40f74876b41dd00dd30d7406d682ba405d039d3833a016b409d208e800e987da03da40ed21b680b69ff0cd601b4875a41ad00ad209ad806b07ab432d209680169c3cd01cd206690d340534c38d018d20ead03560234f0434003486ab415580f5202ad86ea072b417520cac04adc0750115a00ad0ed40f96c1b500b5219a904d40796f806a01cb43d521b2c0ea90596c0d5005521ca906540254e08a800a90f9483ca01ca61b28032d0594874b034b780ca074a40a5219280929804a078a41c520628052dc14500452192d0e140614c0850125a012d0f160716fc0c58345a0a2d01160e16830b6082800290fe483f201f2702160de482f240790105b00160ee48372433901393c03903f9a1ec9076407e6c0d9035920ac90e640664e04c808c903e687d206f3607480bcd01e686d202d27c3a903b9a0dcd0ca402e68673609cc094900e68392019270f66076681b343598159b0524012480b343998199bc0998119a00cd0fa607a6c0e9810920f890da605a6e0388034d0ec4875303536054c05890cc4826200627f0f44074481a240510329a094d8053079341c9a064c1a4dc1498049a1f0907840384c36101612030902840e26f03040626868240898109a004d87e303e3404121c080c09c0f18371a0b8d01c60ec6c1b180b1a198d04c600c6f87a303a3433e2068c1a8d0546c0518391a0c8d04f80246e088c008d0f8683c301c361b0c0b0d018687430343782bc00bc439e20cf004f1814306434121a08f000f1c3ee01ee203710eb80086c1ae03c1a057107060cb8fc12e002e21e7107380338869c60a70060d0d068283009c70e380638811c410e000e301060fd883ec40f603763c1760381a03b10ed802d8c3360136201b106060f58e0eb006b10d5882ac00ac61cb00cb10258822c002c7c3e60081a07310d98040682cc603301d310698814c064c704980098800343fe83c6307180318868c404603863c18600862083100180fe8c37a007a21dd106e807fae07f41bf50ce88274007461ed00ed10d6882fd02b47f80fd00b443bea1cd00cd10268c01a03ea20f5103a80da8e03501d5106a88154065460df4095100a887940394781940694414a2025004510428c00a03f220f9102fa0cfae09f41b9105c880e4076460d9005910cc8807d00647c3de83d220ef5037a0d7a83a4606901a91054880a4072470648024882244012015eb03880d8880bd439e819ebc162006221d1106880288c3220122201110f080708e06101a110508813d008461c100c110208820400047e1fe00fe103f086f802f8407c3047a007a877841bc00bc386780278403c21ee01ae187dd03dd439c207740ce1e1b7408e1007087d803d8607601b6105b080d802dd701ba0eba835d43ac00aeb06b002b08658412c002c3e1e600e6103308698065d412eb00ba05308098438c018c381180218437420ba003a18768079d41cea06741a75e0a7402750e3a831d0368605a019a104d08068011d7043a003a87ed41f680f6b0f500dda82ed407683b6bf836d016d41d421aa00aa10150c3940194219b502500450e09b401b50f5a802807c860f2007210d9082c803ad781ad06ad406420ab402b50e5ac3a40196a0d210290025ae19200921009087880388606201a2101108708022d7c016818421f35079a039a8108608201b35001082cd03f0703e00de082f041b800b830ce004e08070406683a6bc3d801a6a05350c9a0760c12680d821ac105600160e0cc001350f1a8230003060e341f4103a0818d068d7e0a3402350e1a830d06d04168301a00ea0835040a8032838250079041c8206401a41829000904388204340041e078008350dc082e00760600340d8102c087f503f5703ea0dea86604130017ab00c00f4081a0435000503e1c8003d50eea83750175419030cea04ea807543da8090383b50220401020f00070186c002c043a020d000501e0900010107008180068060a0006d50100870006b57056a016a8300439a819ab026a02008235410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f629fe4c20cc2cd52fc98fff82a34153d27c98f698d92277930d0d0bbe8cf262e6a375105214f7266d220d3496e4c7e8c12063d21123087d8a53930c0b0b158f4843d713ec98f6987eaa5d9308010b60833042c12267104e84cb26180226e1040d87fac16821611049882a6c13361deb050d82b1c3e0e2ae093a4c2fac2fd6085a95a4c78c41262095116444f5263da616f296a4c78643eb135498576878747a421dd50bc18dd441a693e498ae987bcc3eb136498b7987d624c930801059087c8415713249869085ae244931ed30ef94f126159208951a0882d6a48931fff04e587f2c165a084c9024c7e8c3ee6176b0fb185894184a091895c4c206c3fd533899ac48262247131e4b0419857cc3eb1358985ad8276c159229898436825442f5121898b9482f927d131ed305b54ba262d261f629b44c7d8c10660cea9d44c77ac2fd60a3b069d8ed8279131df50b3a4b22612220ac89a44c7b4c181524898681878341885288985b88352261131e89063487ea41a912f09848187d8a6e1316ed1fd085c0c6ce12b098b76820d42f42173d06064b4262dda0cdd1e04494262dda086314048785416f20ad9160485e7443e217e30b9687bf41aea3c098b6e8324a581316ed0f8183034197a0c789404c5bb4112a27f10f8183034197a087893f8c30042dda08630bce887c42fc620f10f9282d5415b20b4106d0876e243e30c010441830343ca60ba10566830d255e3166b0f68820cc15653cf18afe834643c7134f184008774c13e628f196508260261e3170d1db8483c610c6172d0f89835d26ee3162b0f0e49dc63b7a3b7197e0898844a4223718f9982acc3da608330b1582dac2cd626a098b8c32cc4ea20b349f38c78743da6162a9b38c7cf43ca52671953882eca74e332710b794a9c617a60cb29938c7b4c19152271843182a0c40c12c7184f985d6268e3099b1dc88286c2e5a30718f83833b240e30c01135887cb44dc20ced040d82c1c3e0e1feb0f2d85fac143616db04cd858a418e20b410fd0828c46d6309a1054449ac618020989145887e8410c20b410ff58a0c410361f5b05644a2c6131235311da0823b415120d070f83877ac14360b5b04cd8f4c615920aa905184d4c613120863191882b2416b60cdb0ef58786c1a0e09c71d18c33b42e5a26509918c26241b521ea9051882a243d363831840d8796a506308630af587fac3bd6081b068387b1c502226e095e8c5bb42c7a0a3d0f294f746508216890b7c8781412e139d18550878c253a3086305ad8336c3bd61e1b0f3d8341c138e08950676823b42e5a36109668c262417522611044a85cb42ef60ced0f0d8221a5ea30b351ba8c31ac4ea30bd305254ed4610da17a895a8c78742efa0a4291a8c290c7aa309f305e9831aa6aa33a4105644954615920b5b066d877ac3c360d0704e3823b44ca31fad0bf14e946131208630fad835ec2e0e1ec7137082b2411da0ba90636822547f2308930bf14be4669420d3a9bc8c35ec112927919e488225277230989043182a6c13361deb050d82d6c158e1f07056485f8c18da08ec9f48c2cd45d2317591b48c792c106615f29d48c262410c61f931cf085f8a792316650bf14b24665c2081b137049246180216ed04ca82e542bde1f2d06768b1842ce9271184c48218c48220ced047685cb44c220ac905ad8336c3bd61e1b0f3d8271c112a36118b2985f8a4c2309890431831b4175217e3044a82b1c68231deb0f3d490467fc209889c08c206c2e0d2811847685cb440230c6d0bf14ff861a0e1f070443877ac14361e1b05ad8266c2ef60ac90b18826a4112939e185638271c3bd61e1b054d8336c41c216309370c5c1c3d8e2ae19b00833b265c316ed0b438231c2f3a34e186d1858f42f4538e185dc824ec3bd6173a9070c36a415913f6184c487a6c3eb620810b184ed862db20a3895b0c20043d12098106a482c8410d21ed092b0c7e8c3bf21ec306098f98242c30c550fda4f98610ea0d549730c20043d1216610f3082b4254c31fa31f2088c8414853c619f2087d8a58c334a10afd4d18613c20d489230c24ac17a61f6a9430c2b1c60c31deb068348186122617fc9fd0c7eb42e060c0c9bd0c7b4c4f4316f30bac4ee8615da1fa30b698e6844c413da1857687e8c3f662fc11cd0c7b4c3f7a087d18c0486862dda0d5d046e85e8a6d430da50b5c49a867c8238a09d50c200468021e889950c273416bd22a18f9c82d62794309d9046c4b286153217589a50c5fac160d24a18bf5826ea71430aed0fd18dc8410fa3d2118a087d8a6e430aed0fd187e0c18861fbd1190c2d4c3ec53d21857687e8c10fa2ec09290c20043d12302104c085a443da23f410534835224c430aed0fd185b4c3ba61fd30f6982f4c10661fab0fb582cac738130218f448dd047f833f4106a44bf0615da1fa30fd9831cc14e61ed305e9820cc3f56092b06758e7067c821f6305a98c50418862ec18b01878726d831e8905b78352275831e890fff879bc1a9122c184e8823043eb12cc18476833b44983086d1c60c7cb4159128c184c4825a41ad20ac89fa0c21a413221ed09ba0c29a419c209d09da0c296c3cb61deb040d82b1c2e0e35419b00823b24a831e890fd1879243ec5314185a982df414853e4186a98240c1885364184aa85cd24c8315d304354e9063bd60b5a9520c7874648309810595820cc3fa52c418bbe82ed268831fc90676491063d8e36011bc04a10618021feb0f2d82d042be20a889bc0c7a6c3eb6170715c0c24c43c6209890476833b41b520c2905644e60610ca0ac894c0c77ac2bd531818fd587e0a43030c250b2282f925d030c010ff58796c151216890af888a062ce20b409e40c59e415712c8186d28240c13712481867e85894107128818fad878c44103095105644fc0615920c5105a04dc063cf20bd89380c262410c61f5b0f6d835ec3d8e3601044a829942cca0ac90bf18784414e208ad0b144d806600208629300c30043fd60abb0add82d042df216710b024d00613020d490ee982f4c18e530018fa98334c2fc5) (ReplayFast.packedGroup 6 0xb7b0ef58286c4732099b04984c9562baa0980912ac574c1796174c962ac7a243f661dcb06a482ca41152174c902ac20043ffe16e1066087d04165a164c95cacfa5418dd339585738359c5cc21f33065987b4c17a6162b05258985462293e95840085cd4166a31150f2a8575464813295862e88a563bba1e1c9e4ac795413012c959db888b944c292495844687c7a712b1ed104e88fd042d220ae11d504bc563d121fa31ed0835247e821f3305598ef943da60833067e82dac2cd63c60988ac2bb42e6a0b350b2a8d85613aa1e1c930ac2bb4137a16bd0f0e4c85615220d48910aca0547dca1e4f0beb8799c76e20a96940ac20dc1ace094f1db885a5a5fcb0cf70ef78b724129d3be58f9982acc3da6083305b5859ac4c0935e585e18324a4bcb2d850b768a6942e3a0c9d1bb24fb9610aa26390b9a8d4e47d12084a9572c22342bdd32e586c887b4245cb162b049582cac3da60bd3041987ccc18e61fd312904fd9613e62a7104e84dd9610c60a83053885a2414b6165b0f2d8256c1ab61deb0bf58206c14361e1b056385b6c13761f870ee3835ec170e0cc7044a8be9450ca17e30f918e69250cb0bc304568324c18720d0497d2c218c150625a50f9185f8c178608ad0649858a418ea1ffc92d2c2a0c734b0bbd05d14a696131216ed04318e314464a1f2d0614822b43f92096d1cbc8eb14740a081b0f6387f1c2fc61689052d8356c3bd61e1b06438331c2f3a2bd105d148c9672f20c0104318d0942e8e1f470463877ac2fd6081b0af582b1c2db609bb0b8382d042eda1e711dc2858a2684b086318128368c17863dc49812c5bb415060ca31d6285e7417860c870bd1877ac130e0bbc9ee2cba04103617070f63899442ed929c58bac87d8c7d1216f29f62c7b4c5d8b1f3304e84db163bd60d0711c24eb162dda08630f918328c2fc6179d0f638206c2d0d38c58b76824743e3a17c31da28368c3e462df914a24ed16180217470fa3877ac2fd615eb04dd82d043ce23e0494a2c30042dda08630bd1886843eba284505a0879c41a0a1ebb0add877ac10360ac705e3898a2508b08630af587fac3bd6081b0ae387b1c4c513b858410834141786265091c2c36b42ed93d858446823da5b0b39790b768c2142e3a0c9d16ec4c61615da0afd0af0827443e660ab30f69820cc2c560b6b0b358d4e410860a4304ee8a2162b7a1e1c9842c300413122c050f91888143e5a0c290fe48b8142f860da3105c87d1c3bd617eb0af5826ec16823e05858c834125c0b3a05040d8fee24c0b353905214e8162dda16871b3c85e72440b26e1040d8ba02580b0863197c8b7e44dc20ced13bc8206c1a0e0b070be18231c3bd617eb10d082b1c3b8e262896fcc5bb410c608ad0bf182b1c3d8e1deb040d87aec2e8e16870bce85f0c737132f984c485bb410c6091d065189de43e5a0c29045687f242fc636791bbcc206c3d8d2779843189b8419da081b06838cb843bd60bc312bcc2b1c2fc53979853885a24497224a10b2d4f9e63d8e3fb90bf14d9e6180216ed0ff58346c2f7608fb04638cb8416820ba3049e87e142eaa0c050b104fee62e0e24a897dcc7c8c2fc537b99c9c8d4e24f731fa3177485e0c2d321fab0f698b6e618160b6b164087d8a73730c0104c485bb410c608ad0fe48341416321f5d05a08268c3fd61f23040d87b1c2fc524b9860085bb413d20be90b02482e6131216ed0f5d8341c2e8e0ced0bd187f243eba0d049e9cc22b44ca12d39852a826026a731fa306a988c8272730b6b0fb587b4c17a616f31a78820643eb12639868682bf468712a3986d1826141209223984c48954410c52c3984d88a2226873085519e4490e63daa09809c1cc2b243ca21e30981cccea4133520398f3d82dec2ef61deb050d8786c16b6099b04438ae027bb30bad0bf14b76613121fcd126c88d6415060a5b0f2d8256c1ab63b410ef58206c14361e1b056389b84170e0cc719ac4936615060b5b066d877ac3c360d0704c385d1c138e08ed06768cd66177a225891acc5a2415120a711ff44d5661a1a2559857e8290a72b33a3104764a5666cb208951c548361417860da29b2cc218c164a0a050bf187c8c1b452259843185e8c17460d13122cc7e4c2fc53859844a87fe42f0930598f6982f4c16d60c6b0fb1833f414853b998b448e0c44881339994b482d0247330c0104c4857ac16b6259985a08284415912999860082fac13760b41041087f042c092699852c820d42f412a998fe187bf41925229984c487d6c3bb63b5105644926618020989049882a6c2d36099b0ef585fac143615eb05ad8276c158e16db05bd87c1c16823601170c82b2410ca1ef114c44b8661312086306388b064145208ad110cc225418ca17e2960cc218c2c521f6d04528994250330b1905aa85882403308ad0bf14ffa63de20ac897f4c26243ca21fa505648afa61a4a089499f4c200415da16950f4a827bc2e1e0b4d057e834343b963ee99f648290a5dd3292905764dba6131208630416830b43fde172f05e782db4168a381117404e3a66ed2081b1874c7cb44dc120e98f44829a410d20d489bb4c26245d02081b0fad85c1c3d8e0ac91b00821b411d92569852d877ac3b75296984c4857ac3fd61deb040d82a6c510126698b9685f8a74d33b4105444a9a660d208009934c200415da1fa30605858ac3c3a3d21053e8c1a664921eb89034c2bb43f461fbd043e85e0a4f532d4904c04eea617a609f295d4cbd44148533a9850d87c1a47531fff0635859ac17a6083305258332c435131a98f968d1c243530d350f864faa618020ac70f63877ac10360a9b0ff5824c47953161105a04b2a619da28610bf1492a63f5a08ec9c54c262410c60865063282b242fc60cdb0f0d8271a76531deb05634aca63f461df305b5823645a530cfd0fb14d4a6107217831c94c99043fe5292996e4878742f063ec90b154b8a617a609f30fac498a6192617e29d14c2004774209809914c2a34104d2229857c82112785315eb0ff5877ac10360d070f638d502605308d91e40480a67d12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed3060582dac6a79200385b587d8a7ffb0afd11fe4bff63c62093105288f2a277fb0b6b15fecfb24188533fd969e82daa47fb0a431c9485f625bfb16511e544d7f614ca1e51044a882743c6131fd8f2985f8a43fb0b5b066d877ac3c360d0704e38abf672b20862997ec7e8c7cda0d590b7987bcc3da615d3060582dac3fe6253d0fb1858945799277d84928206c4e012b7d8f9285f8a66fb1fab052148df63d8e3d7d900c89b825afb1e89055285f94727a33dd06a44c5f6131215eb0ff5877ac10361e7b13708a9f614520894993ec5b6c2c51227d8638858a411c21711058887ddc3d6e1fc51b8082bf43fe62641052149ef6151a0c169ddec300410c60bcd15b682d0418e2168911768296c768208ad0ef582eb44af12ebd841a8316416a217a09d5ec26243d361f5b1c1c48af62be20b409e5ec574c3de52cbd8ae985c2a697b0c0106d08268410f128bd84c582f92617b0c0104c4878c412620a510f2889662767b0c010f18824c413421fc105a04b4f63da60b0a9a9ec7d8c4a7b09031b504e4f63f460991043482ae418160a0b0f698574c3c661f330fd585dac2da20a431f2087d8c19fa08fd06084c0f6133633a906764ff7618020a8d0f18824c42ca20a1105a04cf763f461fb3053987b4c10661fab06758290c7c820d7d0fb1833f411fa1eb70fbb87c44127132dd8fd182f9464da16b8966ec3004151216890b7888a0251bb1fa30bb182b9c1a6e206904af831ac6aba2b5d85e987954149617349eaec31bc50292d5d8aee878726abb08010fd5831ac2cd61ed305e9820cc2da61fb3052582acc67392a5d8fb18c97648c21e1c912ecde7416d53c5d869087b4258bb0c6b05e98292c7d29385d86598a17641d21ed0982ec2494139d205d8f7885ea27f3b1e1d17cec58ac6f3b1ed304258fa52773b09810aea82cd2673b098110748f676166a0b210f684d67618021e31054d877ac2bd609db05a085bc42f51369d90d089a76104632e09d4ec262474a2081b0f2d82a243d5216a9124ec23b4112a08870f0d85dea413b0b7b050d8266a5e3b1ea904764dc763d121fb31d36826441a91331d8600826241506241d0410830842d120a5b0b2d877ac2fd60b5b051d85b6c1a761f87056485b642c521f2d05fe824e2483b0c0104c488fb415920b5b046d877ac14360a5b049d878ec76da168891f6c2c4418e21689052d8ea242cb539ed84c4857ac3fd61deb040d8296c1a0e1f5b0b448abb6781a0cec9976c2b7417f922ed8b448e0c44dc12ced843182d6c2eb61deb0bf5879ec1a0e0a7b044a823b42ca609649db6c7f0476c12b6d84c48218c3fd63c29040d82eb43eb61ec71370880641591216d9e9085e0a7cdb0c170fbc87ada6cdb08270fbc85c9a74db1df306058c0a264db09030f1287d8a78db0b170fbc8343a68db2cb51f468a6341801286d9816883a260db0a5b0b2d877ac2fd60cbb04dd8eeb62df2160495d6c578415fa39ad040c8b6343eb21de511a84e6b610023cad04e88779414861fab1256831aa4d5b08010f4485b4c3f6622ad990a82602795b08010f99832cc495b1ed305e985b4c13e63db49056c7ccc19661ed305e9858ac13e624d516c688cb653ea17589e96c7ccc19660ab30f6982f4c1066162b05b5827cc2cd635391316c2bb449aa1f591df28310c785b1759052e8d0b617ba1e1c9216c26943ec5382d8ede824d2505b170d0b774c0b63f660c730f6982f4c2de6092b126a87d62579b0cfd0bec4cf36100209811d508e4d42da535cd9bd085b4a4b9b0a030f0e4e73613a21ee11c4a4c7363ed6353890e6cba2418853ecd8b6482b225d9b164f05bc8223a4d9b0aed0b698774c3fa61ed305e9820cc2de61fab0fb582cac3eb235390f0e829741485374d840082bb46c9a09d10b70826047a9b16d30ee987f4c3da60bd3041987eac3ed60b2b1a9c8ad426c9b0aed0f998ef943da6177d1bb84893610020aed0fd1820743f7a087d0fc187eac18d6166b0f6982f4c106616d304f982acc471b22c104c04f63610fa1f8296c6c206415c23f650fac4e636183217d894c6c7f34421a2b7505a04fa36180209890b768218c13d20be90fe68e5e415920b5b0bad8336c3bd617eb0f0d8296c3d760d07042d8271c15121e05047682fc417863dd89686ce7d415da1fa304a182d0c1509310d8b8c85812421b09890af587fac3bd6081b052d87d6c4dc216891e06c7f2415912c0d857687e8c2d4a0c991afa85d6412860b43163a4bfd644b208ec9bfac57ac3fd63c290ef58206c2e8e1ec7112c89b826beb25750400497d63b7a1dd69cfacde84191529f5840082bb43d32099904c085b4c3fa61ed3041985bcc165624d51a3a4b3d671ea161705bc8785a71eb17790fbc8783a61eb0c8b054587b4c2ba616f30f15893542eb12b75903a8d6d266eb17591ea48f5d63c160c8b047c832124aeb17590b7987b4c2da61e0b06458e1d25ceb17970bbc8233a4ceb0d970bbc85d3a54eb1f170bbc8313a44eb2fd504004f1d6691216f2963ace9c4150934759fea87d6248eb081b19704e1d611f2098106788321240eb3a3504c48218c14b63b410ef582d6c158e3d3905644f6d613021e990bac4d6d6131226e106768206c1a0e0b07055d877ac2fd616f905ad85b6c53320ac90f38858a2596b0c0104c4880d415920b5b0bad87d6c19b61deb0bf58206c3c360a5b0f5d82eec3fd609c7191a8e8d4168139358f6987b845d8931358f9082602426b16ed061a8328c3c7a09a2931ac5c0c2f393a358fe6859c42d113235860085bb410c609e90af482fa43c0a1f8505e18bee2406b1fcd12f24ff5618321e1c97eac5b4c64d2098093eac7ecc18e61ed305e985bcc3ba62dd58bac8d75610020aed0b4c8b2844f521e1c90eac2bb42baa1791069a859543c3a3d2105cc826e245ab084d05268304c165934d58fbe8787249ab0aed0f5e8a21251ab0b2b0f0e4c3563f46162b049587b4c17a61fab0fb58f9045a522a6091aac206413013d558576898546a721735059a8290c18ba361490aac22543cf6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a6b857687e8c2bba16930f0e858ac12561ed305e987b2c3ed626aa9fd5c2bb43f4638ab0f0e858ac3c56092b0f698574c17a61ecb0fd582f2c3ed60a4319558310a7d5709ad0ba64baae3f4636ab955589aae3ec63aab9655820da555726cb0fd14caae106e2cab196587d8a59571fa305098204c189938ab9995882aa51571ddd1c454c2ae61063f2a9055c275457513f2b84c4836b474d21df104f88eef41591332b8fd18e0ac4c560c430fd587b4c3b960b6b171587d8a42571fff05968bb2a5c570a2304ea87d324c570aed0fd18300c3bba15dd0fb185dac2ba60bcb0fa64e0ae3f4608fd05098204c5b962e8b0621821ac2ba6178b04e5831341aaa2aca96e5cdb2c3d9609cb0f698574c2c560c4b14454fb2e3bba1f4c9765c31341aa936cb8626820da4d9709930ba64eb2e111a17d69565c27543c6932cb84c985a4c2e993ccb8fb587d8a5997080105768ba2c7f160c430b9a82cd43f561ed50f69826042c5609550f0e4cd2e3f6a085e91a5c200441d2355d0660827424a970d110b46881c252971ea506a44c52e47860cec90a5c2dac3ed61ed305e98212c3f56092b1925ca22c1885224b8b698774c3da60bd30fd58c7341485284b902a8304260970a8d11e1823b27f1716d31cc58774a6f170a23061e49e2e10022ba919e4877547929238b85218aea43f5609d51f384962e6c2a0b349cc5c7b4c17a61fab0fb588a2a7d1709d5059a4ba2e10960a4b0f6982f4c16d60c6b1145cd4e418853c8b9bc08e0c41511348b981c878c249170ca906a44e22e2bba1f4c9445c2bb42e6a3295059a4fc2e15da1f3305c58212c13a21735062e856d41aa93d0b840085cd454160cc11f62858aa52171e1d060187d8a42170aed0b9a82cd41aaa1ddd1f3882e2a54170801057685cd4166a364106608787413a21ddd05598ff2418853ff38bbe8bfce18aa33c89bf9c2bb416d61f6b0f6982f4c3f56092b15a84b7ce3c3a0c030621497ce15da1fa30f018280c3ec631410f0e4bbce2eb238231379c26643c393af385d087fd255e716ed17b98218a45e709890ba389dcc6aa134f38b768218c2f460da30b1e87d0c3f2616a297b9c5d0c3e860da293b9c2624118e0cc7040d8786c2e0e0d5b047687aa4151139738600826242dda08631d288206c2f361e5b061d8791c118e369d054485a242de21ea90f7882aa412e208ed06108341c160e1deb0bf5828ec2e760ac7069d85f8c3c7216d91f598a6ce1b460ba310d9c2d7410453eb3843182c8c2f261e59043c4eace10020c8105408ce54104d3cb3984987d8a596716a306d14d2ce688216889259c262417920c290b44833b470221e5a9799c33144e6537338510859d24e6716ed04318c4cc77a617430fa182b4c3f9a378106d18206c118d313384c485bb43d3a099d056987f346f02081b0ff58796c151216891d9e8b54c1536099b0ef58286c16b61f07178e82b224fa73b3d05444ef4e180216ed1c498f34c2f020c410f8e82a7415a61fcd12208ee6410362d530bcd825c4753a2dd91f464cb4e106a1f030ffa4f34e131216ed12a985c74193a0ad30fe68910440723b99040d822543cb60a890b548b54c49b20ac896a9c262417923ac292a9c262415a61fcd1220880e47732081b044a87fac3cb60a891d9e85aa41536099b0ef58286c16b61f0715764c14e3d121fa30f1a8212c3da61fb30ee582dac1a921f6304788788c11993593843188c8c79223ce294c9c262410c60a9b04cd877ac14360b5b056382dec52060ac89149c77ac15363b3c9649c21b43cca26690fb64e24e1a2a20929449cf3c42f393093847e8290a412734130ee6891044e06081b0bcd8796c42260c0104c48ee64542617c90fc087c3c124a09709089c30042f0209b70b928249412e23b989509c262477320a890be48fb8c767934138600826243f9a2441101c8868c7732081b0be485e6c18b61e5b046382a247dc61e31049882aa413421fc105f88a56412e13ee384318266c77220a1b04498c1c255c715fd0bce4cb8e2bd60b5b1f804f38e6bfa089510aa82dec14a20a1b12e14c38e3d1230890b048b0e4141137638b76824f43cb13b63848388d8c66c717eb05f548d8e3c0e09070ef585fac1536175b185e4a58e131208630bf185994112a2463058387c1c2fd60a1b043d8266c194a082904984918e13120ced0476828a418da29a29fd1c26242e5a0ced068387c1c3bd60a1b05ad8266c3c6209310f288b2227347082306d14a68e76460ac898d1cd2843b8d21a385638271c3bd61e1b054d8341c19b62b809951c218c2cca17930fc982ee411da38a3983085cea51471ed305e9858ac18d60a43062185df44b993b2385ad832943bd61fba9191c2b1c3d8e09c70ef58206c3c360a9b0ff58336c61793e238ff485bf25c470d070f83877ac14360b5b04cd8c2f244470d0706764f08e114a2b029611c7a6c757a24238488824c2704716190fac4a08e3f460c0b05b587d8c12060da50f5c49f0e10021e89059887cc43bf123c38f838e70c1436165112e1c266c3c6139c3868387c1c3bd60a1b04cd878c41262095111cc4eb0e3f92303d04984cb0e12622499054d857c42ca21deb058d89a6251870c010b088244467313f4396dc87e8a5e870a230fb14dd0e15da1fa30fb182dac2ed61f6b047587b4c2ba60bd30be987eac14160d6b049582fcc1a4626150fee857742d723ca10bc14f10e18023b9912208206c50820d810fe08926240870989056387b1c138e1deb040d8786c15361feb066d878c47fba208092c1c7a243f4609c5067c4c60e15e221838f44824a443112e838f83823b26d072a030b4d8d1c42fd61f2d04888c9f279072e2906354b20e10021e89059887cc413f12883857a82c0a610708ed183082d6a7e070863056385f1c63f9270395b685eb478512b0384568324a660732030fbb48c0e10c60d7b0f638adf4112925038ef5879ec112929038bf187994112921039aa8879ea7c07098914e882b2414ca2cd1124e4a80e5ffa0c009901c7e8c7ffa0afd0b128290c3f56) (ReplayFast.packedGroup 6 0x17c904528dbde416e1688937bc2a0c112a0d7b197bc206c1b0e08c71cd24b3de180216ed043187fac3cb61e470463897ac1682168906d18247416263efa99bbc218c1af61ec714814b5de2dda297706d1824741045297784c4897ac5bb6081b0b4487f24728d2677860085a2415123e5b1ebd89edc134217b89a3bc26242cb61e5b0bf58206c1a761707049c830a42ed927b786008368417e12bb786968784a676f09890b44828141b4617470ef58e6de2bd60b5b166e82b22436f16ed043187ffc18460cc516cd8965c2d3a099d0af185b9c1a3a0ce30f6f8bf5c566e0cae905bc596c1ab617eb0f0d8591c198e39a2959bc2bb412461e1d0f4f8be741abd35378f238231c734539378600826243cf6097b06bd877ac2fd6081b0af582d6c2c8e1e5b046385a2415120da31f7d82d042de20ac905388208a5faf0989057682c143f9a0ad3116d857742fba1fdd062187eac3da61fb3060582b2c3b962357040d87d6c1af63757044a82a9410ca1fa5056487d3c2d9209b91b6082644172e0a8d18994dd5e2fca2457192b835c43de2395691abc796c3c8e08c71420887ec2d11395784c487d6c2e0e0ac9051485db42d5a0b4d04c68b1743d3d325785448296c3bd60cbb0edd888a248af098917408349410361f5b056487bc415120a5b06ad877ac3c361dbb066382114100a0da292cbcda5c552d39978b448fa5c15113197966e829c415913e9784c488d6c50813697857687ffc15a62a16954bc5bb410c61fff170b82e743dc61de70aef87f341802098906cf8abcc2e8e0cc70ef58786c2bd60b5b06ad85a241512311704918fc9c2d5d3117857687874488e22da970bcb05c15da1fff0fe68a85e11ce0a9f0f2f8d91c7f392c1784c48218c3ffe33670416830b42ece1ef70baf82b8c6eb6176d068382c1c2e0e1deb0bf58206c2bd616470f2d8231c2d1226e7116d87b744bd526e784008300415da16ed12f58368c3dba091d064f878747df6162b05a0879143da61e210b798212c570e098099b3c30042dda2a270af482fa4124e2a671b33821da62cf15dd0fee8310c5ccf3d510bac4d99e15da17771b238d11a54cf1e89057687e8c160a30a7116d857743fba0a23062187d8c3f560a6b0ff187b4c2fa61fb306058362c454e1f85055285f943f4a38a91cbc876dc2d9217b704dc83524184a0d2904a282f92454f1dbb0bdd877ac10360a5b1b9385a22514f0d251cbc4c29e1512256906224fc9e3de215f1132d4dc9e10c61f5b06bd87b1c7c4e17e29193c20042eb2094504e882d643da208c1135687b8412313e2784c487bc418ca0ac90be482252544f1fa30fff8dd6c7d760b050f1187d8c3fc63d871ce38239c104e09230576878742c563d5b0f698799c3f56168d0521833f45e6539c7857687ffc7e8e168916ed87b743c3a162b1ead87b4c2de6084b0fd58310c718e3787054f4e31e588e0c970f8f85a3477313f4799238f11c192e3d5b0f8f85a346f023c8b16a98ee446a8f081b0ff58ecf2728f086306bd85c1c3d8e08951b0885db26c8f0aed0aee85f745d160b349923c7ffc153e3c4784918b11e15da34478f0e8911e2c563d5b0f6985bcc10961fab06218de1e3c8a2b871f4a8842a570f08010b9a87b043eb13d87840082bb4510e1f5b040d897ac3dba1e1d0b15824ac3da60bd30f9985bcc18e62e6110748921c7e3609809243c20043c8a22c09443c2bb4660e09230f0e858ac3da61f3317304ec1e2d123e5b05444cc1e15da1fff120382a7c61e221070aee85f745d16213a9083c2bb43c3a162b0f1587b4c2ba6084b0fd582eac42760c43056a82c0a480f0aed10bd8801c4cf616889003c30042dda2efb05448296c2cb60d5b16ed877ac2fd61e1b048e857ac2c8e0cc705a0887ee1b463efb8b388208a5df7092304c482bb42dda1e1d0b15879343da61fab06218200c7af616a90f548fc0c3bd61e7b052385d1c112a0ba306d18281443653d7b86008262415920bf106388216c66c60b4090bdcd9ec2d12247b05444d9ee15da267b852d8b76c3bd61edd056385f1c3c3a1e45102d491ee3d120989057685bc4159216c905388248c3c3a162b049587b4c17a61e8b0639883a41a921ea510c08773c5f3a09ce9f5dc300415da22db0f6e857742fba25eb06218ba2c10361e9b0fad835ec2c0e17071f6d8b76c2d120a89171d8f4ec168215f1059a824ba7a7709890ba0831c415921ef1049782a9c6ab9213b8fff82cd4153d2e3b8600826243ffe343b05a0831c46fb60ac90f7887cba68770c0104c4826842de215f105648345c17920c309bedc262474b60c7105648e9443de2168d068b4b76e2dda0a5b06ad877ac3c360c8706638c7aa7db716ed0af58586c3bd61e1b0ba387a1c63d522db857687e8c3c3a162b0f1587b4c2ba61fab06b58310c2d260d229badc2bb43fa63f8b04198577451a9235b8f788b86a7ab70aed0fd18788c12461f630f0e823f47dd2162a9f2dc300413121df1108d4996e5c360b409d2dc262410c616890544831c4159216a90f54822542eda305b844982ab240b7162b049587b4c17a61e8b0fd5831cc14860c4304018ba6a5b370aed05b587dac3da60bd30fd5824ac5aba0c42974dc7a2413121fa3043187d8c41d21fe30b0985f8c17ca0aa50f528794c1a920c6d1f664fc6e15da1e1d0b15878ac12561ed30ae982f4c3e661fab05d5831cc188620e9188dcd06c3da1211b85a0827c45c370c7105644d86e3d120c2510c087b0c3e0a1ea50efc82ec41a91341b8f4885a441605381b857082f625037294b06424c06e10021e89059885cc411621e011fd58775a57d70bd50fa64cfae3be20b4091f5c2d342d5a25eb1c08823b24bd716ed0b438231c63d7179d10f5c2e8c16ba0da29775c5e743bd60c869375c2bb449d60a430fd587b4c3b96162b14558787249d70aed153588dac56d6176b0fb58574c17a60bcb04958e9aa56d71fa318b587d8a46d70aed0fd18300c13261e1d112a878aa52d70dad18554c5ae75560aed0f6587b4c3b96162b1d35cfb2c3c39)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21a11e115ea861312086304718a5dc10a61f93044a835ec2ef6081b0f0d8796c110e16890fe485db289430c0104c485bb410c624b311878e7b4112a0b4113c785a2415120a710fe4826842be21df11370833b410360d07058387f6c2d0e1e4705a3877ac2fd60a3b0b9d831ec1a764921048e897ac10a616a2a490c5bb410c6179d197087c644d3a0913059c8238c15b22c4f069e8963a8c430c0104c487ffc2dbe09df0473878dc13ee1e6f040f825e4cd8208950f3d825ec1af60b7b0ef585fac10360a1b0af582d6c2e760c8705638591c3cb6399704cd85a2415121f2f0638829c43f920bc906b882d042f9e1e5f04a282684186209972ea085bb410c61fff27608238c4d3a091d0fce897ac436e17931a5e82d3cdd8316a5204053b0610c617e33a2099602cd830aa50600826243ffe33ff0f58831c414e21fc905e485f3c3cbe6441064382a1c2d0e1e870ef585fac10361e1b054d8296c17b6093b052385d1c3e760a7b06a387d6c2c76161b054482d047cb609a10af8830c43e5e09970b2295504ba83170d054f5b50610c61653052983032aa8316ed043198504123a49410429887aa92835f010b518770cc901614184319b90410a674410b515b90610c60da306618208c11c609130fff87c6416721e8f056c87f143fd22c4f0bfc8200c2e16264106215d1063ffe1edd39c05910610c6590130408238ccb021edd3dc05c1061802174704638331c3bd6081b0f0d857ac3d360d5b05a08dac418617b818fff82a7c128a5d80a5c0d4e043f457381aec082a7aa7031dd31fc582f4c3c063ccaaec0c2bb45f3a1e1d188a8da44704565818b7685e743b866481354088684192628450ae38771c178e1deb0bf58206c16b609470b2d8a104f5030a891f2d85a8ad5030c010ba38331c3bd61e1b0af58251c1ab60b410544877c42be216a2b240c7ffc4bd6081b05e38324c1afa0a43162e82a7ac10334df2f805020619327f01987a87a12be0316ed043185f8c96020ac70f63824743bd6081b052389a7296030c01043185f8c158e16c70f63877ac2fd6081b052d8351c3fd628413300897aab20316ed043187ffc2c1a7a01054f8927ce4021e9b04298206c6a6e091d12f559806151233eb0b515e80610c61fff047182a7ce4030c010fff85c34493e0997054d87a6c3bd6081b0af5831ec3bf61e0704a38796c50820b410544825942ca21df105d0859b4181a1f030b51897aa67ff1fff0b448296c2cb61e5b06ad877ac2fd6081b0f0d857ac16b60a3b065d831ec2df61dfb064382b1c123616db069d826ec3b8e1e9b0bfd8331c76fe160d124f82a7a76ff08630fff8d57c2f9e34df0bf187f8c3ffe0945195f87e942db20b4f131089efc2c520a9f13b88b1fc132e09110fcf4b1fe3ffe277104cb8784447321e8f0f1082bf474520a5519e449efe131216ed043187ffc18520cad068985c4c12721f9f0f2f8368c3d1e0ca3057e85e743f3a2ee913c582a7a657f0c0104c485bb410c61fff0f97825942e722e3f0614832b41a2617130fcf8368c2f46163d0bce85d743eba1621059c82d043d1e0b5115d6830c4132d2e3f8b14823843ffe283f0f88824443d1e09970ff48c0b441d220ad04e84a0fe3ffe0a83065a87e7c73be1e8d0f0887a3c3f8a1fe9057e8fff410720cd9112485fca73bf0c010b7687ffc617a099715d687a3c16220b4105a88cb4c2f3a1dc304fe8324a69bf1fff0549831942cca1f2f05a785914193217590b79827cc3da60bd30b1582dac18d638a09aafc7a2410c61fff0f7c8d17c178617e30632859943e5e0b4f1ed0835243c8a0c9904788cdd268bf0905151c85be270bf08630b3287e942fc616f90689824126f3f16ed043182a0c12720a390b898cbb27b3f15b90b6c4b67e111a0a5e9acfcc92c1485259f84c485bb4150608ad06148da7c65da0a389b4fc262410c608ad061485f8c127216650b6c4b27e195a16289a4fc7ab41725249f8fff834342e1a1f9f12118265a7e3f09b505214bc7e131217c90b9285a2415b20a5b0ef5828ea7a3f086305ad8336c3bd61e1b06838271c11da0ced0fd68fe426c3f0c0104c485bb415060b491d77857a418821f1d054e8a29c7fee31f705468903c142e08ad1db8876dc3f4a2def0bb68cbdc2e0d2def86d6857d413ea17b90b9d822ec3bd6081b052d8316c17e20a889d77c300413120aed0b768218c715e0a5b0b2d8796c1ab62ddb0ef585fac10361e1b0f6e824741936173b065d85bec3bf60ac70bed826ec2c8e0d7b0b838331c3c3a0da305d1858ac127a0a3d0f1e87b4c3f560a430621835f4111a0a8d065a8d6bc2eda0a0d1f57828a4115a0d81044a85f8c2cca1f509ad7c218c3f5a15f50bf185ee43fc6324e9f57c262410c6176d051487f24115a08951a3b8208c2fc6171906328eeb2715f09890b4482a2418e20bc90be4829c43f920801060082bb42dda0863044682a34499e081b0ff58791c118e284112f582d041b462d7705d187b74127a0a3d0f108268412261fe30f0e858ac12560b2b0f6982f4c10661f330b798212c3f560c730fe98290c1886098116e48893c2f72173b0ef5824ec12723ccf10748d33c490e092e9e67c585c15fa0a969a67c83a47a1524cf860082bb410c61f5b045d859ec1af617071ca3822542eda08e30ff1836b42bea09f5162782d047af63edb0fd287b743c3a162b0f6987eac1886324f96e48893e5fca2f9d0b274b13e180215f106d085ee412c9284f8600857ac3f360b410af8899dc12c9278f84318296c3cb63b410ef58206c2ca60ac71ebe4963e180209890b768218c2d120a890638829c43f920b41067689b842be20d07040d877ac18b61e470463897ac16b6173b063d82e8c5aee0a3d133b8238c12c9230f84c4835ec2ef6081b0f0d8796c110e34b29887c3004781e3a51040d85e6c3cb62cf70b448cedc1b0209709e07c26242f920a2911764903e13123537040d8e51c3f9236f69ffbc262410c626f718fb82b2416b61deb052d8291c2e8e168906d1828141626082298fbc2624514e) (ReplayFast.packedGroup 6 0x6f7125a496d26192e6b4984e685a5a96932e6139a4c200415da09812aa48b524185e1fcf0f0e535262dde09cd0ef75552610020981050c87d62f2931dd72ca4c2734106d6949851f9188412f26e48a8a4c8c3c89420895063889e3c2d116e49860082bb42dda1fa30431927c41b020c710b448296c2cb61e5b06ad877ac2fd6081b0f0d8326c10760a3b0b9d832ec3b760c7b0b7d877ec190e0ac70b6d826ec3f0e1dc706bd85c1c198e089513c785834c0126e890bf1822b4a612176d0b1485e742d5a1711058897b4415b20bc3057c857d413ea54093404835c495625c8904a18350c16c615e72ab85ba262dda086304719ea8416461653052985994728e0ba30f96878f4196a0a8d0fa882832b91316ed043182a0c2fc61fe3045685db42c5216ad047085c4447320b11056c94c242f3a1ffd1af282be42bea09f52e3095024d0120d71255890c2475660a66a984c770c43420c92a184c20043d121edd2f6882f0c8d626109059887cc41162301b05ab8775c2c320945351858426c4121fa30afa827d4111e40910f8f9502415fa1fe90fe28dfcc3f4a35290fb18240c2c9d6209a358857d413ea5409065187e94b962361eaa04c5bb412ca17b9045e8dd8c174568098b768328c1746093d06225802610020c0105768218c19d20ae90b74831dc3bee080f3ef885f8c115a1629113e82084176e43f185e183412fbe316ed04318238cf54216651ca382474663a15b70f968cc0c3d6d49f184c48218c8942160d2230943c411c67aa105918e4dc481e08950538831942cca1689052d8596c3cb61deb0bf58206c14760cbb0bed834ec13761f871ca385b642df20c290f968de7c621950f1acb087b7497c20d7127b89bdc6101e6ee0a7b8c20043d12637105408252415ce15e739b8822343ccd73719b268b98464516371857687e8cb0e20a1d04a18350c16c65571845b945c4133d45718f9985bcc3eb20a191d50821a465c95171844682a3414be56710bcb579c63e9a1dcb0f698212c166956718400931c42e6a0b35042a829542baa355d04c08ea84148616d3043487b4c7e154c7184258292c3da60bd30fd98b15470b958718400830043d1209890431952c450820ca30af88206c1682163b059d835ec2e0e1ec70af5822542fc61deb0fd2822b414b60bdb0b6c85db42d1216ad0f58829c41792088d054687c6414725c61255891ac4e5621f3104588c06c16ae1dd70b0c82514dc6146b1863787ebc175e2639068752ac667d216eeb958c933cb96262b1864b8593c5e2a088eae58cf5742caa3bc9110a8323aa9630aed0fd19c344be021fe33a98820742ec60d3704f6881a4115e1fcf0fd5821ac18d6166b0b2287b4c2ba60bd3041987ecc3ee609f30559974c4151a0d96ae98c83a4464e1e9911265d4c610021e892e1887a0416621f3104588792460360b570bab859142c321dd73718da8c465c2081b05e382234784617d706be8bfcad4630cc305fc820dc1116165504198572c14995c318f4487e8c83a216c50ae287abc145e16cf0b229af44c4a21e213b8882ebc10020aed044687ebc6c921ed30b69858ac13021e1d052a8ef22d7a30c0104c48218c3be20b410af5877ac14b60bdb049d85d1c2d121f192f6882f241226088d059c87ebc1a1e1fe91ffe507468da267910f1757b4669c216ecb768c77c41b5a0b410bb68c1842bd546d1b46883004d9a21e2105a0989442bd61deb2f808341c115a2384b668c3004b6a208a30ef88903c168208ad1b62857aad1a31e4504a282b3ae1a30863053885a2414b6165b0ef585fac19760ac704dd85be42fc60bc3048256d469aa26351049795f84151a0d16b1a8c5fa4ee220acf05388c1b42d114d51aec885a2414e25651054692544ee22088d204852546afc20aed0b4b82234152e08551b2487b4c2c563bc90f0e55946139e7711124a87e8c6fe61f630f1189f24b8a1525185468325ac4a30c0105a089d2417e15c518f4487ecc1916785106a487a643d4a1e84bc28c7a243f461fb30fc58772c16d61eeb06a487d8c3d4a1ead05c9823343c0617d4b3c8c200415da0a950b4a85bbc97231fa30f1a8c14c10962e8b04c9880a2bb230801060082bb410c60a5b0b2d8796c1ab61deb0bf58206c3c3615eb04a382b1c2fb61f7b0f4d85c1c198e0b410bf187884115a176d0b568d3cc16ea3fdd044687bd4178609130faa87c6489220a950b4a95182892340913b889ec44197e08bf0f9f85cfc167e17dea048c2bb4139e15cf0ee78be74c8c17711840082bb42c320a1915205ec463f461fdf055f85afc3d7e09bf3c8887c7c6fe61f630f118d9243da61f8b0ee585f54119979118fd195f842d2e0a97042a8dfcc107e1f630adf8788c3b7e0bbf0fdf831fc2cfe097f0bbf823fcf0221dff05ff85ffc1a7e1ea30f1f85bfc19fe1f7f0aff82dfc1afe4011049f5e04613fe1eff057f824fc3efe0b7f06bf900463cfe163f053f87ad410fe17bf061f55f86100226cd181687d64130236911a6752f861802086305448296c3cb61deb040d857ac16360c7b0563835ec2e0e0b410bf182254115a176d041a857d42f422699062c82592ddc30801057687e8c10c60ce9057485ba43dd21e27042b831dc3bee09013db087edcdac20d7105448296c3cb61deb040d82b1c1af617e3044a87f8c154a1e4506ac85bcc13e61ed305e98322c16d60c6b10e682a12f6c32841040d858ec16760d7b044a87e942db215b716be89ef2dac31e890f22835642de61ed30fd98322c50355961860085bb4150671618bce8321c150e16870f43877ac2fd6081b0f0d8296c130e174706a387d6c2c36168905448f96c168215f10b518e692b8c30aed040e85a7c51ba0d96aa30cc14c2ddd64619ff98787288c316ed048e9ea8496021dc3045697a84112a6da106d18b76c4bd6174705448206c3bd61f5b0b1d822ec2cf6170705e385db4784609f504fe82b64509d6da1b54088684192628450ae38771c178e1deb0bf58206c16b609470b2d8e65cf5021688af50c25ec1af617eb040d8771c118e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a511e458ee6468e23546a202c20042eb21e9911c65a0162f320c3ca402ce6dc1311700584c487bc43f4a3c48a002c300413120ac905ad85d6c3bd617eb06cd8216c12e20d8105f85afe6597a1ef2a5fcc299410da08950bb68c16c10c57df984c482d242d92581906a982d4c3eca0ae504f2857943bca4119284c9e06490b256593dbc9c3e4b5f246f9257c8579cd0f2099ea37cc789cd0f20b76ad7cc5e9cd0f216eea57cc7e8cf9f209cf05d78299cea717cf9840087a243f4668790b308798412921f6305b587b4c3e6616d119145c3e6100216810f40822dc4a820b5705b587dac3da60bd30585824acfcf17b79853885a2414b6165b0f2d8356cc4f21deb0bf58206c3c360c9b051d832ec2df61dfb056385f6c13761f870b23835ec2e0e0cc7371c5f9e613120aed0b768b20c4f860cc30b2e878743dba179d313c85a2418e217c92230589e614b6165b0f2d8356c3bd617eb040d8786c158e1dc70b838331cd8716879857687e8c90721689052d8596c3cb60d5b0ef585fac10361e1b064d828ec197616fb0efd82b1c2fb609bb0fc38591c3b8e0d7b0b838331cd8720cc3371c9f2e4143a161d04a18350c16c60c2f2dac82d7c654217b13d5c87b4c10961735042a8b67a8d733b9d04005eae610021e890b6987ecc13020d490aea87dc4bce17cb9b99c9c4e4c17235390f57831bca79250b90f6985b4c2c5648b9ab0c8da44622950b984258ae52c1730801057682dac3ed61ed305e985bcc10961dd3049595864152a169526a4878d2e6730801057687e8c19d21ee9063b82edcc53215f8ba9cc7d8c16d61f6b0f6982f4c2de61dd3049595862e2731fa30b6787b3c3b9e5b29112e87d8adc730c01043182a0c1a4a0bc30be182254728e17e30f96825b470be6e8905fe85b641b023eaeb61cc5bb410c65ed106d185e74f13221a131b48f08c2fc548398f448262415da16ed0fd187ac418e20a710fe485f2488c2179d0f6e96d649bb209c5063b87abc2d9e0c6f29e49b76413863f9cb6ecd0a643bf14dd9860087e8c10c65b590fb182dac2ed61f6b0f698574c17a616f3058587eac17561dd30485824aca1b25f5906618cb84bda2081b0ba3859ec1af60bc71ca3877ac112a08e30649857acde520d7d05a082dd43f0615f1058185ce412c950d985db87b3c3b9e5b29112e57d6610020aed0bfc877e419d22583058291a64ac315b59857687e8c3ffe1e4306a182d0c185e0b5f1950877e43e16088b05e9820cc105615cb06268293410aa0b2cb8acc7a243f461f630bb5833ac2ba6083304b9829cc49155659857687e8c103a0c1d0fde821f42ec60ae7069b87e0c3f56166b0f69820cc15660a8d04468365c10be09d10f6885b844d59485986008262410c60c87054385a1c3d0e57690ef585fac10361e1b052d82f6c12761e7b068385d1c3e760a7b06a3858ec2c3616890544831c414e21fc90be482f24168244610bb68e51c112a15f104d08594c69e6091304fa8b13c15b21f19059c51a6610020aed054a85a543d5e4d4925c8878bac53333fd0fb150a661616170b0f698574c16d60c4b1a9c831bca7923e94bc4cc262410c60a290452891642ed950998fff85b7c13be08e70f1b827dc3cde081f1a9c82dac3ed61ed305e985bcc3ba6092b3b0c829c41a4a1689052d8596c3cb60d5b0ef585fac10361e1b065d82b1c13760d7b06638d57c112941198fff85834f0324a19054f53866178617e2bb0cc5f3cac330aed2aa485d641b321f590b0c8787294330989277487a6c1336081b050d8796c16f616890638829c42f925901044a5e066781e5148ac0cc262410c640e90bf285f2414520d250b92822945e3e1689052d8596c3cb60d5b0ef585fac10361e1b041d85cec190e0ac70b2387a6c2e0e0cc70bf182a4c3ffe50e90b6f8277c11ce1e3704fb879bc103e1e8f054f879e4edd24ee98b068927aedd31fff26b485bb410c61fff30748797c164617930f9185e743f3a54e905a787ee417720b510f2c553a615da3ba1186a9fda43c3a0cfd13c5523a62dba175d0bd1543a63f5a176cb074ca6cc2dd940e9bbb49a522fed31fa30fb18b72477f94f69852d82a22eed345693ab455da6190e16870f43877ac10361e1b052d87d6c2c363b06b1b4c218c3cb62ddb040d8214c6f214d6984e68797aead31fff0f2f82734153d4569860085bb410c651490b06956a41b020c710b448296c2cb61e5b06ad877ac2fd6081b0f0d8326c10760a3b0b9d831ec2df61dfb064382b1c2db609bb0ee3835ec2e0e0cc7044a9ba242fc608ad2984858a42eda179d050882c4412f20ad930049e5249a9215f504fa950243f4a43a9053385a7c133e0baf315850ea6654253c921e49ad24ce5230f137e4556a610c6446134548238cf5420b231c9b8903c112a0a710b328594c2d120a5b0b2d8796c1ab61deb0bf58206c3c360a3b065d82b1c2fb60d3b04dd87e1c2c8e17071ca38331c2db2345f0f968967c44e23eaeb454df724115a0a8d3f949aca41af20c96bf94dad241af26b28b794c5bb415124be117758296ace5309cd06b351ca67a9a0aecbd94c2734165d5b2984e68773ad6530c010b7682a0ce2c21edd25f09bdc4cb925ed105e198f24f2524d492514964a2f2536ed10600564a6133e79490b4f82ebc111a0a670f4487c7c139e364d04a2968a43c4250290b278f6847f815a299ba69dc4450d94a2984468300416ea6ed13ca490f24a7924fc919508d9345cc230f137e4940a43c4277c91ba6821a475415029860082d04c4a215eb0fd28940adf9309cd04a753f26139a0b9ebbe4cd9342dc2374d0568821a441d2085104398574c166553c984e6831bac7930a8d2da450f26139a095ebee4c218c2fc65f010f639c344ab93081b142059726180209890ba387d1c118e0cc70ef585fac10361e1b0546857ac16b60a3b0b9d831ec2fb60d3b06bd8356c168208950b44878842be20a7105e4825943e06284f056c87c6412f20b3906be8290c3f560c6b0b3587b4c17a608330b69858ac13e60ab334689e5249a92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab057982a2c3ed6175905218310c8faa0cfd0fcc895042d267664b41ac2bb43c3a47d50fd5831ac3da60bd30ee5827cc2eb21fdd041e83332cfab7f6512a051f5615da1fa305218310c19fa0bdd06018a712c7ab0aed0f0e9db5414860c43067e87a2415da1fa30f0e8300c17ba17590b79827cc3da60bd305b58262c3ec616c50f6282f92edab08010fd5831ac3da60bd30b69827cc2eb21f5906cc88d52c5ab08010576858ac3c560b2b0f698574c106616f305a585aac3f5608cb05d587f4c2eb21f5905218310c17ba675504c082064d6aa16fcb3aac20041a421f21054c8a20ad6ab08010f60823042f69535585218310c3efa3d20beaac20042c560b2b0f69820cc2de6084b0fe99e5562eb25955859a8ae1c6269495585768f4843c3a0c430b4c8b99afcab0aed1e9087874188609d517a85595613120a8d232ac23b43f5a086d2a2a82b2294ab179d059185f8aa4ab085505da58956131208630452828a459516c5586d687f542d997455941687c5aa8ab237d0431591563f660c733c2ac7b4c17a616f30ee99c15612564f94a82ac26243eb608bb0564829943ca21fb8a7cac2bb42eb226f333cac20042eb22d4925c256e563f665ce50f6985df466f95395843187d6c19b6081b0f0d8cb84138e4e18bacad88543c2a7e94b2cad9f942d11459586a48dd0413015995864782de43c9d4995907491012e32b178f069782de4630a090ebf4ac3004131216ed054182a342ef26115204a8a5ac1592091d05ad85d6c11b67ce50ef585fac14360a5b042d82fec188e1efb054482fc419060cb5244ac268475e570958fbe8290c18323c82a04ac300413120863054687de452d66115056482d6c2eb61f5b066d877ac2fd6081b0f0d8366c14b60bdb0f5d8341c10b60abb04e382a2419da0bf10bf18344c1b0217191ee85845610da09511d348ed042de21689060082a3411da3c290f8382d0414361fc104cd828c2a42b0819119658856902a086305468868cf7ca304b12208a5ac45e617e30ee18206c168e34f2a40ac2a3448823831200a5805619321e84a00ac2624151a304b14b48a84c10da2ced056459f96632e0988a3f2c2a3440857be5843182a342ef2204311e1833b4488217e30689891d2bbcb0ab31b26820cc1806166b062159796f40a7a84a2f2c5de48dc979e584318ba046ed20a71040d88bb43d8e2018a0f2c20042eb23c5d0fcc5bb963f4a7005044a82a2470620d7aa372c2a3478857ae5867482ba41ab16ae5843182a34478620431e718fe4419d97ce58446887f2b9cb0aed0fd9831cc3da60bd30fd5824ac5be578e58551897aab1cb08010f4485d94174a0d490b30879842da17f65840087a242d021e810b9887cc41162170125b28788c144622daa5b2c2bb4d2ca0c431f208300c3c3a162b0f1587b4c2ba616f3057982a2cecca1f990bac5a59615da1fab063587b4c17a61dcb0b15827cc3c3a794925125d996134a1684ab32c77ac2e8d666584bc82b4ca74a5e252452825143c8a0b570bab97194bf4a1dd6ae32c2bb43f461e1d116d858ac3c56092b0f698574c17a61ecb0fd582f2c3ed60c431b558290abf4b0c010f6e9c4943da61dcb04ea984945bb63edb05448e8d4457973a584ec85ae2a74b1f9d26d258e9610121ee506045f6961312584504315b696fbf26c04a6d2d06942c1a7c2504a28791416ae17570eeb95f141a1a2e811c7485f5a834b1fa32f129f294f84a1e450bab820dc3bae1655292287b2c13961ed30ae98772c16d6086b2d925f2963bae44a5063582f4c14961735062a8eb2a894b0a430bbe8eb2ab14b08330f2585cd2914b75253e92820dcde4a0c6b05e98292cc4496f2585768290c62820c5d0bbe829747c922448ad92c310c628253250b4989502a64b0c4318a08aaac4a817d258576878742c561ed338925d4963bae0aed1f458792c5d16083305ee857cc2eb171258fd589bac18856125861187d32824b0ac90b7882d02bc4b0aed1a9c82dac3ed61ed305e98212c12565225391287872944b7d4505765c8967d161dd6a912c20dcc44b1dd70b2a85cd2f84b0837057687ffc9a8a176926e28354c6a72176b0fb5833142ba60bd305e5828ac12561e1d0f6e92314f70a17dd1f5555f16180209890b86834343fce17d7043087e8443fa0b410ff58a0c4103630e905645371615da1fa30fff833143bae64c50f0e858ac3c56092b0f698574c17a61ecb0be587eac17960a2b0fb59f3143c1a0d0d2562828d445a94ac58fd187ffc3e9a0b4d0f49826b2f98b1fa306218290c595625410b498baaac98b1edd386287b4cb18b1dcb04ea92316d70a1f4cb862c2bb42de60b8b042587b2c2f9616ab0fd5879ac2eb21f5905ee820f42f060c43069a8b2ac1a1a212b1f118570afa8b17590fee820f43e994d458fce85da48a8a16550eeb5151615da6045066293e14139615d30f79821ac3eb21619052e8306416ae0a430f2b824943bae0d0d0b8685f5c3fce72458688881c2a48b174527c25891613120863064385a1c3bd6081b068387d6c3d8e26e10476961163e5a172d100882b22e08b0c190fbe82572c08b353905b5833143da61ecb27c2c2134149a1e2d06618b2428f0b229305ad5ee1617aa2beb35c2c308c47d54b858f4c82602e70b098106cc87872c70b0aed0fd18248c3c461e1d0fb18586413860c250bfc516162dda0863065187c8c2f3a1dc30bf1546163d120baf0eeb8299c1a915e8585bb85a7c133e09cf04978593c128a6ec0bd42c262445e63a51040d87fac2f361e5b05a385a2415125d0506008262410c6310f2382827c459ba1ef10f54825c411da1fc1058385fac10f66705047182c4cbda216a2b382ce5cc1949470584c48f47c15915b0584c485f942d524d05056485c34161a29d10f8f57416112a3a9d108153416131217e50b5482b2416b629d10ef582a6c767a7105864b83434152d610586a987d943bca353938ac82dac125a0be10f69859cc3b917a0584c4829943f4a0ac905ad877ac14b61689200282a22b80b08550b9a5b0162d1a) (ReplayFast.packedGroup 6 0x989043187714178a0894a34ec5c8c175a16ccad4ec2954d53b1e1d0eea82602e53b080106bc947b4c93a7aed328e85cd4166a0a552a4ec2c841301649d8ef28d4e416d60ceb0f69820cc3e66084b053982744166a09e10b708ad829e3b17730b7987eac16b20a43057e82462b63b08010f4482cc42e6208b105c48212482397d1d8f4485df4588221610ae485f82aa3b088d0feb59476ac3a20e90fd9831cc3da60bd3042587eac1256359ea08ec7f34a74a5e2532a68852c11fa67d4ab0edb5b43da1661dab32876ea8c3b08010b9a82cd419822438a50ec200415da1e4527f69b7b43da616f30fd58310c49120a030f0e878ac165615d3041982bcc3fa61735059a87b54ffdb09810fcc87b0416b14fedb1f692e0416fa224ab3f6c212c14962e8b0f6982f4c2c560b6b0635897cac7db08010b9a82cd412aa2438b6f6c2bb43e96162b38b687872cbdb60cd20f6517b610020aed0b9a82cd418aa0a552a76547b6449608fd3776507b615da4b4d3eaa87872dddb1fa30ee991ca47f160bd306018f32af5db0aed0fd18212c14962e8b0f6982f4c2c560b6b06358290c2efa08fd1485553b63daa16d51520513b610021e890fff8220419020a810530859843cc2096106b082524144e092704d387e9c2ece08e70b738779c2c020b010bc48312412f2416cbeb6c23f4bbca1f62b6b6c7ccc19660ab31df287b4c17a608330b158292c2cd6324ab8b6c280c2daa16f4b0b6d1f946c01416d85769c8b4148a09e505b2823943c8a094506a282a9c114e0ad30bb487f34bb5a1eed2bd68b984104e4fad0b9382494f0da177d12a58799af0db0a4304358574c2e967fad0b468299c42c21e66bfd6c299c42c272450f3353eb63efa0c1911fe55eb615da1f3306598ef943da60bd3052e82df419e609f305ac8a08c3f315dad857687e8c955a0827173087ccc11660cb305598ef943da615d305e9820cc2c560b6b0fb9827cc2cd61e1d06218300c17ba1f6305ac833f412314aad846882a34e95a366d0bbc87c9c61aa29c91e908aff2e95b0aed25168299cd45a214b27168310cb25a1e1d116d858ac3c560d2b0f698574c2fa60b8b0425856cc17960a2b0b65964342e6a0af10ba68263410aa3c430f33989d4f9ca15eb0ff5877ac10360d072b2a564b63f461603060187c9c3ec645e5067e989d42e4e6e2d93be87faa9c5b0aed0fd5831ac3da60bd30b158292c4b156a2d91c582bb2945b672905335c8b615da75cd04a98d4e416d61f6b0f6982f4c3e6616f3042582d2c12562e610bac87d64104e17e90fb493f343c3a083d307a8299a9f9b0aed060c829743cba16190b938d9b43f6a08a70f3382494118a168d068899b343d9a173505335d736e19a0a66aae6c7ccc19660ab30f6982f4c1066162b04f9859ac4c5961cd857685bcc13e61ed305e9858ac18d647d50f0e59b364e221f2d06768341c160e1f070443877ac2fd60a1b0f0d828ec1a76099b0bbd828e42c623d9f044a5e33613363471050d87cb460e170cdbda699ca4c19b0aed3ba68290c67920c6b0f2e8b8a2ee9b0aed062e8297447121734bda6da0342e4e1fcd2f2652d3615da434d0eee82f747d21434d85768310c5d160c6b059a82f4c107a2c70b2a6c2bb414862ba90fd5831ac3da60bd30b15827cc3c3a083d0bac5793615da1fa305699ca34ad1a0c43174587eac10d60c6b0535859ac3da615d305e985f4c10661e0b0b45858ac16d61eb30fb985c2c2f16174b0f55827cc1b160ab324aa85d643eb22e610f93820f41332091904138d9b4126a0b3512c182a9c3ed21fa50ba298634d31a0a930fb1881242f4a256105f285e343fe20870b4c6c8c0cd5ca081b0ff5989d2c31b560d0fd18584c102608fd0efc85e341aa9568d85768777417ba17590af9820cc3c9660f4b946c2bb43c3a162b0f15824ac1a561ed30ae982f4c2fa61f330ed9835cc2ee616f3058587a2c1716084b0b5587eac11960a2b05d587dac1a162e610bac87d6414860c43048c96434dc19530d8b46834441672093b069d877ac2fd60b5b056382c1c8a1b0ced3c86df69411d9590d8fd187ffc132609ad047a87d8c126a0b35047e964d2dc1b67290b9a91834ac1b16fd042a8359a8c1b1fa30b098204c11fa0d552e06856c43bf263a50442833e2b81b1fff0f3487e8c18c6161305f2822e416060ad5057a5a03615da1fa327fa933d4c01b0a43062191f5419fa0993152e53fd610021e89057687e8c3ffe40f50440825242bce0b010bc48312499ea0a43062191f5419fa2dc90f0e858ac3c56092b069587b4c2ba60bd30be987ccc1ae616f30f4582bcc15161f6b06858b9842eb21f590fb187e643fd215d90b498364c11f20be50b4285dc43cd14cf5857687eac18d61ed305e9858ac13e60a4b0f0e85d64107a60f5b39482cd281eb0aed0fd19c4d4f36a1e4304a18350c16860b630bf68798cfb6a57b50bac87d64103244750400991d414860c430aec9f1d4130216d304e98774c3da615d305e9876cc3d160b8b0425856cc17960bab06398ca84166a173506aa8c38c15aa0b0316068c60c2e996275860087e8487697c75840087c84bf6a1ed304258ca8416696475b43a8200288eb0801057e8290cd0eb1fab0f6985b4c3b9609810b9087c8419995fb584a587d2c1b561f3533aa55ed62de615f30f69820cc2da61e4b19509ced62e6a46b90f2a82d7a876b086105a05f6d63fd21fc50fac9afe42bf175b5840085d643eb21e9911aa5e6d615da5eb505218310ced6a7d550f0e8a22c17ba2e90af5ac2bb43f5676d51f385dad63d120aed0fd18290c18860afd3d9a91f5417ba1ddd0b62857143f120a490bac85bcc3de609f30af987b4c2ba60bd30419858ac3fe6178b05b98792cc7aa09350fff857343cd209cd06aa8206470357b35840082bb43c3a162b059587b4c106616f305c58212c3fa617590fac8206413021f21049a964d6139a0d54b49ac5d14118a0aceb89ac20043d121fa30b9887cc411621e49045b85c04d06a162b0f15824ac61aa1ed30ae982f4c2de6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48630564821b414ca08ed1c51876e290c71f2d312a833b45f220a38a031c7f14cd461ee10ff487b4c605a1e8b395159e8e10021759069095522b7470b6b0fb587b4c17a616f30ee9824ac49aa5618aed1c20043d121ee1057088ab2ab471e891fa085a44a34624d513ea9268e7452374106a45468e10021e89049582cac17a60833063987f4c8b2956a385708cf32cd4709d10f6887b8415c226acb551c2004a5460aecb951d639417c952a3854a85a543d2a0d010f8087fb4ce454ca384318234c2ea617e2b251c35d4d14609fb1d948d802d1470ced1630835d2e1471fc505f25428e3fd63c29040d87d6c3d8e7da5137053c8e168a3996bb91c7d14cb2957238f6187d8ace477b232721883a2f6474823055a85bbcc24609e50bf8876f4705a094506258292c2ba60bd3049987acc13960cb30635877bc13a20a4326a49870ac24744230ede8e0b410960c4b05258792c5d161ed30ae982f4c10660d330fd9833cc12661f730b85832cc13160c6b0af9827443da2702305215108e6a720b6b0f698212c70594823a7a1827bae04756c32e615408e2dde093504258312c14961e4b174587b4c2ba60bd30419834cc3f660cf305b5824cc3d661f730b858272c1966098b0635857cc6a7209d10f688290c9a9256c32e61825143bde61c3b761830443f620cfd12245bb0e3d1215c904e482132ad871e890fd1892241b22494306a48789410260cfd04e49100cf1861758ae61c7a242eb21f59065c8776410a20d8906085e30e17ca1f590fcc85c143bf20918a861c7d6c2e0e1ec73c8689b82be870a8d18a55bd0e3c5a5742a7a1c5bbc9a926942aba1c2a3419da26e114b58341c3e0e081b0ef58286c18b61e5b05ad8266c1512399705188594417e165438fe685bbcf2871dbd273e905f2d2871dbd37015250e3f461dbd1c168212c5d161ed30f018800adc873e7904315390e3f661ed304258e0b42ddd46438ff58f0a410361fad2521d515474a1724384a9827942bca1de51a9c82dac3ed61ed305e987ccc2de61fab0ee9824ac8b056843840087a243da209d10b708278445597f838f448fd0468c209d0a7c1c206cef071f5b374e55e0e87061f58b3c1c5d149f2a162ebdc1c5d64d5061f58b5c1c26e415723d21060c82362c7070a1925c250e0e10020aed04e891014ac3241e5046087bb412314583864f87a7c3bae16ef05eb85ddc1b3e16670bd787bbc2eb21f591aea8593c8a064d03044785da4198a4282b541c2004141216090b9082b0413014283840082bb43f9a67032841826041a420d990f6887874192e1619313a9b8b4139d5083840082304143209d104e78325c124a627515c489c02ce07080105769f7e4fa061e1d06cc826641302092f050c9240afa0767950b0c9240c125d4d03857682bf41832342d0fc15140e2ef20b79064b8c614111d4903982e9bb92e20708013d7282bb2c2071fff063b87abc94fa1e6eb701c200415da6803054a85a543d2a1eaf0b9a8212c3da61dcb05b58d4e412f21fa315d48ba2c11fa1f6304c985a4c1a9944038f22825143f326a7cb401c200415da75fd067482ba4a7f940038b79827cc2be61ed305e9820cc3f660cb306358792c41d209d10521856d42e6953fd84bc82d642be608330f2585cd410aa0cf6bafec7ffc94fa1e370f379fbf418aa1735042587b4c16d6353904bc9b172fdfb5afd04bc963f4f5da1ed30b9a9cbf43f563f1f207e56bf61aa60b530af29c0f2e5fb0aed0b9a82cd48bda70fd0b5a822d43da60d4b0fd582f4c1706092b114a563f616d635393d769c3f62e6a0b35052a9d2f281fb080104bc94df4a3da09e504a29ebb42e6a0b35052a9d2f413021ed30f9093c72a6fb080105769f5543c3a743d04258312c3c961ed30ae9820cc2da6174b0af985d643eb20d9935aa8260282fb7df923728c12c3f5a7594a73ed89d42bd61feb0ef58206c1a0e1f5b2b2a5a9f612320b58a53ec25e4a4f9727d8b119a012a4fb08010f4498ef41a6217310458879242c4e0c57066b87b5c146e0b37065b878042ed25fbd04a982794198a5b1cafdedb174f5da4e2d0fd18290c188608fd10a58a22c4a821e2b04c985a4c44a963bd84009a4f4d8ba4c5d3cde947b4f5da1735059a8295464a979bd840087a2415da1fa30f6285714149209633c5e85cd4166a0a553a5e87b4c3f560a4306218a22c3bba1e2b05958574c10660a0b05d587f4c1606264904c05d2f610020aed0b69858acd53978bd840082bb43ffe084b06258292c3c961ed30ae982f4c106609b30ee5830ac2c561f730635857cc135a1e1d05218310c15fa1ddd0aee82f742eb20b5906a287914128a0919050082bc41199693d840082bb41aa60b5304f287794d1ba703d3eaa87874e87a084b05258792c3da60bd3041985b4c196615f30bac87d641b320981046082744b7b9743d840082bb42e6a0b35052a87754107a35cd04c05c0f610020aed0fd187d8ca3da0b6b0fb587b4c17a6084b049585cd4b53a0b34adeec2bb4158a0da7056b859dc135e166f05b7823bc162e7d550fb487f34198a1e1d20ee85de478da1f8f057e9db547a421f82a0eecfa2c15da084b05258792c3da60bd3041985b4c18d615f32b0c85d642d9e35d505ee826643f1e1f83051782bf41a1e092513808206c3fd6627517405a37610020aed0f7685df418aa5e5d0b9a8212c18960a4b0f2587b4c2ba60bd3041985b4c19e61dcb0b15836ac12d609330ba5831ac2be61f830bac99e543eb22d491aea8348c3f320c193e8e82c0c2e421f210fba82332bcbb0801362e85cd43bca084b052587b4c17a616d306d5832cc18d609d10f6887e0c2dc2341b04c05b17618aa3bc8a62ec2bb48bda084b14518292a88bb37791b005e1763bd6081b050d857ac3cb6099b13e985a2280bb0989043187b8c15a61fcd157985d1c3e8e08c70663877ac2fd6081b0f0d857ac16b60b9b0503835ec2e0e0d5b1d2d85a24e08267e505e4825c2b33b3b29054d5a676131208630416830b41a9e176d05468354469156e9d8b83959529d3b) (ReplayFast.packedGroup 6 0x3538bbc5c7f34cf15578ba7f997dcacf170c010b76917ccc7160d9505ca8247c2e3e77b2b1c5c30042dda0a8339f9827a42bd21de90ffb8583c18821f1d054e9d38c9bc67be33c298331410360d07058387c1c110e0afb06c38231c3bd617eb050d8786c177a0ac7069d8266c2ef617a305d18308c97e61db727f98d4e4ae161f7904db9adcc2de609f30af987b4c17a608330b15831ac3c9650f3057b55c2e10c6480b0b7987bcc13e615f30f698574c17a608330ef98302c1916162b0ff982dcc13160c6b0f259f82c112a08530bf18244ca61a0af72879826dafc171e890fd18218c3ffe17c5058985f8c15261fad0bc985c8c3e461f63061a821dc181a0c990b52832443d0a0be51d369ae0c11e21e690f64833f41071480b8bac87d64594216992e699dc44136e75930bdb53fce16d61f6b0f6982f4c2de6084b04959694c69e14bf38bbc9314ae7e74eb30f0a82c542ef21f7927798abccd5e61f4f06c78dee4f3e545f3b9f182622f3e71e15058a85de43ef24ef315799abcc3e9e0d8f1c9c9bdcc1abd4ef38ba38231c3bd6081b0af585c1cc4ea6ce2b579c2624a14642931038989d4122261150564573ce3cee1daf0fe683314d36617790fbc8213c161e39391a9c9bdcc14dd50f3b1b982bb43caa49d3313957dce6a726f73a8b98d3c4b0660bd3063598dcc3da616f335b9c5d643eb22ca10b4c9734ac6e70801057687e8c2da60cab04c082a64b3a615d50b2a878747a421783061e833f45e85517385768795410321f590b7987bcc13e615f30f698574c17a608330b1587cac18d61e4b2f69989ce6c2a0d34a139c30042dda17c124748235298e716ed0fd18218c2e5a7da50bf182a4c6e121f630bce833f43f3a216ca039c868444e232e0afd9c5c9414716fb384988c6a4e0a577b3b8a995ece1312429326f182b2412a2086d0bfa52ece1a0e1f070ef58286c13364752bed9c20043d120b310b98822c4166e0cb70f0082e2410927c24b4d9d3a74c3661e7b28d9ca604c4e961b3a74e879ec1af6785d05bd5bace56920988a759d89d413125f4332c98c12c3e5a0a9b04368d542956744ed06868799aa5670989054d8a64c3bd617e505ad92d4c6b3a0ac8aa59c3004131216ed04319ff4ccb2623c323f282a6c2d36099b0ef585fac143615eb058d82d6c14760c7b067d877ec190e17c7048d85b6c1a76087b0afd8771c16f648d3331987db4cda61fad043685e742fc60ac9045282444bba609090444831c46586089505a08baf412c9663384c485bb410c61e6d0b9687cb4f1a617e3056485b643cca33891b848d674161209090bce8584483a60894ac19c20042c560b2b0f69820cc2de61fd314785ff4e131262750f84834242bd61feb0ef58206c15360adb068387d6c3d8e4dd304a88574415925dd38f969554c2c514dd384c48218c2c62091105648b24c453159d39650857547b9149d3860c97b4c3eb23cbd0f955074e79e22819065257b4e3f461f7d382285e0c15862f08b369c262410c61f6d0fd6821b42fc60ac904889554c9aa542d38f188b7f412615cd3840082bb410320c1915205534e2ef232fd0adb5134e164a43f0bc69c262410c61e6d3dc95234e1802098904a885944f3260ac905a087cb4aaa6162905108f2243ed947538f18824c42c22091125a9c300465c60988a9a9c343494f963538fd287e1286a70a3b0b9d9464abaa71fad0441830329aa72d090f7e835d2aaa709890f9685f24583179538b8a8d804b33a1630a4a9c5aa415917153848889242a2a7080d0bfa820d419057e538b768218c15060a3d3629897aaaca717e30b96825d490a61674ad29c200415da2d490fac85d643c3a1ec1041e834d2b8a70d0d37015b14e2f260c82a629c35443b7216310bf2824447c05785384c4833b443fa6de2a429c7bf411a9705384c4833b465920d070f83877ac14360b5b04cd95e4e3c62093106288b222f7271f2d0b9682b242fc60a651b84887c4671143938f0687b5416695d93840087f64118217d8bac9c3444124a0a38b2c9c24c43c6279938b288a30ab3270b350bba9264e2daa2ccab8c9c2cf418695193856c876e2c3270a5b0b445064e2e1a0b0d0f8f57a4e5d0279e5040d8238cdc8556938b5298052cd2724b30fe495d0af5270aed0b6987f4c3da608330b7982cac5de54293866d887f43c3609c71b005324e2d4a0c99196e8dc72c9271fab063587b4c17a668938b15827cc5ba97093a851989d2a1270989043187d6c2e0e28c10416830b41ad97713b9898b88c540642131f715ec4e133230f505425ac4e2eb21e992aa45cc4e5406368316a98d1c286274fad0fff92554bd6a162b0f15824ac18861ed30ae982f4c1a0617cb05158352c135a0b2d0f9a98b52bc2726751074974c483c9761390749e58aac2723711ed09568c50b97a13986a8e4e46a72709524aa5c84e10361f5b0b838b30284271f2d06765f04e912a0c00ae09c23041a420980a609c7ecc18e60a730f6982f4c106616f30fd5824ac19d66012a809c7ef47b1960139a9c8310cdfc60a42aff1c206cf7c56fe385768f0b4605977e3840d95f8e2e0e1ec71b008abf2f7c71ec71b009430ad7c70a4325f1d3b8c3f4573e38af587fac3bd6081b068387d6c59816de39260823b29bc71dfb05fd877ac2fd60d070b638abf2b3c70b791f015a78e46e251e30f685c78e91c652e2a8f1c7a247e82169128d1893547b4249a2a771d238c5a5176e38bdc8205418f166e384c487914128a08770bdb87bc4514e0ac8a971c7e8c3e663be50f69833f440056ce3867687cb445e574e38b9d87cec3bd617eb068385d6c2d8e450ca471c2bb418860a4306018d35281c70b6b0bb587dac3da615d305e985dcc2de60af30ee9824ac49aa5782a5b1de58c6a720b6b0fb5833ac3da60bd3041987ccceac71dd305399958e13a25da30f685e58eab9a09d10f689858c49aa709531ea5858e12560b2b05e9820cc18e61fd32ed15d98e13121fa32dd18d4e43ec655cd0549827443da255a310fe8238480c60c910edb826dc16f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9d0ff185d642de61ed339bdc58ac19560b6b0f0e87d8cbaf709d51bc55b5ee1536099b0ef58286c158e0b7b265182252b2f7098904319328c112a17250f9282b242fc60a6d044185ea43ca608791a5e82e147d657a7b8ff187d8ab4f71f690546989ea94f776ab059a833d49325627bab5d93aec956653530af78597c2fae08f704378317c2f3e1faf04b38331412f24dbb0b8a820543c2a17790fbc8793c191e6dbb05ba87f34c22a0b9f2bc58279416ca08e504a28573c68da1e212c2d5b6ee3f9a4e7ca6ddd16ec15a662750fe69190a8b770ad33cddc26243f9a7df91e458ee6448827a85040d85aa43fd64785056453aee144e53530feb55aee18020989055a942ac148a16e504f282d9411ca7cab399d825041a820cb1055885ac42e921f490f9b85adc10c61e450fab82b4c3f9a0c89052d8796c1ab61deb040d8786c3b760ac713708331cd012172d17dc8b76ae6770801351d82b14174e0cd70f3b876bcd2760ad3313a857ac3bd61e7b3f1d93a72d2770ad3209d93a743cf66a4b05bd504ee10027e3b8bbc87de4109e0b0f04a28791414de40db3d1dc7834cfda683ab51dc26242dda0863201d87a74133a15e304f39c0ec15a609450f22820bc195e1fcd39098ba02d077604b0b6a82cd2e0770ad30fe6917ccc4e9403b8b768218cb7b60d9d05ce87b8c2fce0ad30fe693bcc55e55bdb85698262410c669db0416830b43ece1ef70ff787db41a0e1deb0af5989d4128a1e450fe68dba2d3b709450f2283004131264db0b208790416c217610fb085a9c194e1fcd29158218c3ef209250b1882a6c2d36099b0ef585fac14360ac70afd82deca3962218b26dd6a6c2dda6f9b306d87c74153a17b716ec821dac1b71fcd3fcd5036eb0b60a01054c85754a8b67a5b2f0d9b56c2f06695b05ac85bcc2be61ed304198302c2c564d1b0f2588752dab71fab063587b4c17a60c0b0b159346c149621d4b4adc2bb43f460cfd04ec85ae41416160b0ae982f4c3c56176b0555878746f161f62bd2dc240c2c063d21113a878ac3da615d30425858cc1a6a509b0fb885e441141545b8b2a830641a6a369105ac5616e3f46505b04818580c8535505ba90d82754b9a649eabfcddb694bf371e1535795be6e3f4208610b768218c1506799b0f8e82a742f6e08770fe69ef8c10360d87046382ef42f460ba305e187c8c2fc6459ba93582b1af3370c0105a0857ac3fd650a30ef58206c1a121f09056d8341c3d8e7fd3040a85f443fa25dd3114c56a6e3f9a6aaab54dc59dc2d9e0a2f0fe698a6ebfc62e80a14dde5acb9a616550fbe9126ce08a0ac326d587d8a89371f2b04558574c17a61ef30405916aaa1371e890fff859545b923d21113a833f43c56092b0f698574c17a60aeb05e5828ac1ad60c7304d68348c1a920d4d0696976aa9a37080106058772c1856162b0655889d413727e55061e8248414464ac506c6909aabc370d3504258792c5d161ed3041988ea4181615f30bc18a9a413b20b58a90dc200415da4deb27f5834d410960c4b0f258ba2c3da615d3041988ea42da60b6b0f95857cc13025ed3040c878742d320b58a7f5c200415da16550f2a87874130216990b698274c3da615d30b7987eac14160b5939d285e0a9bd708010b1582cac3da60833042587f4c792a0d34a4f5c20043d121fa32675859543efa17831a9487eac10d61ed30ae985b4c3f660b6b0f9582604e08a1de10fa082b0c1a921f630f569b9aa99d70801057687e8c3c3a162b0f15824ac165630d50f698574c17a60833051a830cc3d9617cb0fd5879ac13d60c730fb587f4c2f060981067e87d8c2b866d6b0ed88778413816d6b8f4487ffc1a920b2d0f5693aac3f19796b8b018b7247a425cd30b1587b4c2de617f305ac87ce457996e6b840085e0c3f560c6b0f6982f4c2da60a4b04c08fa543caa6daaa935c77ac1a0e7852a135c20043f461fff3bd5833f43ec60b6b0bb587dac3da615d305e985bcc17960a2b0ee9826b4130208cd054c8dd0c16b177ab8fd185e0c3f56086b11d487b4c2ba61dcb061582dac2dd64ac50fb1976ae171a1e12b6d5d66ac47514dab85b587b4c2de617f322d5c2d643e72398cacd5c7e8c2f061fab043587b4c2ba60b6b0f75891243ec64eab84a682e4aed575993250e55aae2e5a1f6d18d18aa62f5570aa3362a9e392d5570c010b7683654172a77b2b155c3004134239d0be55c2984144e092704d387e9c2ece16e70ef382b4c91561e1534a5522aea96650a32759542aece560a6105138249c134e1fa70bb385b9c3bce4d4ab395c30041312492b20e5832c4156217490fa487cdc2d6e6d2abe95c255c1a22452ab695c7f34afc6081b0f2d994ae198a0c88a295c3544f2574c2b0b18564ae191277e30f2d524ae180209890b208790416c217610fb082324199209e70bf382e041082795323e582c543ef21fcd2915d5f8c103608fb0463960ac14624c2b854d8266c3bd60a1b056387c1c55f9582ba7e585fac160e2afd0563909cc3bd609fb0bc3901cc3ce94fcb8afd87e1c80e642730f3a51f2e10c61631054d85a6c13361deb0bf58286c19f61dfb056387dec2bf61f072b2985bb455fa1fad0bfa82034167a1dcd061a5472e2e5a1dfd04ba5072e12f27acabf65c77ac2fd61dfb0643857ec101a09750f818ab8af5970989043194d2c105a0c2d0b1687bdc3fde08df057185b8c15a61f6d2a65c341c160e1deb0bf5857ac3bf608470afd87e1cfe9662753d255fd2e2dda0a830bbc87de4f696167504ba833742ff97b4b860082a0c2c221dd128a982d02a697414b0562859dc135e0b6f04779352eca9662750fe69428aca97494b0b8a87854162a694b8fe69abca92974bb331258d8043f9a2afca0a5c2b4c88957e4b84c482b1c138e3ea90ef58786c15360cdb2bc95e92e1a0e1f073525c77ac143615eb04cd9d12ac4970ac704e3877ac3c360a9b066d9bacae89742d306005512e2f6615f33dc15112ee0960c57066b87b5c3f9a7db2b825c5fc4b9e6778ab025c2bb41a063ba1166598fb464ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5537a7c18ba02ca6f0a5f0b469430af26f0ad3349b564de1a1a5c04b49bc7f349cfa5136b89bc5a94e46d51378662948dac26f168d28519dc4afc6f08010fd9831cc3da60bd30b798212c3ba62b8721c982602d46f168d06889becae46f0c991686548de151a79bab11bc20043f560c6b0f6982f4c2da60a4b0b9a90e4c5a714437857687e8c3ffe62570bde87ef410fa0a7d057387b9c1a6e17370bfb85dbc3c3e1f5f0eef827b417da16df0fb4825e489ae26753d6b8291413ca20690fd5831ac3da60bd30b69833cc13e60ad30fe69535c67922ba90f2285754bdaf7fed04005bb5e10021f4505a287f3c115e46d7bff387d62f5af0ad30400833143f9a54d70fc187eac18d61ed305e985b4c13e60a4b3caa5535e2c1a64d7a73e9e6ea89af435704a987d9413ca6f570fe691d5c2c1a0d0d042f97d5ebf3648aab7abc5d14115e0c990bac8f1d42d7147578fc187eac18d61ed305e9889d413e60a4b15c350d5e40d21fab0435831ac3da615d305e987fcc13e60a4b3d2b8263c3ef20ad30fe683314ccae17352b2b82d9444ea1e5504af5595e570e34f0b32bc58349cfa2732bd2bd295c69e20b65113a5295e10325d93047287d62c4af1fff2d3d87b7c2bbe08e70673878dc126e15f70f37825bc183e175f04bc9005c2ef21f7923f382d3c3d1e0ab533cb827949fe63538b3cbc7ffcb98e0b6504729669c3c8a09450f2f9065c16d6176b0fb587b4c2ba60bd30b7985fcc3f560a0b04959605c3efa0c191cc688a842f054197b90b9e45c9e2e5c972b4b82a64b0b55697857682d642de61ed30605858ac19563d210f0e85e0c2d725d7b15945725e1002081904ac82604c12e1e2b186a8574c141650970bc185754f4b550978b419ce92c12f0aed1e90878742f061dd534ad53c5e10020aed0fd5831ac3da60bd30605858ac13e63d210f0e85a6416b209b90b5c8206413b209813a5e85e449a363548bc8bc2bb43dda1f7d060c8595467926a170435831ac475215d305e987fcc13e6398d05ac87ce4153249eab50bd7b4c89361782b90bc5b4c13a61fd30f698574c106616f30b9587eac14160b2b2c0b85954bda5581785768f4843c3a17830b4c9ce9416b14017b4e397f9affcf63830bac57f9ea0ce0cc505b49ef9c9946706723f3c7ffc9f4d7be78fff9714c3f3e74e705a790f9c191a3ce2a1f3c3004131216ed053285994191a659306a88b08c76c63593054d85a6c10361deb0bf587fac2e361e5b0b4382d6c3bf616db0afd8771cb0ce0ac90be6824448b0e0cad0b3685e742c52090906388ac24168174e78fff85ce4191a6593312582a6c2d366d7b0ef585fac154a0b5b051d8321c2db60d3b0b6c8797cb6ce4ff31a9c9f59ab6cf0989043187ffc128a1e450be798c1c3e5d7d678f4485bb43f4608630fff9731c9fe61e8f0688824e414721dfd0afe85fa42fc629930bce8c0b43eb20a93063285b243dba3ac10b7987bcc13e61f630f979991c3da615d305e98326411e20d29064585c2c13161e851b0d8cdd2b0cf098905449f7e492a5706786469f92aa0cf1fff0b0a824541a2a17e53bd393e9eb8a61f9ebbd3c262410c61fff24d3825143c8a17cf0f9782c941a4a0c8d32c99892c153617e30ef582d6c13b60ac904a887bc4800d59a78f0699fb494f549a786469f92c15da16ed0fd18218c3ffe6593054d85a6c3d36099b0ef585fac10360a1b0af582d6c13b6083b051d85cec190e09470be382e6c1a7615fb0f2d82dec824e1e5f299382d3c1aa2597b21a982b6411321fb90bac8200c11061f030b7985f8c2f3a1ed30ff187e74e6f5532784c485bb410c61fff0b9c95e2c2db21e8f068885c943e4a0ac90bf18254414da359d0f298f3c44c6941278400826243ffe0c2332139f7e4900a39970b4482a24159217cf0f97825c41ae209f13d4985d048f8e098105a782a642d4a7f00b213c5bb410c61fff0be68797c8f8e0b4f0b6c95e2c3d1e0d110b9287c942fc63a9105918a24ca56547c7860085bb410c60d512cbd90d4c15b208bd0fdc85e74110617e30b518224c3e26085905a08a30c16aa0d74b4e3c7ffcb8a61f9f3ffd82d3cf4760c8d24439531c16d262750af587fac3bd6081b0f3d87b1c99460cc50fff82254998e1e8f2e63c7ffcaf161e5ea663c34442e4a3f60aa63c2a942fca1fe5060a828549fe635393cc382624c4ea15eb05f587fac1836161b0ef585fac10360a1b0f0d82a6c15b609fb0ba38571c17760a7b0f638fd842d761e870b1882d242d920c910b768218c970e179d0f6e9991c2fc609650656858a43e120a710f0482be4d0116647840087a2415da1fa30fff82a4c18ca1f630f97832642eb216f30f79827cc3da615d305e987ecc3be60c0b0b158e9b412661ff30f958262c1a926b830f0e833f42c4a248110c187f8419823d750b6182572970f08630fff9161c2fc60c650f97832642eb21e5f0b7995e2c3da63a6ca2c3c32b49aa579878400826243f461fff0688824443d1e62750ff58206c3eb60ac90f148219466ee1f2f0ff1832643ec61759048185bcc13e61ed305e9834cc19563f43063587e442f060a01059087df4e4fa2274a443c2914ea0e17e5060a8262410c61fff313a857ac3fd609450f22877ac103617cf0f9782b6c3eb61ec73183c219418ca0ac90bf18244414e22c9eba83c7ffc9c0e0bd10ae8825142f9e62750af587fac3bd6081b0f3d87b1c7ec24ca315f45381e131208630fff825143c8a17cf0f9782da4c4ea15eb05f587fac3bd617eb040d82a6c3cf615db0fad87b1c2c624ca304888225415920b250f7885f8c800f0a6d0bd45ffee131208630fff9bbec148a09450f2285f3c3e5e0b69313a87e942bd60beb0ff5877ac2fd6081b0f3d8576c3eb6163b0f639328c5fd208950592824941a4a17e3056c9415415920c53102e5bbee1aa20c8d05b48262415da16ed0fd18218cc4ea15eb05f587fac2c361deb0bf58206c3c360a9b0f9d87d6c2c761ec70f43858c41a220911056c82b24a0aa0a65040187c0c11061db90bce85f8c1132) (ReplayFast.packedGroup 6 0x1e9904cc8593cb9a641ef04475967e10020c0104c49427c19120aa1063085d042b8217c104c087a642eb216f304f987b4c17a6162b06359d27c3db24073345187cb4fb4a0ac9055485aa44a124c730b275d27e1312088f328f8593c16f26aef0564829941552597aa84fc20041802098904318770416821e21065087a8413027e1f04479947c2c9e5d5305bc85f8c2e5a1dfd0f9294c246bca3e030f8c82f241671651f864c85d642de609f30f6982f4c3be60c0b04c58236499257e1f8fd18218c3db275b505708206480e61ef304f98574c17a61ff304c5892043ec60a9304d285f8c17ca172d0be287f146bca09cea20fc2dacf0aa1f6aac0fc5a241512296b27919dc8c3d620d71044f824bc139e164533f795fbeb7463538b3f7dea4cb7466b130b7987bcc13e61ed30ae982f4c3be6162b0ff985c2c131663852f4285ce419b271ef044782de4fbf265e4b8f7c7e8c3f8a1fe93177507be124a160505bc829c47c054eef8600826242b821dc1064487bc415926aef8f9685c942c5172ef85388e60470b162ef85f28af3448597cef974093c8c852615cea677c2bb43f461e4304a18350c16860d6305b1822dc2bda17ed05318798c2f2e0d792c5787b9413ca08e5362787914128a099f0400919bc8006644f2cb791abc17a608f3052585cd4166a0a5504c0824643e420b58acb7c5b4c13a61dd30f698574c17a61f33042587eac17560c7304e887b44a35e1734a337d81bc16be586f2f078310ce8de16d304e987b4c2ba61f3305d58e7341605746fa35782f4c149617350f2a91ae2b0df73af0f6985b4c8d5e2b5d2f27581be1002478f31d79cebc3da616d3067991abcbc9e0bd30500827cc14965ed70b9a5cebe2d561fab3ca758ebe8b5e16d30f6987ccc109609d10f6890e4c1b2256a2a2d7d1abcf09e0bd30f698292c3e66444ea8d7c7a24ff0609e10ada835243f060d9105815dabe100209d1224787b428d5f08010b99832cc18e609ab0bd5831ac13a21ed112909a10cbb4616fd0fc18d06c1606098119729023ab15f782f38979b13ca65e1de5107487ecc10e60c730f698574c17a616f3042587eac17560c4304cf9f8dcacae0b02a997c267cda5e15f304198792ce7696d2f840087d642eb2592f065982f4c14965954ac97c200413a25c130f685c4be10021e890b698274c3ba61ed30ae982f4c3e6617730b7982bcc15160c730fac85d6441d26c4f04e887b4411820d21048c8e734ad461f99059487ca42d09782f840087be4fb6a41cf0b698274c3ba61ed30ae982f4c3c661f330b5985bcc1616084b0fd582eac18e61f590bac883a414326c4f04e887b441a4265cf0efc9273c133d65cf85728209418864571065c82c0a939f1e8904e4821c4b26e0c10a0e7c7a24d89e64cf057287794133e74cf0b7987bcc13e61ed30ae982f4c2e160cb30afc877e413a21ed1050c827244d5974cfaaa49453c100164cfa9a78339441d20a690fd987b4c3e6616b30b7982c2c3d9616ab0fd587d64cf461df905218286415a208710b7e876d42b6a1f8ca9a7c267cfaaa594f39a487bcc13e640030ae982f4c3d560c6b3ca7c5bf41485594f840082804bc9e400328a7c5d64cf461f2118b887b42bc9f080104c08d57418860a430b7e85aac3d561ed30ae9836ac1166311aa927c3004168228410af885a842f096c4f8b868267a989f1e0105c482124ccc9644faf0789562889f461d04e85e13e10021df333518336411660cb30ae982f4c3fe60a4b0b9a90e4c8c3a09810f6082f628f1f248905c88abc2b71f16d30fe987b4c1066084b0fd582cac6b3d7d8f8fd1947b4931e1ed30f9987eacd0860a43053996e5411fa3688a4c7c7ecc16d6430ea8c7c2234192e5c53054b5fa3e175e61030fd75ba3e15da1e1d3a5e820f46f41668f98b382bb28d1f084b0b258792c3da617d3041985b4ca895628f86bd85c1c4dc208ed04c48218c94863a510b298a9f2891f0cc12a4e5e23e3f660c730f6982f4c2de67054a847c83a4d085608f840d95c3a811f1e8906a4833846e820cd1048682142ae1f09890fad85c1c8ca97b0f869687d8ab61f1e890fd1835943d4a09a53f0783522861f1fa334219f5b477c96d0f840087a243e661db304e887b442c120a0904e487d0412420b291d505843e2f860bc3252a5f83e576e1f62af07c7eac2cd61ed3041982acccd45660f85bc826da8c1f088305dc5e83e11a253b70bbb8775c133e1eef06629eedc12f24e7d26075b03e12562dd4a607db3dc16a60ae505d785a7c801e164f0bbc8bf24f375700f8b2787c7c2ef26136a007c5ce41312086317e49de0c52d661153cdd8206c3c2a1f79044f8796c15f608c735798223c2d120a890f8f87ac490ee0d71056482d6c2eb608db066d877ac2fd60a1b0f0d8301c1a0e0bfb062387bec138e0ced0476832d444b20aad0b569f94c1a2661053e0997b4419220c350ffa5b3dea46e1e150bbc87de42d3e52770b0682ebc2c9e48f784479de0c10361e5b057d8231c13120863357985a241512296b308a87c7c90ee0afd056482d6c2eb608db066d877ac2fd60a1b0f0d8301c1a0e0bfb062387bec138e0ced0476832d444b20aad0fd69f94c3fc60d133f4a9f04c65c221350fce87fd45b920c9113dc529de193216a519ba549de3d121fa3343b85b142b8a1f8905248598c12c61f8f068793edc4ab24312b43bdc1dc2c9d4877b34982622e0ef7a130447541dee12a5eb4b03bc7fac10364a431d288599462f94fb78fd5831ac3da60bd30b699a24af76f1e4504a2939f4125e553704e754ede15da1fa30fff910dc2c861e4305a18358c2bce0be7045b82adc141e0cef058f8337c17be09df0fb49e4dc14f217150f0a82c543ef22e7505c787f34b96e71373eda82abc185e7783040d939f45d015cb784f287914128a0aaf06179b4dc3f56086b0f698574c1296174b273e99cdc5d021e0d311b8206cca6d4f3790389ef8c2c2255c8b39bc22d4151a611535798297c16be0d0d057e821543f6a525504709bd0ada6f0a8d35798d56414bd)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d2d2b0987d8c96c640e2fee0c20043d121f893f4782ebc156a7d5562a0bd5043da616d33697a250413e615f305e9820cc19661e4b04e8833042e69a9c18f4482bb43f460cc5496087b14138a7e8f05d798914a1467be33eaa9833410361e1d0bcd8796c157617bb046399a3cf0a64293068382c1c110e1deb0bf58786c13b60ac70b6d87e1c3b8e177b30af9ec4c145d92c1b2f69304dc482561310748593c111e7d8f05bc87c7cc0ee628f3c299378c852662453a718206c1a0e0b07044387c6c2f361e5b0fed830ec157615bb0bdd82bec118e1deb0bf58786cb3fe09db051d82b1c2f8e16db069d857ec3f0e1dc70bbd82c149f3db7418fd185d8d2e839b810b4f79d06198aa7810f44bd90411ae0d6f0fc482c5d96820ab53f4772d063f5e7be3040d8796c18defe416f2087794175e7d5562a0bd5043da616d33697a25042be61e552c527d5063c661f330b798212c13a22b870608715065b1a89410b6987b4c2de6084b0fac82cd418326e8ec4a0c2004da5e098104f9857cc17a6083306598792c7b39fe418f2282514d535de4185d79f554b71e42933b91922e42d9df641dc2085a7d08820c974620ae904e4867d8f2609883a3748356130f8f8593d64820b790447b89043bca4b62d920df7e5a4837a850bf28f80bc4834c133b09689062da61dd30fe98892c3da60bd3041987eac3ed60b2b25f1631063dca09e50f2282514fb1ee44184e7824bcc5361f1ec220c20051b021e88dc20c20043d129b8176c087b951b021e4504a2b5e0461e2729d4fc08206c3cb67cef3468834bc85267722cfc0c5c1cf7c6628f04769c6542b9e1fad3cf275e0610c60d172f498245b4f0309890af58e7b478521deb0f5493da337030aed0fd187ef410fa0d3706cb87e0c3f560c6b0b3587b4c17a608330fd98292c1566234b0b9a7b60610021e896ac0a36061662173104589313bab03d9814ac0cedc4982620e932f68f4b496c640e31a9c76607d302527d054b7a606f7c6081b0f2d997b46a72441f214993c8c1a2de1818b0695c3c10361feb0f8d85e6c3cb61fdb061d82aec2b7617bb047d82bec2d0e1e470463825e4dffe0b170ff38225c142e0d97064b9c4141a1a74e326f190a4cf0a60d0705838221c3bd617eb0f0d8276c14760ac70be385b6c2bf61f870ee385ded22028481052287914c2be0d16c240c30041312086359808245c3e8aef010ee08782414e20b41056487a841942086d0bd485f94da8217e30b9695aac4ef1ef0186008262410c60c89055082d042e8215c105e09857c89a60d17130085f8c581a17e5069287eb43c2e0ac90ba88942366031ef9066283004131208637c80994ac15420b410ae0a24043e5a172d3ed282b242fc660e904f885aa4155237090bc9830d41819f9018600826243b82170904b887cb417928901a1399a28c80e61dfd1b4e644069e467723068b8245c2c8a0cc50b4482a2452d616970f58835c4f5260801220f9e23c8dae08010600826242de61ef30af987b4c2ba608330ef98322c2c560a33049987fcc2e161e4b31c2a50041b0217410fe08f5ec1302086d0b5482aa43d3225090f4285a943c2d94018400830043d120aed05a0825c43c4216c904c08352414321e550f52834d413821e8504ea8204419321e1d0fe287df419b2398cb7ffc2c342e1a0baf2bffc775cfefe1de50f72883a43f660c730f6982f4c2de61fab0ee9824ac40d25aff06629064cf11e79fea2ffde23cb3fd79ff8f77967fe125e42933c2993c8ca3ff0d0705838221c3bd617eb0f0d8276c158e16db0fc38771c2ef6615ead7fc30042dda15e905f4823dc852678530683877ac158e0cc50bac8d754f11e56190edb821dc2f6e1fa52a9f914fc646a4f5f23825fdfe198a1eef060085bb4eebe09e90af4877a417d217f7047b90a4cf0a674e3068382c1c3bd617eb056385b6c1a76617f04c487914128a08770bdb954fc8a7e4f5f0564585fe1312623f0f589c4fc6a727cbf043b9e6fc15921e2927df85edc15ee407f313f948543eb1627f8f4487e8c2de61ef304f987b4c2ba60bd30fd9879cc13160d49051287b8417ca1dc904d29ec3a80ff09b7328f82494b3c61db6a7dfc7a24f5266b133c4785bcc3de609f306a487b4c2ba60bd30412877cc3fe6098b05f282a942d4a1db7066c85d44c3bd79bf8f44826243f4608630b64829c4179217c90bdb9ea4cd626788f04f98352417a61ea504c58860417ca1f630fe282a4c136e6f3f0bf15f2fe13121fa30431914fc2f6e553f056485b24179217c9399f87e143e4617e30ff187d8c9e7e09b7379fc77f41a714f3f8f4487f143fd21f591816827cc1a920bd305d28a2f2e67f0aa5040a97ecc136e1fc50ff482f943eb23ba904c5554fe3de208650bc2514fe13120a711b2c82b2410ca3234b89fc262416d61f6b2dd19107c3da60bd30bdb821dc2de61dd30495829c46cb22dd505648c8d414ca1db6b11fc262419120d713c1f8d4e4b746441f0bdb821dc9ebe3fe8bc1fc218ccdbe0877220f95f7c2f6e24b92269878542fca17e32307929dc3b6d57df8f4482624f5266b133c4785bcc3de609f30f698574c17a61df30ff98262cfdbe0ac90f1482aa42d520d49041282f942d4a1db7066c9877e3b7271ef33075fb7e3d1216c937af83524136e1ea5385159b7e3d1209890fd182c143de20ac90b6482bdc9ebe17b72dd19bd7c136e1fc50ff487d64605a16f304f9835243da60bd30f058262c19f20be53eda82e94ae456f5f8f889abba9ebf0d25125c5dd7e2d3e1f1f3a719378c85267853068382c1c110e1deb0bf58786c13b60a3b056385f1c2db60d3b0afd87e1c3b8e177b2c0f9857c125e1e4527cf5857e180209892d2f877042b8217c127778322480e61ef11c609a28ab4bf0c010b7682d042be216a1065083224a8be0af9342f9a0244342179caa2fc262414e26f9f05648205476a1685f843182be4a49e0c450632916142fc63c2304b85be7ee5de0988a7cfc5be4125e441f1a9c9967c2da67a930f698273c2de61f590bac85fa41932) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8940cbc8c7bdc3fdefb90d3c8d783cd7c671e371c87ee46131216ed0431820b4185a162d06a785a3c1ada0d073f6582c1b272350933df178e463ed60ceb05e9820cceac5fd9184c482b4c1b4617470463877ac10360b5b0b839424c5981d591e2c88583415a6c61106d17164612f2d9910b2faa6450a21d991855a901743f2ea991d3888367b93231dbd4848b464563231fff26b4746472b025b8f63507864615daf29104f682fb43b7abe918400b4c443f56086b0635859ac3da615d305e9820cc2da61fb3067987dcc13e60ab3107488c9c3da2592f069087d643c8a1f98f948e4a443b7a32a1267764a46131208634188bc244105a0c2d0b1685e7c1802088d05b68341c160e17070ef585fac103615eb0efd857ec3cb60a890b44aa24416821fc11b996a246180209a105d085fd3e1230ad30edea0245c8c1909186a982d4c13ca1de549e0602469f927ce50446b5184afc6081b0f2d93c8c2d1267e53d9496ca42c8a57ef6cf069c4610c61fff0b2187b8c3bbe15df41888597c15a62af30446b1843e6231dbd52886cc466542e460e988c2bb4a0261fa2f188d7b445965a311860082a8417e18311ccd0898557a23162b049582cac3da60bd3041987ccc18e61fd3284775446b4f60b96ca88d69ec2e2de511ad3d87e5b4a230ae70af3913b30a231f970b46b444372230c010648832843da20c611df2857042f820d7d345174446198a0ad367087844613120a5b0f2d877ac10361e9b0f18824c4c5560aa911cc738478c222af2c708c2624767a2d5304cd82b2414361ea9174171846131208c7066388bcc10361e1b0b838356c6965ca11d3c0bb04411a217790fbcb70443bae0a670b278223cf76e37b97070770461a1a91e129db7b046ae1e081b0f8d85e6c3cb61fdb061d82aec2b7617bb057d85a1c118ed810dc08c87f48325d811f40882c351021e81184138325cd692e460c408c5c3414ce57fed808c300413120c710fe08f4c340230c0104c4857ac16b64124dff0de525dfc253c905d77bf879fc232a104cf73f8615da1fa36870b67843f7a0c7d053e827b417da2069693087eac10d60c6b0b3587b4c2ba60bd3041985b4c3f660cf30fb987fcc2e960ab3376b85d643eb2e5e15af08365c15a6d5e12f09948db6bc320e92c97757864a42ee6106cb797862c1a170d06868365c10beb4612fab7678615a6e9e0ccf0d924d58c1e9e1f770858342e1a0d0d50f087854162a91e1a7e49abccd691a1e18662b0786f3766b48c0f0c2bb43f465077384a980349fe9eee1da7087854162adae12b098ee84c926ac615d709ad243ef20a8d35798323b75c330d529aa76b87e1c292e10bbc8e3d4151a6af36f308793b65c32cf54cd09665325c36fc905bca338459eade61384a82a5cc39a088d3ada87d643fd2d780c670f8904139a0a8eda70fe3842e72561306629f7e4d69246e5240a7e386a26e0cc537e4a238551c1e8e1ccd0ac38351c36b494cd093f2311c3088d59207c38754c20aecd870c22349f91d0e18b4f82b4dc1c30cc55eb08593d1ec21779291b6fd8613121f5b06bd8581c2e0e4bf9056463d86192ed7610b06b6683aec3a7815db0b89053342088f0f8f82de56481bb61ab879064c103662453e7285e6c3cb60abb0bdd8231cee46581f2cff8273c41d27a933c476f5863f46173960b08325cac2641930b0695c3cc48a50a3040d9f3942f361e5b055d85eec3c8e08c73b9193c8c151259ff04e7835c4b7465e8506118788cf4f660e8e0b0c2a34f3761e150fbc923dbbcc30afd283b8290bdcc308013d2b8d3c4131e1ec1046087de4d46e334af330c200415da0bdd041e836647f162e8b049a87b041301aa618b698fe2c4d9a1ed305ee89e83a4c30aed0b79827cc3da60bd30b15831ac40d21e1cee30c7eac12560ceb35f16b18614863e410bbe823f4fed1b4618b8a985b3a8c31feb222ea9e03c8c30ad3060085bb4f41e17f12677b8605af42cda10af4877a418ae16770bfb8285c1af299a1047b82234e9c617771878baa84dada651d2dc7876dc1922d7c141d09db8baf430c010b7683654172a1ed704d78787c112e0d794cd0857bc111a4de30f77baa84dada651d2dc783245af821ff541d0c83a410062e8b75e0776861afa0803053a9f69417e9cda18fd1a4a85cb42176306cb835e52e81e5a184bca3a843baef9a0c2d0c77ac1135f9a185d79463db34324954cd0d47b543421de51a9c82dac19d61ed3041987ccc14e66842d0d0c7e8cfb1e20e90fd9829ccb72a1ed3041987eac19d63cb2c750d463cb8a63acb7d5096e3d354265ed6350c7b943c8ad620fd50c27943bcafdc1755066a86111a1faef550c77946a720b6b0fb587b4c17a61dd35e9064a8615da097973a0add057e420b170ff38325cb8a60a9731229428cf7c6081b0bcd8796c157617bb0463a428413ca35393eaa82dac3da616f3042587d64570e1735059a87974dd1d90a1b2f6829143c8a0d174050de14c852651fedf90e3f04148a1ee504f2823959842ab210f2282ebcfb1e1f1f31229428cf7c6081b0bcd8796c157617bb0463967fb56435c532dc7af4843da61e450f4487e8dac4215c50fc48598d3a420c6ede90c7ccc1096ebc0ce90c2bb42c56b921065982acc17a608330525859ac2e6a0b351e858290c18ba74bcdc90c2bb413a2ebc106258292c3c9615d305e9820cc126609cb0fe587aac18d615f305218310d1c4216fd0f0e8776417ba0b58c710c2bb410ba4fad14257588610020aed34f199474dadaebc104258312c14961e4b174587b4c2ba60bd30419833cc2c561f730635857cc1486ec210f768297416b20d210fcc7b08615da342d11937308610021e89059885cc411621e490f0082e24109253a504a28775cb8a66d6d04e8a7f043da61e3305c58212c3d9617cb0fd5879ac182217350521833f42b86212acfe0c2bb42c561e1d0f6e963131f831e8965e087924fb65d7c18fd9831cc14e61ed305e9820cc10961fab0495833ac7aa9ebc18b9a9dabc1669cbc1d4e08354c16a61de57ee0a4f063f46) (ReplayFast.packedGroup 6 0x862ee04f39c43e3e8c0958389166dc8118c09f230a33452122b4d14a04e3105dfc1e40984c482af449aab0710b15824acc51e37f53a71989143da60bd3040d87ccc18e60c5b0f2d823ec15f61e470463883a4174617a304e887b448b0a08e106489478c2c9e84f13c29af144160e0b490f9685fad46221f8764f8994ab57e30a8d31479935c10360abd0ff5989d57be1e3f1db78a87c5e62299f13ca4aebc37be3628f53c08868d8c223c8b1dcc8206c174617a37088a38445aa6168715098a745636245851d4e8b3b333e317f13ca1876f513e1c9f18538a240313e3e46121d4ba0442e729cd16ca8b864343e30ae760f8c76f561a2e460ff78fdbc43eb1bef1ccf08d4e416d61f6b0f6982f4c2de66c0efb78f998535a1b6f18b0685c341a1a628f040d87fad55e2daf15d78c76f5c8c1daf18b1ab0784c4eae810d578c799c91560826c578c7a9c175e53c96f68b918325e3bfe1723078bc615da84f1040e8307415ce0d370bfb8787c3bbe09ed05f685a7dcbc209790edeafa44fbf20d97309bac6c309e316ed0431a41c5a1e20d9d05ce85d0c3e861de7065b8303d2961d0f1860085bb59ae208e904f4857a43bd20927062b835dc3e3a0a9d050b835e410c60a830bbb85c35f16208f704469f394c51ec6113c298206c1a0e1dbd0f2d8361c3bd60bbd054482b1c2f460ba333718ca8c982617e3107487f8c178676630bdb735c6180216ed5b3883254132a0d9505ca87e9c3dae0977044b835e43dde170d7c58857bc111a4de33e729e14c1a0e0b070ef585fac158e15fb5058ae2c43e1e1dbd4848b8f435ce30b0d6738ea7457a2224d4fb38c31cc41d1b671f038ba1c548e2c6710f26ae9c38ce3160d69209064ce209ba71c6388325c14ce1dd706bcac9c4156a249569206c9c77ec21f1f040daa7443cb60b470463ac1c42d120a893d4285f943f4a0a655358631c612f2dad10edeba045c8c279494948691c62f4e74550b779352530e2088d6920661c6d28609eef438c262416927df93c0c8583560e3dad112faafb4320e3a0717038fdcc416eda071ce58afec4192a0d7732a16fec7b762160d303b8f22c77322d536bd8aeec4124eebb0ebd8c30042dda0d9505ca87bbc1a1a57b30af76eec6b60a7a84edd8f6b459762ebb1857baf2c42eedcbb1e4d8830042dda086354d8836542f2a0a410af785a347f4650c310d1880e58c223c8b1dcc9c54c7722a4b10bf18206c12621e31062d8201c1a221e51234e8a58c6cb20bf0d4d8d84dde361c9b1855aa0ac5e363e2b158d8efd8410361feb0f2d82d1c118e1689054487935dd620a8d15097bac6180270055358829943ca216f136bd82d043f820c30d358c262410c60ac9200282d6c19b61deb0f0d879ec138e08950b3285f8dc6221dc329ca78ac613120b4905469e06305631eef7e58c2fbd79631dbd04e69e83b396316ed043183674173a17430fa18779c196e94b1868fb5643c963bfe13d07692c610c621a3101c89e43f1630d7941886e2c610c6c8b1044185f8c2e5a9050e458c26243fea0bf50ba89f69415921f110b3a682c63bca20e90fd9831cc3da60bd30fd5824ac4c2a0c436ed08290bee630801057687ffc11d20ce9057485ba43c4e0d27042b8295c14ee09770b7b827dc3bee0bf704078303c15a61dbd04bcbb4c413ca353905b587b4c2de67102f698c5da4198ac2310f0a87f359c621ee50472879143f6ee9310b0685c341a1a0c17357987ddbd2630cf75098823447cda3ffd0fbb85a34a1466275279b684c6182e0b5904f9857cc17a608330659831ac3c96aa30e718dc40d446216f304f9857cc2e1a1ed305e9820cc3f660cb306358792c19ee20e95518c27443da20c430521823841922080306beb7f43446354d3060b708c728620c177618858341a1a48ab0fbb7b0c63f9a0cf704e6ad0c4dc061f76da18c5a34e1266da4ca18c5c3416b216f304f9857cc3da60bd3041987ecc19660c6b0f25883a413a21ed106218290c11c20c910401835f43f9a0cf76fe8c273413125c530b9a82cd43eee1f95066a8223485264de3060689304c94587d18b068343416da54cb0bcf66f46151a1f96f5e8e0c44111a165ee5e8e0c4455c98bd18468969ebe7a31fff76e88265c2e1ac990f1e8e89054f22162b049587b4c17a61f3306399958bdba308d158c894edb9ba30c010f18824c50ba2165105ad82d043bd61fc130c961746180209890f18824c412a2165112cc6a746161a99a0e4e8d107c6a7189d18600821143f0a0da10b2c6474616da1f1506b668746a76e1fe6e0e8c7e8c1096305905256fb4612f29ed0ef68c76f4175d9ed18ede85bbc2d3e0c97126a858ac12560b2b0f6982f4c10661f33063987f4c41d2fcd0ed68fcc4414cd9ad185b585dac3ed61ed30ae982f4c2de60af3049587d642eb235d5702887e63f9a36843124a6f3461af283112a8e6734761a28cd129e49e525d1c18cd18eeb82ebdb341b4d18569b5346f292b0d13047a93463fd61f1b0bcd8796c3fb60c3b055d856ec2f760afb0b438231da1a1b0d1a1e485a7ba1a3d95105d7a2d448326b8112cff9d38c160a1e453c299378c1a0e0b070443877ac2fd61e1b04ed828ec158e17c70b6d834ec2bf61f870ee385dec9f3e6455107462d4733421f1f3c2990a4c9bc659ff3a718341c160e08870582879143bd617eb0f0d9304c13b60a3b056385f1c2db60d3b0afd87e1c3b8e177b107493e7bb2a3170d7f2894f2533424fc93df19428cc48a081b0bcd8796c157617bb0463a0283fca353c94848a66859ca2081b49c893f239ca31feb047d82bec2d0e08c721399eca43c8a55cd78709304c932a20e904f987b4413a20bd306488238418d60a4306be93f24875274e3345187cb578a309893c2990a4c9bc60d0705838221c15921deb0bf58786c10da0a6504ed828ec158e17c70afd8771c2ef625090bd4721461832081939c27c1463fd637f5040d9424b20a31dfd053a7814610020aed0f9083664126a1e5d0f0e77e461a8a1dbd0ae691a3cda1e17350f698bb242da6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92774d46e9a63ffed26904d3829dc2b5e096f0577aa6a5a45283a8e934c7ffd44d208e75cd4689a63ed2a469064a87e9c12ee171f54d4a0ea415a61ecd7234a07843e1e1f790662a0623c8d30d0d5344691a62dda0863703487d0c181e0d1f058e8227553520ad30f66b4444198ad069b13a8a605b911e0698400afea419020a812516aa6a37f5308010576b4ea4152a1695056987f342ddebba90686827bca14678cd0662989d4bf36cdd0ddd4d35243c6a2e8b65d4833157f11cba98fbc8a9d42e1e090360e874ea7c0e21fcd0569b0ea3475351ed499470ea69cfa92f0c1d4e66a53551fda9840087a243ffe16810f408592418ae1e3754d4965255251d5a98fff858354a2285a90546878db0b530a8d0fffae6a613ee081f7824666a63d9aa9a8f4d4c35ddf291a9a98fffbeaa5ad5281a90698824dd17a2b6a9040b686a62ed21fcd2c95606a63ffecea9066b828dc3c6e0b37065bb12a39d53f0494954b94456d53170d4c5475aa610021fff04408289c11ce1de77a547eaa614ce1dd77ca4baaa335531eef7a147aaa63ffe0a9f0f7787a7c193e0bd7489474aa613cea8a8c954fd2a43dde1e9f0bd78327c2eee0a674654835e4192e1f696654c7f35c8c18ca98fe6ad0a3e9538bd17c54a5444104ed5110f4bb12a63f9a176972307e2a61af2170d5288a62a7f542d190f454c59a55c91a8a98600826243ffe16410f208298416c217610fb0823242c4e0da7067387b9c17ce17e70fe6825e5b652160d0b33834342e1a0967061382b4c3ed20cc57994948abb65316676594a4245a652d190e594c309da65253b6f994c7de4f255b3298495ac523a65309cd05b364ca7a452fac9056985da506530cc57694ba0457de2de614fa47b4a63c8a09457a94939f5d021f529f4089eca4ef06081b174096ca34a530c670aeb876bc3fde171f044b82b4c3ed2f288d494c7bbc3bae0bd70f4f8599c193e91298fe6af0a41b3e9428e094c7ffd02531e3778247f8a6131208634d14820b4185a0adf7a14be2c43d2e0ad30bb685c1c103686295f789a6730c5309450f2282f3c5d02172ecd14e08a494faf8b14914b48a415a69bd15944748a6139a0a6ec914e88a5a8521716d114f444415a6d048c114c367de851fc298fff82a7b78531fff04b787dbc15de0cd7053b856bde8530c9f5a14c5ebd2851d42985699a6cb2853fac94214949455ce22494c214c5da583921f1f28519ef8c10361f1b0bcd8796c3fb60c3b055d856ec2f760afb0b438231c15a60cc53a71b41243c2aa5c90b4482a24113e0d7145e48325c9e6e700f4b64824bc157a24d50f2282e8c3c560c230ae9bf923179308d171e4a672449aa9409723078f277022ec111f4b9dc8cb3fe0abd126a9a344139e17a305d1824acb7460cc3061182f4dece2ce08d2e4d89d4192eb9c95c08b4c2373938b51126aa67262c56092b0f6982f4c3e660c731074827443da251e330b18bb3383930ab557388325c15a60cc560c487de49cfac6114b6482af5a892be49672465b26f76ee4b0f364c262410c6082d0616a4743f593095304f28d4e416d61f6b0f6982f4c2de6084b0ee9824ad259316ed0431b63242cfa1e7d04be893545baa4f952b0c87d642eb21f4f0657820bc2fd2089957a487e941b1e0b7904928e3842c71d8c98b768218dbe921f430461893545baa4f952b0c85d64199e16af349a82264c6a6661d157977d2649aa8f48cfa4c7da471eabf88d7a4c200590a20aecc7a4c200415daab490bb4ac524ac324f950fac85d645baa170d349aafe2590a22cf4d5a4f8d242ed20cc55fc48325c2ef22dd50b2778d2611a25ba357389107c492a69350bb4b9184ae1e081b0ff585e6c3cb60abb0bdd85a1c118e85496a68b91030a9379ff0af77e5263ffe0b270b2b879dc3dee15f70ffb8583c3f9a9148d8a4c5d649f2afef0c8a4c5ddc3b7a176972308273415edfe49854595a4b7c93081b0b8387b1c5fea26e0d724c5c35bf21ce4986008262410c61feb0f2d989d42d120a895624b492414620aa904d082d0560220c7105ad888e43bd60d13111174926131208630b4d8266c2fd60a1b050387c1c19da0d130fe482ab358930c01125987f05402285a10448751262f46f051313ab1843489317375e687112750920cc54c2487b9d33428848cc24f918561a289f0d424c589cf292e460c424c223412cdf0498fffbcf44153dd0498576afe24143a161d0af38267dff131dbd59886fe2610020aed50c4b0624192a0a950b4a87a542f4e16d706bb87abc143e0d010f80877b43fda097969c487c5c2dde1dbd5a18bce2613de0d0d27a174e2611a2e1890b779d1543b7a093504258312c14961e4b174587b4c2ba60bd30419834cc3f660cf305b5824cc3ee6170b06598262c18d615f310748d4e43da209d1052195b0cb9860d45281178626161a4f42d0c4c31ddc0e1c18984bca062618028af1594487e9c3dae1e1f0fc0829058d12160d0f7785c341a1a08975344daaac2bddc6898f77bca2411a22c9565e88293cc51ee2f1040d87c6c18c1f289fe588225b65130c0170448249c18ae17f70bc0831056912160d564477226150609870ba38e69359130a8d050b85dddf1623d84da44d8a3c10361f1b0bbba4224142e170d164a876dc18c2e2f0cc44f8f4441d21fb30639829cc3da60bd30419b71832113bcb1057b78227c7e2d2090b0698a3c10361feb0f8d85e6c3cb61fdb061d82aec2f760afb0b438231db6120c97313a82a242d122d535dd876c2611a20b0d05338775c2d3e1f1f5c089d38da613785326f18341c160e08870ef585fac3c3609db051d82b1c2f8e16db069d857ec3f0e1dc70bbd967fc3c8ad9091074a24241b06c9d0ec84c31cc17a61dd30495893548bfd8909c88482af5c8c2a4d12c0f64426174617a306118330df812089f04e796e8d9c12581f3d499967b9c131fa30f418260c49aa162b0f15824ac3da615d305e987a2c15d609eb063996c3c17ca2181041287d8c693e5184e904eafc414ce1dd70b4f8325c3c9adc08fe04c5bb4c21e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd9998400bc66415020ae7494c876f414cdf1998576a0664103a176f0bb485a7c3f9ac1f0c0cce7a642b5e92990ede85ebb3d33e6995b4ca5a6415da0c950ef6a1a636d3308010f40a5a663b7a9298f34cc775c3dde16ef465461a662dde0ad30fe6b4a643e2e1f690662b41243c2af3890b469abcba533170d355164a66180209890fffaa065d032d8990698832c4156217490fa48289c14ae09370f9b85adc102e0bd70b86a668548921fd70662a86a3b133e0710b7687ffda132169d059b87b7dacd292a8e84cc7ffd413208e7409468266131208634c8c820b4185a0a2d0b1682f8c2ece0a370ff782b7c3d2ee7190f66a4aa3ce330c010b76bd0a42e1a30f14cd085e7c15a6088d7364ba2a41a0e17070ef58206c2ed20cc5067d877ec3ff61f1b70c8a42453112a5190f72879157222172f0bfa82034f5561ea138c9694667a5a4c131074ae44413a208e14bc8664663d12d1190b248335c196e1fcd0bb4aa123a23316ed0431be0654832eaa90569b58642e861f4304f187e5c2e1a99a175e88597c198afd90eb0ce4aa5e43209e51a9cbeb2416d61f6b0b8b87b4c17a6170d0b798212c3ba6b328f90cf48a4d692170d164aa6225f832e8a90662ab063f8331f0f052782de4198a17695fc46b067183217696224630662ed281895970a4e441036a4d14948690674a2208270b868299bf0331ecd4c0c8779d25519819e754baaa3d03308d1780c6a06613120cc90693b4aa3e03309890fffabba412a609e51a9c82dac3ed61ed305e985bcc10961dd30495b0fa41a6217490fa48289c14ae09370f9b85adc3ed29be90f6694eddd5519be985eb8b755629217590fac8355c2c1a0d0d57a485de4fa561fd6e1f4f7ba5ee6253b70f66ac6443ed2d5e904318578c3bc616e7059bbeb23abd34a2d42f487b5c3b5e1fef4964617a6f29209890431b47a52592082d0616858b415c616e343e8ac523a3d3678358a485d643eb235d50b06abd2471ea69b2ef74dc40c14ce1dd775546bba61002d6e90b408775cf292a1d0eb74c7ffd75d20a57049b82f5d17a209cd061b6eba63ffe8ae905fb87b7c3d3e966945e862ba6131208630fffa83a4105a0c2d0b1685d9c2dee1fef0baf82b8c2dc61f69064fa2f443d9a0ad30bb68341c2e0e1f070ef58206c143615eb0f2d8266c198a0a8d43e8989d41512168943148ecf503c21f790b47683a7a6d2ee690522b81c5e6d21f6967b48299cf9564ab2e7b4faaa59d521ecd5294b48a415a6fb6968888abcca3661746fdb4f8fc43c8a1e15273ea2da59422a3a927e462da69e6e7b28f9b4c7ffc11cef048e9b4c58354a22e6690522b81c582521f690b46aa4a59d521ecd5294ad5a415dea3a904376d5a615a616ed0431b65a41062bf890fa182c74113ad068ecb4d3f242dda086328f6bf8a5065208150bbc87d0c11860b1d044eb72243c8a1deb0b57820ec3b7689d0f734fd9a410ae0a7705fbb49a3ecd3e66954d4b59a63d3e966984e68357bccd3d5a97ed4ae9a411d2) (ReplayFast.packedGroup 3 0x1fff6e2c823a41a4e0a57063b827dc17ee0c0f69cc771663ffeb859056287a9c1b4e0ad70f57859bc3cde0b6f0477b7b442ed2cca90f66a2bc370b316ed4dccac164133a17bd0b0f82f7d27321e9ed82ce41643deee398c82cfa6a57f3209d70b9b82add27320bd6dfccc7ffd1f3216df04ef8207d2732fc28c7cce5e6410cea8a90ede8599b2f33a799068fb4e634f33d3990b218777c12f292990ede8367b37331fff05308289c124e08e70b738779da73309794ecc64e6612f29698f1ccc237c12f21fff0fb3858dc2ebe0adf4ecced6642fde1f5f066fa4a643b7a0c9edaccf81c415dad999050e8579c19de099f0bb487f35ff11))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| pos 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| pos 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| pos 106 ||| neg 124)) (b4 : f 4 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 41, 65, 87, 90, 113, 120, 153, 168, 193, 200, 207, 212, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 76 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 212 ||| 2 ^ 249).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h41, h65, h87, h90, h113, h120, h153, h168, h193, h200, h207, h212, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b20 b32 b43 b45 b56 b60 b76 b84 b96 b100 b103 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
