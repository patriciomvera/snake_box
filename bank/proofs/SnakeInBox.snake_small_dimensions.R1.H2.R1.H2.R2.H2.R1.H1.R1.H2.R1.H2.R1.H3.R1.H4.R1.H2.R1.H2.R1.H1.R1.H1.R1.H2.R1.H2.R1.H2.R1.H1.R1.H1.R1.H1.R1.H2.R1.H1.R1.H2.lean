import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(56,false,true),(3,false,false),(7,false,true),(61,true,false),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(56,false,false),(3,false,false),(7,false,true),(61,true,false),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (56 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(46,true,true),(56,false,false),(3,false,false),(7,false,true),(61,true,false),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(46,true,false),(56,false,false),(3,false,false),(7,false,true),(61,true,false),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (46 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 2)) (.fork (leaf 130) (.fork (leaf 469803011) (leaf 738238467)))) (.fork (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851))) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863536647) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 120295719893927177397289094) (leaf 1187857))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 48929945329673) (.fork (leaf 48932092846101) (leaf 48932092846089))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 33538124849165))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 61026049810471) (leaf 34637770743823)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 96218744414351))) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322573461)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65424633258023))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 56630151028807) (.fork (leaf 56629748359175) (leaf 98531217821732469624815622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 1646665))))) (.fork (.fork (.fork (leaf 57730333745221) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 119311039013061)))))) (.fork (.fork (.fork (.fork (leaf 128107668971721) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 59928551710733))) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 121509793849541) (leaf 130305886871749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 121510062301381)) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 1695823))) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61029271330887))))) (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364581849158054887438)) (.fork (leaf 131405666967751) (.fork (leaf 113813078204559) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783)))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 135804116164807) (.fork (leaf 135804653068487) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 66526963769417) (leaf 53332287234073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626341195803))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555702301) (.fork (leaf 105181121517887267174711324) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690018385) (leaf 53332287299617))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710749391465442033838) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 2007157) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136904835801273)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 141304224768237) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 141304358985975))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))) (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4276563) (leaf 4227417))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4456847) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4555181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4424133) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4538839) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4489729))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 136350717116456))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 136351656640566) (leaf 548923))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1532019)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 14698512460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 136353133035596)) (.fork (leaf 116562057658446) (.fork (leaf 14698528846) (leaf 15772270670)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 136353267253326) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 15772319828) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 37716295688))) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38387613732)))))) (.fork (.fork (.fork (.fork (leaf 38656098346) (leaf 39461732434)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809)))) (.fork (.fork (leaf 42820592185) (.fork (leaf 43625996859) (leaf 44431401533))) (.fork (leaf 5505687) (.fork (leaf 45907976769) (leaf 5685933))))) (.fork (.fork (.fork (leaf 5767863) (.fork (leaf 5849793) (leaf 5931723))) (.fork (leaf 6013653) (.fork (leaf 6021709) (leaf 4496580611)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 25840603766799) (leaf 43433863553039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 81605370723237347941498886) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 1946378251) (leaf 6107160603))) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044227608610)) (.fork (leaf 57727112241189) (.fork (leaf 1433647) (leaf 61026049810447)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 33538661720085) (.fork (leaf 65424767508503) (leaf 93696104730988573316399126)))))) (.fork (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 1548349)) (.fork (leaf 139101174472861) (.fork (leaf 69823350956063) (leaf 1613893)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 43435608825863) (leaf 56630151012359))) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 51132458688525) (.fork (leaf 100344827939109294114897932) (leaf 43435743043599))) (.fork (leaf 61028197556239) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 67626206978075))) (.fork (leaf 67626072629275) (.fork (leaf 53332555800657) (leaf 53332555800609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 112434676557187077582258228) (leaf 69826975162423))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 135805189939383) (leaf 66528440393817))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528440164409)) (.fork (leaf 8523833435) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4292879) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4276551) (.fork (leaf 4309327) (leaf 4292957)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4292975))) (.fork (leaf 4211063) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (.fork (leaf 4325759) (leaf 4424173))) (.fork (leaf 745483) (.fork (leaf 745491) (leaf 11677687854)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 942147) (leaf 13690953804))) (.fork (leaf 13825171534) (.fork (leaf 1925211) (leaf 942171))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 13 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 3 1 (by decide)), ⟨(sz.scIncC 4 2 (by decide)), (sz.scIncC 5 3 (by decide))⟩⟩, ⟨(sz.scPropC 6 3 (by decide)), ⟨(sz.scIncC 7 4 (by decide)), (sz.scPropC 8 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 4 (by decide)), ⟨(sz.scPropC 10 4 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scCapC 13 (by decide)), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x0).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 42 ||| pos 106 ||| neg 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 42 ||| pos 106 ||| neg 121) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 42 ||| pos 106 ||| neg 121)) (b42 : f 42 = false) (b106 : f 106 = false) (b121 : f 121 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [84, 212, 243] := by
    by_contra hno
    have : (pos 42 ||| pos 106 ||| neg 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 84 : Nat) ||| 2 ^ 212 ||| 2 ^ 243).testBit k = false
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h243 : (2 ^ 243 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, h84, h212, h243]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 243/2=121 by decide, show 243%2=1 by decide] at ek; simp [b121] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (56, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 56 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b42 b106 b121


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6ee02ee8677413b803ba1edd83b701b7435ba0adc02ddc39b819ba04dd046e006ec3eb81eba075d0dae05aef01ae0eae835740ab812ba015d8797039740cba1a5c0a5dc04b838ba0c5d022e042ec00b83f3a0f9d03ce0dcef82e700e743b3a0d9c059d0ccec1338033a1e9d074e034ee1a9c0a9d014e872703276049c089d004e87c703c7781c706c74163a031c1d1d068ec0a38123a011d0f0e070ee061c1a1d050e8087070760c1c041d040e800707fb7e0fec07ed0df682fb00fb43bdb06f602f6867b413d803db87bb03bb40dda1aec0aed80bb073b419da04ec08ede00ec1f6d07b681db06db416db01b60eb6835b40ad812db805b079b41cda066c1a6d829b009b438da0c6c046df0436003687eb41f580f5a1bad82eb00eb43b5a0dac05adc3358135a01ad0f560756c0d58355a0aad01560e56f06560256822b401583e5a0f2d81cb06cb4165a032c1d2dc1a580a5a092d00960f16c1c580c5a1a2d05160116fe1c2c0c2d0216820b000b43f9b07e603e686f341798079b8773037340b9a19cc09cd807307b341d9a06cc1acde0acc02cd0e66833301334119b00660fa683d340e98369b82d300d343a9a0d4c054d8253005343c9a0e4c064df0d260526809343898189a044d8213001343f1a0f8c078dc3718171a038d0ec606c6c0b18331a098d00c60f46f0746034686a341518051a1c8d832301234111a008c1f0dc1e180e1a1b0d05860186c3a181a1a050d04860086fc3c181c1a060d0d060506808361c0c0c0d02068203000370ffa07fa81fd437e817eb01fa0efa837d40be833ebc13e803ea1ef5077a037a86bd60af402f50e7a833d013d7047a007a87dd41ee80eeb0dba05ba80dd43ae81aebe0574097500ba879d039d40ceb0d3a053a809d438e818eb811d021d400ea1fb40fb581ed06ed4176a03b41db5e0db405b50cda826d006d43d6b075a035a86ad41568056b872d032d4096a08b400b587cd03cd40e6a1b340b35fe03341d35069a814d024d4026b0f1a071a818d43468146b808d070d4186a04340835800d07f541faa07d41bd5e0bd403d50eea83750175433ab04ea00ea87b541da80dab86b502b5405aa1cd40cd581350235401aa1f540f55f03aa0daa82d5406a83aaa0d5581550255402aa1e540e55c0ca834aa0a55012a0e2ac18a808aa0855002a0fcaf07ca03ca86e541728072a1d95836501654332a09940195c3d281d2a06950d4a054ac0528392a0c95024a044afc01283e2a0f15038a0d8a82c5603141d15068a814502457008a0f0a838540c28342b050a010a870541828082bc1028002a1fe507f203f286f960be403e50ef28379017970cf204f2807943dc81dcb03720d7282b9405c839cbe0ce404e50472803907d941ecb03b20db282d9406c83acb83590159412ca01641e6583990199434ca0a640265e1c640c6502328219001943f4b07d203d286e941748074b8769036940b4a19a409a5806907a941d4a06a41aa5fc1548054a1ca5065202528229600a41f25079281c906c9705920192874941a480a4b04920092878941c480c4bc3448144a02250e12061281096082400250fe283f101f170de205e280f143b881b8b02e20ce28271403883d8be0ec406c50d6282b100b14398b066202628231401883e8b83d101d14368a0b4403458751035140a8a09440145e1e440e450322869102914048b0e220622811141088008b87e103e140f0a1b840b8580e1076141b0a05841985f8261006143d0a0e8406850d42c1508050a1c8506420242e088400850f8283c101c161b040b050182874103417814102414020a1e040e050302c3408140a02050e020602e04040805000287fe03fe607f81bf905fc80fe077e7c1bf00bf219f904fc00fc87be60ef806f90d7c82be00be70e7c067c813e411f001f30fbc07bc81de436f016f3c06f03af20d7902bc04bcc02f03cf20e79033c0d3ce0a7802790e3c831e011e6087800790fdc83ee01ee7fc3770177203b90edc06dc816e619b809b900dc87ae03ae7035c0d5c82ae405703973065c025c822e401703e73c1e700e721b39059c019c874e60d380539049c804e078e7071c031c868e4147004730e1c061c810e410700073e1fd80fd903ec86f602f6407b30eec06ec8176433b013b3807607b641db206d81ad982b600b6439b20cd804d9e08d800d90fac83d601d6436b305ac01ac875641ab00ab38256005643cb20e58065986960296404b21c580c59f81160216400b21f980f9903ccc3730173203990ecc06cce0598199904cc806607a660e9806990d4c82a600a678726032640932089800990f8cc1e300e321b19058c018ce1d180d19028c8246004661e180e19030c868602867c043038320c19020c040c800661fe80fe903f486fa02fa701f40ef4837a40bd033d304f400f487ba41dd00dd3c35d015d202e90e740674813a608e800e90fb483da01da70db405b480da43ad01ad302b404b4805a43cd01cd3f819a069a414d202681c690634c08d010d200690fd407d4e07a81ba905d480ea076a60da805a90cd4826a006a787aa03aa40d521aa80aa90154c3950195204a904540054e1f280f29039486ca02ca603281d290694814a024a7c02503c520e2903140d14828a602281c290614810a020a700140fe483f240f90379305e401e4877241b900b93c3390139201c90f64076481b261ac80ac9016487320332702640464803243e901e9303a40da482d2406903a93f06a402a48252402903c920e49819206924149202481c49c18900892084900240fc4c1f100f121b8905c401c4f0ec406c48162433101312018987a203a240d121a880a89c051039120c8902440444c01103e120f0903840d84f82c200c243a120d0805090484c02103c120e0903040d04e0a0802090e04830201026080800090ff883fc01fc786fc02fc407e21df00df1817c067c413e201f01ef1c1de00de21af105780178c39e019e204f104780078ff0fb807b881dc436e016e20371875c035c40ae209700171c3ce01ce206710d380538c04e038e20c7102380438f00380fd883ec40f6037620bb180ec076c41b6205b019b1c136003621eb107580358c3560156202b10e580658f812c022c401621f300f310398c3660166203310e980698e053009310098878c038c606301a310518808c070c7830c010c4106200301fd107e8c0fa037a20bd101e80ee8e0dd005d10ce88274007461ed00ed1036886b402b47e02d01cd1066881340234401a30fa807a881d4436a016a380d4075441aa2055009518054079441ca206501a51e0a5002510e2883140114410a300280fc883e440f20372382e400e443b220d90059186640264403221e900e91f03480d4882a44052039220c9181240224401221f100f11c0e2036220b1101880e88c1a200a22091100880f08f0708030886844142004221c11830401044102200101fe1c1fc00fc21be105f001f0c3bc01bc205e10cf004f0fe01e01ee1077081b806b8415c301700e708338409c011c3803807d841ec207601b6182d800d843ac20d600561e096001610f3083980198434c3053001308718418c008c38218001843f420fa007a186e802e8407421da00da1f02d00cd08268403403d420ea181a806a84154202a01ca1c1940094208a100500f90c1e400e421b2105900190f0e90069081484124002421e2183880188434420a200221c38401842042104100010c3f801f8207c10de005e0fc07803b820dc102e00ce08270601c01ec1076081b006b070560016087304198009830460006087d041e800e83c3680168203410ea006a081506094001410f208390019070d200520809043880188302200420801043f001f03e07801b8105c080e0076041b0302c004c0806043d001d0381a006a04150202801c81832001204110200801f01e0f0007010d8082c000c061d000d0102808240004070f000700818043400140301000e008300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b30ed9821cc3fd60ceb0ecd8c2a616ba1f9305318318c2d8627298bee8eca6104609529594c5f7418461d9c9194c298c3d720c1b0ed985e2a4a531ea11de04e4a616ba1dcb0fe5890a42d6617b30f8c87dac143617dd05118318a44531715058c890a417a934298ad4834a248531dcb0be585acc3b661f6b0bc58f324197137c993a48306a4f9316b30ee54ef2676a21dca95e4c31241216084b0f64859e42d220cf904988792c13660af290e4c5acc115609ab0bc6834b24d9316b304d98212c3c9622c98b3c833e279930b5d044188a2269930c790fdc82d141a7128c984d987aaa61931ec90fa8826027e933ff10fb54bd263cd62ff105b549d263b66089a9da4c76cc1ad52b49865c85c843d7123498f4a820127a930cc5063c4b526186a17929aa4c5acc12960c849ca4c2e345293179b05fd4c5265f62352090a4c30046d020a489724c2acc130136498fc48318417b6179b0fad4c9261802175d149082ac42f3616db0bc38296c127a1fdb0ffd85ef43f121fa10f464ee2610a630710bc982e4c11c60a130b694d62610020b5d056c833642fba09811f44c5bac5d1308730fd94da263c6608a29344c296c3f8e30709544c2dc42ee23a809144c5a0c2fb93c89852487e2410921df106b8834a251130bdb0fc44c22619720cf91f84caac417152f0985f8834a26e1316a518c882a4a761316b30ff54ac261012081d0fc448c2618da3d0986a885ac25a13086d1a84c20c4156125098fde824f272130801067482f543b9617cb0b59876cc1566178b0b5c8c82612c20ce104c04f0263d863ab11fe04d0262eba1ea3049e8250c2f0e179b04a34ffc62d661e6a97f8c5acc2f661f6b050d8984257e309b306a54cfc61ab6095a91f8c316410b22df1849e828e4168125f18fe58298c2f660a1a98f8c2e6c18b6179b052d85b1c3f8e3af1983882e4a55e334910fc44cbc61802175d1ab88287418f22551049e829643cfa0b4105cd8316c2f360a5b0b6387f1c66e330710bc948dc616820c5106944b5c614a20bf89ab8c28746aa12571867e85c1272e30d6105708260262e30b5d0ee582f2c2d6609b30fb585dcc3c9617dd042885b0c3df12c71850d8d1c617aa17b30fe54e1c61a5217d115484c1c610a608b30f9985b4a5f63228104234dec62eba093d13e88cec25763179b066d4cec61492175d049e8acc43f0e08470ee88216c14b6173104bd878ec3ca215f91e484eac673221ef89558c26cc3c9532b1842c831645a613cb19ec882d025963093d1a58c296c108d24b185248336c15b6179b042d828ec14f60d290f4a82fe276630be30bee4acc61802175d0bcc87e645a630b411a98c24f412b60d5b05234a4c618020a490f518297417721ebb04dd856ec2f36085b052d82e6c3eb60a3b0f3d85d6c2e7616db04438c74416821dd115e849f4619b63bd18bcd85e1a57a3173105588a3443ca20d510694829b42be20b2d06304c74618020a490f518297414a22e610b9885ac4144208310be8829b41a5215cd0f4a856a251a30a490b98821143ca22f518f2a834a26ea316db0b5849d462fba3b518b5987daa56a30ab30b59859ca46a30cf9057c87b0c10a135519788889424aa30c01052485e1c108e0a470bcd8296c1ab60cdb05ed878ec12b627909128c300414921ebb0add876ec2f360a5b0f2d82e6c147616db041d89e4616821f89042487f04752123918f5d821e27b230b9b16c8c5e6c3d753591857c8298c73231e4b14c8c26cc103531918b6585acc2e353e918694825e412761e5b043d4ea461ae222609548c292414761e7b1e48c34a43caa0b849a48c5e6c17b5249185118318c2e0a1feb0b598252a7e23179b0f3d4bc463d7636c11388c5e6c14753b11852485f643ba208790b988f7843ca21787042385e6c14b60bdb0f1d8b8463f1236118af8834a24c233d6105ae4e846184617dc9508c300419b616db1e4085e6c14b60b9b0bc387f6c2b763de10fc48212410f20c210bd082d0257c31ebb05dc4cf86138617a291f0c28e412793de18bae8590c1086093c92f0c200416ba170d05868d3842dfa0981043a85f724dc30b5d0bee82bf415261f1305b287d8a59c31fad1cc04d38616ba0ab30fd985acc10e60d2b0ff585bac161a0c63053185bf4157a17dc91b0c7fac18c53d6186318298c18460ac30bee4e5862fb2087894b0c5e6c1735316185ae85c0c190617dc9730c292414a21e210b98835c42fa20d289130c34a414d217309630c31243c3a1f929230c31243f2616530f2987b2240c30c490eef8587c3d9137a18b59834aa4f430c0118d0821243fb6083b052d8796c2db608070b5882084171931a1860087f0414422ea18b588f484171926a1852485ac4156209511150c57441a513ca1860089c843f121fdb041d8296c3cb616db040382ac417421d8c9390c30042b421fa11990c2ac43b1a3d218b6d8b48614b61ffa9a90c5d7418861783049e4a48618020cdb05ed82ac42b421f889b10c2e6c18b6179b052d8336c17b61e3b1610c7e2410920a490b5882ac413520a6906944ff062b5a1ec305314df0618da167505c64ef063b5a0d8306864cf061802175d1fa085e6c17360a3b0bc382d046d820c791f60c290c3f06093c9b60c3004149215bb0edd8296c3cb616db041d87e24109215a10af885cc413520d289fa0c300417b61ebb0fc4831e417721f830bd08850416812d418bf8820e43f120bb9041d8796c3b7521418bae82e6c12b6179b06ad87aec148e0c790521824f278830c0105cd85eec3cf60b410f3c858e43ba20b849fc0c59442ee208490bae82f6c2fb6179b042d85e1c2eb6093d06ba8788273030c01052482ac42d620bd10fe88da062ca209511d40c2d041a520c5b1140c296c3c753c818bae8336c2db6179b052d85e1c2b760c7905dc8200c2c86093c9380c5d7410a60b43046185fe4145d3d0186008292412220d110b984e4063b660b0a9480c5d741736165b04ad85e6c3cb60d5b0fbd85dec148e09c5049e82ef42e4934018400831241566090b04c08357c3d91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15bb05a085e6c14b60a51051d85b6c4ac93ed593d482d025dab0c010bae883543cf217bb0fdd88b562f360a5b0f5d8316c108e0c79146ac2d0414b2093c906ac300456620c7910a08f20413760b41042d8294414f62d558502878d42e6125558bae8214c12fe35e50ba18793c614a3e65063f82dfc2efe1f7f122a8ba543bce2d949a2ac5e1c12792455860085d7410a61ea30ada876d42f6a1f9f0ac682fec2f361e870fa38da243ed92d958f518f05416ee0aa304678acc43e8e2d91063c4ba5618020a49042987a8c176217b1043887a5c2cfe0d7f0fff85ffc17fe1dff0aff827fc3dfe16ff1c8a8345c3bd2084905ed85e6c3d0e1f471b44833b2722b0c49063a823342e520c89053f8359411fe0b97067f82e6415fe1e7e9e0ac30042eba2015050c8586413ee170f1df24805618ea08cd0f888cf943f9d27e58bcd85b1a77cb0c7916c88aa4267cb2b311f2c48f96185e1ecf1b92834da6bcb272518b285e3c1a9e098f0fa787a9c152e084f0b3b87a3c118a38e51172c21942fca15e5049b8c9942b1d38e586008da943b1e0c55048987e1463e21e7b04bd82d042f36085b05288336c2c7625659b7485cc272cb0c750f888233262cb30a511328f99610ca1de505f287b943ede0c771932c59c41911226597d28e19416ee159705d38ee9270cb3c051b5287e5c19ee0c671dd24be963e5e3c051b5285bba774b0c0110d2856bc119e2b31063c8850413760b41042d82944514921a59e028da94454a0ace9b52c3124608a17290bf685994191122a59598831e4608a09bb0f888216c514b0a7b17d44c296168a1f4504674fc963bca0ce50f9b4dc963bd232f09392c5d742c7a1e3d060b87f5c624a0b4e9692c200411a22fc49292c7e4c724b1e6b1492c5acc56f131258400824b45b8a08d1066887a742c5a2bc5134285a6c13361d9b0b59876cc10e60cf30b55856cc3e162fc584c08dbe4119a0ac105984af1618921f93044e8ef627b8b08730f854b716198a39c51342497162fb20b409ce2c200418020c4905ae85a6c3d36099b0acd8766c2d6609b30ed985ecc10e6088b061585aac3fd608f306a5856cc19d60a4b0f858218c62c20b3d0f6187efc2fba0a2f053c82f9419fa2d8504ce858b43d922f8504908280415a209af182287c44590a0b410bcc8f5246cb22fa89822c31d411992045856a85d5413492f858400826042da21d910b82823342eaa1dc10f544b6161892089d0fd487b22730b0b5d0f8182a0c2fba3e858675876cc13362685977c87e4a750b080104688dbe4130208e105984b21617361f9b0bcd8216c18f6097b1042c20142faa1f849782c200416621ea90b84823043fc133058b598ede2460b0a2d0fa64f4162d361e9b04cd85acc13661db30ff5856ac19d6086304a68a7e24c0b0b090b8485994134a17550f544f01617b20c55043c88be42f093805840082d743e060a830bee87dac2dd616b30439833cc3f660931069887d046bf31e6104c0497e6189237d90fc94a7e679f20b5c98fcc24b418c521f98fc98fbe62d362ef98f4e8254a6df3080106248234419a23e98997cc83e43f2522f996c8879ea79f30d2d0431823f4167a17dc9c7cc33cc126128f98fc98c3e618c620f98b118254a7ef30c4906ae822a4131127798fc2826ba76f31f9315bcc5a6c12a533798f4682e342eea0b030631887243fd53979852482d0417360c5b0bcd8296c17b61e3b1d3ccbc243f112a7986008292417f608070bcd8796c17360a3b041d8b844168120798559856cc3f6616b30ed9821cc3fd6099b0b758c2a27b730801055985a6c130230a906908a76263730c010f3a87f045d730b8d042489ae6100e1e5b041d4aae65d5215b2995cc2d743f261765110c85acc3b161dcb0ff587ae42d720a63063185af43dfa08f90bee82f5419d60c3315ac4b4e62ce216249a9cc2fec4a73296105a04e4e616ba08e505f6884e62d260cbd04e14b8e63bea0b409b1cc79ac16d616b30bd987dac2d360a1b1dac4b0e618020bfb0ffd85e6c14b60b9b051d85b6c4d420b409becc26743d3a3bd98f648254c3e1608730ecd4f7666412080096ecc7b246bb339010675497663c4609529cecc7c942d8929d984988586c10e609f29f6cc31243f26090b0b4d8eb6666321ec8956cc20042cc21f6104c04f3663f9a0b8d04838216c2ff538d99b0882d0251b31e07186cc9c446dd120d9840085d8414c209809bacc5ba413d20d289daccc58461512b598ed98cd661336095291acc20cc12a53d59860082e6c190e1e8705a0879b43fe21df504764f9663ff20c791b2cc29ec10b609ba9d2cc79ac2d661f6b1e648da6278b31db305054b1662dea1f2d0ec68a524160d28598add821e260b30a1d0ef48fe667942246897ccc79ac16d627998b5985ecc3ed6169b050d8c2a27b330b7104244b66614d21f889accc5ea43d1125998600831e410f20859041c82d027d331ec90448826026d330b5d06b582dac3b6617b30bc58286c7e312c9985ae85bcc13e61db3043985e2c2c363f198b5c87ae414c60c630f7e8ac662d7a17dc998cc567412a5231984f9898627a330801062487dac19d616eb0b59876cc10e60cf3058587ecc4c330d310598832442d2230c8910cc200416ba0ab30fb585a6c61520c1b0ed985e2c3d7216b90b8c87c64130216d90bee4cfa6799230a891f4c7b2414e2098896f4c27d4195935e98624829242ea21fd10642834a42f2a0b290f644dba641d20a489374c29245ed20bd104fa832b4160e17070bcd8216c19b6163b1cc0883a63dd215e906944bda618020a4917348e6043dd215e910a4834a414761e3b0bcd8296c3c0e0c5b0fe68f9a63cea0b409734c300419b60adb0bcd8216c1736090705a08b1a63cea16510fe6491a61802362113d082d0260d30c010fe0830845f530c050b1a87fe24f531799063c4eea614c60c630b618d6a2475316b3067982cc25b5308310fc24d6a616ba1f9305118788c635317dd10d4c254c19d62ea98ed98266a6d530c490fb4823a43d912aa9848582c2c3e16) (ReplayFast.packedGroup 6 0x1de104864ce8e1586382291d1c7e4c148a2da384198348c12a617eb04d987a6a634716c50be24868e3fd60a1b0b5985ecc12160b6b1b5483572654716b31f6c48a8e69460d5d044e8dc8a69470b5d0f3582dac2d6617b30fb58286c624617dc9b91c312416ba1f931f6c85acc3fd631230bee833ac3b660b0b04cd8eb6262470a83056185e8a7c47089d1f6c4b88e149208530418821b42d621e3505fc82c5412f12c2384ef820c4115d242393f2828ea70470a8305314a08e3baa36a91d018318a7f870c010bae8acf45d9a372d05a0827b417361f9b062d8596c2f36085b052d8796c3d7609fb0f838231c2d8e1efb0b838261c3c7616070fe385a1c18f2087914668acc417321f990bac8580c18720b7d0f018240c7306214316a1c7ab42b5a08b10558835441a3e36e890a1c29246f062a4314418307c78860a5e9521c29242b3e1f3f1e21cc1c46dd2173106a8879443bf2084d0694832d41ad216ac9bc1c30b43d7e1ea3052e8a20c183e36e90b9882ac41aa238829cc1c29243d460a5d0b7b8c1c46dd217310558835443ca21df90426834a4196a0d690b568e20e3fda0a6c9441c214c76060d510b98822d46dd23a2d04c94ec0e1492085304268b18454060d530ba982654116636e9065a82d543cda0d690b3487bb24c0716b304054e80e7612090a9501cd7f4185a3dfd0ff28599c18ae0d1f17fe8a00e3d3a300392928800e1aba099d15e24bff63d460a5d0bb4833a415620cb7050e829b27bfb30710f718264a6bfb0a4904298e5f47dfa16671f3e87b9a7dfb08530f8f895f445fa0bd30b698e3f42e3d22fd85ae891f45efa17dd147e8e3f62d3a25ec947ec2abc187e0a4505618218a5efb21a90fc94ddf616ba1dd51b548218c18c60b0b059e876cc19d617dc92becd6f464f9397d85248214c18ae0ad71f3ec5b4c6dd225ed0b988217454fb1e5106944c9f63f2609531fde8766c7b8a36a8923ec7e4c70fb29250ff54a1f6187e1edf0436832b27f7b1f9304a987a6c136617eb179e85a74148a2f6d18de830fa6b7b085305e98788c165e16d298dec31243f2609530b4d87a6c2b3616b304d985ecc3cd60d4b0bf58292c1aba2f3d053c8af1410d21fa905824bcf610a60b2f069182f4c2da52b3d8600829242eba08530b0e83474163a171d056982f9c2bae0d0f064f82d7c3b7e082905a98c2743d7609bb0add876ec7b5a179b042d8296c3cb60cc305cd8576c2f761e7b067d82c1c3d0e175b053d8331c110e15c705a085d0414a21799045885cc43d5a1769045a820d43c6a1de905fc85edc12f2259d14b68b2741a7a21ed043e831f410da09ed04c98788417be0c71142e8a5743f86096d0b564a57610020b5d043185e8c13aa1f030bee87dac2dd616b304398202c3f66345d8b448262416420980942ec200416ba1feb060d85acc3b660ab30fb585cac130217dd06b087c0c11ea0b0c92cec5d743b861dcd1b36878843fb2084506018280c13261ee3049287bb43b4a1e08964ec7a8c14ba296d053687fb443d9309d860085d7418f2087914668acc42f321759061c8580c12061e030f5782d042fde0a450aca87e6c10b61ddb0b838261c2d5a0b3f04d68248c5fda0d510b1f8b1b410c61feb0b598212c1296282c97f6c5cc43bd21e090f764efb618020cdb0b6d85e6c14b60b9b0add8fb524bdb175d14b68bdb42c06087890f6c30042eba1fdd0fcc8850418f20b410add876ec7b5a0a51052d8796c10fa16db0ae385cc47edb08b50bc94bdb61802175d1b368a5b418f208790bcc8240c168216ad0fcd8216c2e0d296d8f51826ec7b5a085b0ba385f0a6cdb175d1598824f418f22d910bc3489b63fd60a2d04314b1b616ba0cc305618f6b418f2087914668acc42eb20c390f5782df42fde0a450aca8a8b27b5b0c010f5d826ec2b76179b042d8296c17360a7b0b6d82d0414a2179916aa4aab63f263cad0b598fbe2795b1eeb0ff5828b418c6398505c182f7c16fa20d49f96c7e4c5e5b20f904314dcb61802175d04298bb3416820b9b0bcd87aec118e16c7063c821e456620b990fcc8780c63e21d931d16c5d4c3dc52a2d8bee8d6a411d60ceb04d9876cc1a960c4b1416c29e42e09302d8fc98212c1296169b053c8254c3c46170495e6c7e4c3f1a1e4d045582aac2d6617b30ff58566c639b25d90431487363f1a16b304554bb3614920853052885e6418f209bb1fa68216c3c2a0b15053d82fe2719b15f905c24a33618f208790fec8acc27e9b0c010f5d856ec2f360a5b05cd828ec2db630349ea6c22d417252d4d85a08d53617360c5b04ad85e6c14b60d5b0b6387f1c148e224c9326cc58417da1f6b1ff883572449b175d04298c7c460e21613060985e4c609b093d1026c238c2da53f8d84008300418920a4905ae85d7410a6252506ae89a1413da169b0f4d8266c2b361d9b0b59826cc3b6617b30439833cc1016088b05458232c185616ab05d587fac3c3608f306a587b2c2b661dab06758292c3e1608630b368c58479921ec9066182cf43d860b290bee829e416fa0cfd0fbe8b4945f0a092105008348415a208a104cc895543c320b1505888230c5cea0d4f04c787d3c152e084f0f4788b94118a3965177a85e6c19b616c716ba88dd25deb0a49042987a8c14761f3b055d879ec3e8e0bc706948dba460e21e550b9882da42db61609052d824e4138e08451b4482e4a46eb0cdb063d8b5525aeb175d0afc85cc4116a36e90bc9878ec3cfa2cb0973ac3004149230a51f328a2d412820bb10bd8821c42c521e97051b8565c536a179b05ed87aec2f120879063c8345c17b20b990fcb82e5c2ec620450b328b4e2536b175d042987a1c2f0e0bc70676824f460e20c130fcc85b4c18f208e30edd85e4c716b1e5b0ae34a2d61802175d1b1a856d43b6a1f9f0faf8573c2b1a0bfb0ffd8301c2f360a5b06ad828ec2db60bbb1b74831e42bf217309b1ac30045faa17bf0b17820fc56623c81063c87aec2f360b9b051d8c0d6168236e9052885cc25fab0c01176a82f7c3b9e2b31063c885043d76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93d147dc7f6410f130fb85ec821e241f7175d0f5d8b0ac2f3616131a2a4edee3c06093c95bdc5d7414761e3b069d85e6c14b60d5b0b638211c104e2ff290bdc2d742fba0b830fb585acc3dd53a7b8fce834a254f7292b06ae85a743d3a099d04f68db2c7d0a31610f27833146f7609be97ddc5ccc2da537bb85f285afc157e0c010bae8214c61760a190f0c825dc13ee212b063c8304c3d7609bb0edd85e6c10b61e5b05e3829ec2b8e16d31838826542f2609d30bfc4c2ee14920b5d04298c0ec3c2a0b1504b38595c143e1ecf0f0f8854c6aa63acb1f1d82df42fba0b3d13654f8ee1802343b0ed0877d42b4208790f5d85e6c190e1e871bf14d0ee18022b3111ad8850476e5303b8600829242eba0853118d8cd6c2b6a1db50bda87d9c16ae1f9f0620830f42b1a0bfb0ffd8301c2f360a5b06ad828ec15761e8705e385b6c2bf60bbb1b7487db460e2087904898304c1a7216d304ca832d41b0a1e5510154cd6e3bce2d5a91adc31e46cb20bf896adc275c3d460a5d10a98d54c68b627f31d65822bc6dd2372d055885f6414da08791e2dc221c14b615ba9a2dc300416ba08531f8d8ea6c1b021799063c87aec3b76179b0f2d82f1c2b8e30710bc9887e42d661feb043182cf42fba0b7d1b368da6e11c60c130b694ea6e18920a490fc98254c3b3608730f8587b2416520d290600857445a993f1b86008b0ac63e20c79043c85e643b420b40918dc300416ba175d0ae78569c3d2e1dcf1aa68adac2ea2201b1615831e410f21da105a08296476f216b30ff58218c167a17dd05be88caa403709e304898584c159e349306008312416ba1f93044587fac10c60b3d0bee8254c11fa0cfd0f4d8266c2b361d9b1e82826cc3b6617b30439829cc1a961ecb0ad98292c3e160a790f6487c146d5608cf0ee882d0256d70c01062482d743f2627f31a558233c13c609130b0982b3c43f216b3044587fac10c60b3d0bee8254c11fa0cfd0f4d8266c3b3609b30ed9821cc14e61ecb0ad5856cc3e162b730f64858b4129a0b291b5582d042fb208790f5d85e6c2f761e7915484daae10020c0106c085d0447ca09810b7889814134134ab96158c7c418f20879060085d747d0a27f3046787f642fb20b41052c88cae127a3d2b8bc38834c2f3608b30b6382e4a52571e9d0b2e8c00a42570c010bae828642c3209f70b878223c2d1e17b905f28b0ae3d7632930edd490ae2db63d93052d87f6450b1202b86948ff2e6dd21e510b984df2e18020a490f28834a41476163b0f1d85e6c10b60a5b0f5d825ec18b60b410bec8e3342f7136cb8f6189b2e512608629d65c7e4c600609ed14928312414920b5d0fc9831cc11161feb04318330c167a17dd04a982df419fa1f7d0f4d8266c3b3609b30ed9821cc2d3a099d0b2e87b2c2b5615b30f8589fcc56e61ec904a68593416522d8b0bdf82e7c2b5e0d2916d987e6418f21ebb1ed685e6c3bea17d9050487d6c18c12d8b8400829244e160b2f0f57834a46dd23fc305048248413022f0b0bcd82f6c3d761f89063c821e4166e0d19041c829c42f82260504974bc2e190e1e6d14da49c2e2eba08530f518b6cc3f320c790f5d876ec1776179b0f2d8356c3cf61f4705e38571c180e31b3180587d4c11462aad0efa85f642b1a08450b3e8b522601730710bc98238c5da52ff3849e8c1c4472527f38fc985a743d3a2bc5149282d743f2616ab0ff58fa4c167a17dd04a9833f43d36159b04d985ecc1a9615ab05258adcc14f2162d0f82493ce2eba0cdb0b6d85e6c14b6178705e38271c7712093c9db9c294416812b739fc68d78a66e70c6d182c48dce6aa623089eb9cc58479921f4e9ab9c30042eba37c105c687634127a1e7505fa82d026ce7179b0f43499ce3b861f99063c8d9642ff122738b09824f278e715f5049e4b1ce799238b30fb5833ac2dd616b30ed9821cc19e60b0b0fd98c2ca776716d318388204c172523b384688dbe45e092db38bae824f46cda2b930bc34a6ce750a380498d9c292410a60915058a85e3c173e35531fe185f6410f222f905c24b2ce15061f030bee492ce10b609069c59cf3247d122ad89859cbe4c1a6120b39e648793a7e6725d305ae4bcce16ba0cd51b548242c1a16170b0b59826cc2f661feb06a58292c6efa0a7912b8484ce1802175d049e8d9b42f0e08470bcd8296c3d760c7b05fd8231c2d8e1fbb0fe3831e410f20979183882e6410c217930ac6876343b9a0bcd0f7182654100925d38af587fac10c60b3d04e14874e2d6615eb04e14bb4e2eba085306ae827b441a6093d0fcc831e43d761dbb0bcd8796c178e15c711a94834e10a61787042385e6c14b616c70fe388d4a66a709c3043148d4e60e23d538b698304c172535538b6d8f64c77da0a5b051c8a16242a7175d051d878ec44c6179b052d87aec108e0c79043c87e6447c1345385748c7e43fd616b305598242c55b22f939b7c82cc26f270d5112b249e4e1476226315c9c5e6c2fb2239091c9c584c17253d938bae8336c2db6179b052d85e1c2b763de3049e4fa4e16ba226d043187d3418461f3d0bee4ca4e2f361e5b05e38571c75e134938b59887e24927080113f182d7251271e9d123e4c24e16ba08650bf282f942dca15e50f5b8313c3dde0c6f1eec85ae43d720ad9064c85f7252270b5d147c8298c18c6169b0f4d8588c184616b304d985f742e360b1b065e87c4c2d261e650ff14c04e3d420ab89009c5f441a520b29064e4df8e3cda08ec93f1c248c3e0a0d2d0efe87a8419e93de38fcc831e25bc71fe304494d78e53f20c6292f1cd58c3fa2266304368ad8c2d6215e91db18f38c7cc61d8d1be087bd46cd93ce3860082fec2ff6179b042d82e6c2f760a7b05a085e645c4537638f1187e5411093b639eb18292256c70a4906a8879447ac7163f068f834a26ac70b3f0b8f830fc13be31639b7488c2242c70c6d0b584f98e6cc61fed04ef4d98e3fda26638f6f82f7c3c3e32639b748b38244c70c01051d878ec2f360a5b0f5d8316c7da930638fb4823a419d234010b59859cc1a56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20cf0b5c4b33e3d2a0d289a67c2d742fba23370fb58874c14c520cf840082d74153215bd129482602769f0a490be8825541a521e95065a4b53e13661deb04e14953e6a4208471dcb8296c3c7622269f27cccdc18912e4f925982b6a6c9f170d058687a84178209809927cb79c1001224f862483574409e09491bc383274179609b304354813e6b1e16b317c7c5a6c6f1f0c490fc98254c7db20833051985aa458e20c629ac7c2d746e1e1f929cc7cc63c531f16b314474c63e721e3b7890c7c200416ba16b50f5a833743c1a0b2b0b95826cc3b661deb060d8f59a491f3a590b708b83a511f0b5d0af587fac2e36213905314dc3e3b1615eb0ff58298c18c609c3041985af412a62ab919034e43e3f2608330fe98318c6f920a929707c20043cd63a590b598afda541f0c010bae8336c15b6179b042d82e6c2f761787053d82d0412f2093d05a8859643b862fa895fbc2d845c9133f79a908763247ef083306914f7de19e63b51164c4d7de67e20b4092fbc7eb41aa20cb094fbccc141a5531f784b2829943b5d3ef78b598762c2d7136f78bcd831ea4def0abb0f3d824e4108932f785ae85af43d723ed71a7bc5acc3b1524f785ae8c6a43f2528f78ed9833aa61ef1feb0b598b1844aee33769bbbc200416620d310f608af9a66ef1ebf1dbc48dde18da3d77842485ac46aef36470fed495de14661f929cbbc2ac43b1a31491b74485de16ba16791a3b85f743bfa16d9155b831243d92373704548859a68ef0801062482d743eba15bd04de87764112617010f5082a843d923bc10454832242fd92db786008d88415620cdb0b6d85e6c14b60a3b0fed8dade3f123c890bf882d02556f08010624857b41a1a176305e08260414ea09b10ed882d34781208250ecc4dcde10020981044c87d8c670d3337843487672466f080105ae87fac183616b30ed987dac2f1617dd0bf487ae25c6f0c4905ae82b0c14c61feb040d8306c143616b304d9876cc2f6608ab04e587aac2f161fcb0fc687ae417aa15bd064c8333419520c9496ebc22ec18f60d5905024e75e2f36085b051d85cec68513ed785ae87e4c3ed6169b04a98de1c4e4e17cb0b5e876cc2f161eb8926bc2d744ea23856946bc5acc2d3530d785ae87e4c58c233570bee82b0c14c627271c3e4cd5e3f261f6b067585acc3b661dcb04cd8de1c12a53157858c8855e2e2a1fc49f2bc5d7417b63c971a4385e6c177a0c870f4385e1c127a17f5122bc79b415d938578ec58772c2bd61feb0f5c82f5414c608f904e14ee5e18020a490bc38211c148e179b052d8356c17b61e3b04ad8865e10921f8905f887fc44d2f3d1706944ea5e2be20c3105b44ca5e18022a8905244f25e2eba0bdb061d85e6c1ab6178705e38771c60e20b931dc48784c12793b17842487e243fe22a171e8bc35c416812d1791738342a6a2f0a49066d85b6c2f360a5b051d87f6c7b320d289b0bc2b8c12792617865a826542da52a1786008292417e21ff106948c05c168124178631878b4161928178f6282e92602f0a3b069d8adec2f360d5b04ba8e51a77cf3027049e4af9e1942098099f3c312447cf1fa906984f79e2d660ab296f3c2d84680d35e78462821b460b235210bc18954417a232489773ca59c2e1936e784368790c60b13ae7840082f043b3132e786358767245cf09b305358767259cf1e3b052d8211c5b8e21529473c2004198209989073c7f14104a15c104cc4dd9e100216b90660832e256cf2b2706944cd9e2d661fab064e4f59e13860a6296b3c79e42f0935678695879ac3c1a296786a68357262cf0aa104c04859e13e20c889f33c318416812e678f7887a926ccf2b4904004999e4b4e1f69047487afc78cd22678b598242a78cf1f1f10334b19e3f6a09809a33cd71c6a412467842487e242ee230678ff882d0240cf2c610af387b5c6f4f0c490f648242c3e1616b3043987fac3b363f2c9ad3cb2cc16b925a78f5f8aa9a734f0d5d1da48282a634f0a8904c48599413e12ea78432857942eee3aa78b3885f12554f2c611e134ca9e2cca2ca69153cf5cc3dca1f6e9653c200418920b5d0ff48306415ee090f0f648765415e20aa49393cde1c799225f09593c244c14aa16090fd24f49e1802175d05a2831e410f21fd90bec8a352424f367305fd4f89e18ea0a0104f84d89e14760d289313c35ec19f61ec50ed24c89e2bce38269113cdd6414913c278f8f8d09a584f0a1d0aef4d09e2bce2bc71c13c797c3dae29869813c214c3b8e08271dd94bf1e15220b309be3caf1c530d27c786ad8291c6a412bc79ee387e4a678f0c6511e3c5c5417a93dc79e23879aa5b8f3ec10bae4d71e10a61787042385e6c14b616c70fe38c1c4498e16d29363c2e6c16813ac7860085d7467820c7906c08290c4aa2093c9263c304c2b2538c7992382b32518f2f4914c34c31e6aa220c79cb08a3327e8f0b270ef285a9a6e8f08770bf2821fa768f0bdb061d85e6c1ab60bc70ee38cdc26a8f2a4704244951e55b20d309ca3c2fec2d8e08270ac68c1c42eda0b929b23c296c2db5264786038356c17752a47929c82f6a648f28c9040d4891e3e3e09529e23c5acc16d6169b0bd98286c5e59284784048ac2412260bdb0bcd8da1a6f0f0c490fc982054182a0bd499c3c224c2fd9238785e385b4a7b0f175d0bc38791c127a15f506814a61e590e160f1c034861e3d360aa504d987b2a6d0f0c870f43879b419d92a8784898b0aa650f3c8704dd48a1e168a30fa9e43c216c11f52c878b078b41a690f0bdb061d85e6c1ab60bc70ee38c1c42b252f0792a88f7826e0f1f93048587c2c2d6608730ff58766c61f12d078f4e87e4c420e095313088ec242d3521078fc987dac19d616b30ed987fac133630f89903c20043d720cb90b908d01e2dc209809203cf7643d71380785818e6147ff620079f428f3227ff70b5d153d8588c184609a31001887ec3f2621a918b04b7ee18020a4905d885ec42f120d1698fdcc5842fd921fb90bd87cf476f216b30b558597446092afb8bae82f6c1076179b0f2d85e1c3b76) (ReplayFast.packedGroup 6 0x97105008770415ea090caa50c2a0cf14164a185ea828cc3b3978a186248e0146b4e1f6b0475833ac2dd63d190b59826cc3b6608730679857ac3fd60a6b058587ecc166229b30fd4831243d921e911daf8cd4aba430c4f0fc78d69a9a43168304418360c3fbe08e705fb85d5c535d69218418897da92430a9505cc85c92a24315ed174f584863d123f790bd487b22bc431e45195c8e27a9c4322271bff5d8862f5a56218b7a87632cc430c01301087adc196e09b71aa6831b49842179b05fd9f086171a1d8d3610c79d45c714c218bae85e1c178e307128808571c3cb6080705c6876342cea3c72b010d38042d7e7dc10bdf82e7c127e083f0fb7831b43bd23b972c8082f6c1076179b0f2d82e6c100e3572bee0c5d7410a669c10637835bc2f5e354d0ef49d004772e5a00b4e0c292410a648c1068e82c742c7e0bdf0ef485d748582179b05ed82fec45fe37c10fcd8256c10b60d5b04c38291cf18142c18bae82e6c3d0e1787117f820ec3cb608071be09e306127a16130afa87db291830a490429909043f9208d3068f8787c3bd2175d36a085e6c17360c870f438761c2f0e22ff0f36820ec3cb608072d208df0412796d418bae82f6c17f616c70fc488bfc3f36165b04ad8216c3cb60d5b04c382e1c2d0e0a470f3696904127a16750571856342eda1d92ad20c29742c2615f50fb6876342f5a0c5ca120d52042eb97c419d3d85b4ab8830a490bae8584c14720903061c87db415da1e690f045a1061802175d042987a8c13720859062c82d04127a080d0b09876343eda3d870bd682ccc2d456b81860085d74eb0265011838822cc178e20d30bcd87aec79fd7581860085d742d8e26ff0ae35e606106208b0acc0c5f943bca1f4ea4c0c300414920911058887a9c3f4e15a70fa282e64152a235aab40c5d74116a17351113828ec3c76179b052d87aec2d8e0847063c821e417263e1f0bc95d2063cfa093caa40dfc04116a2227051d878ec1a76179b052d8356c2d8e084710ff5fc06a80230711eff980042eba0bdb0b638dffc2f261e3b069d82b8c19c60a5b06ad8211c77cd7d01862d89a247bfd6d019838984029a0324df116f5d4062f2624231113594062f26211f28805e40612b60b40ac80c7e2410920bf10ff88ca5aa2033eff0bae5840610a60b930bc98304c19c616d2a700c2924145216291bbf59806772e354d3a009680617b60c3b1da385e6c1ab60bc70ee38c1c4b8030b930609930062c26304cba00cec5c1801540185e387f1c104e179b052d8356c17b60c5b069d8dffac003179b051d85e1c69fe37ff8600829243f1208490bb882dc471b13dff8bae82e6c12b6179b06ad85b1c148e21ff94cf85e4a7dff0b930bc98584c6c2d26ff8bcd8796c2f0e1dbb1e7f48bfe48ce0c009e7fc31e447e208789a7fc30ec1ab6259e9c7fc7d3c3f7e093f045f8331454222ce09bbfc7f5c172e0a3716fd82f6c1876179b06ad85e1c4b3d257f85ae82cf4117a0af898bfc200416ba17e9040c8240446a1267f844a85a4419f12a7f84008312416ba16810f40826c42b6217dd0b448980c3ed5207f8bdd879ec5acd2fbf85ed820ec2f361e5b05cd876ec4b3123bf8593828742c2d2dbf85ae85f741386177d04314a6fe122e0a1d061b486fe19b616db0bcd8296c173617870add8f49a657f21531aa98dba473012cbf979f832dc2f6e09370adb834dc136e355316704bcfe143a1f4f045f856bc2c5e17bf05cf824fc48562ce09a9fca3ec5b65253f842987aec2b76179b052d82f1c2bf63071130b498fe447e1feb10d185acc7c45223f8fc98298c18c60ac311778208c12a6169b04cd85acc3b661e1b0b8d833ac4dc12bdf862487e4c3f561e6b0ff58357418c60833064e8254c2c921e9b04cd826cc3b660a6b06758a44c3b3922df841f8207418ed2cdf9b7485ac269bf2c270edb4937e183a1fed0f5b4a37e183a1db6986fc2004189208910b948260411420a889dafc31243f2608330fd4876727abf080106248f17c3fd60c1b0b59876cc17e63ed9050585cac2c9208a9058682a242d4209f09e2fc31243f260c6314f7820cc12a6169b0f4d85acc13660d2b0fd5829ac482e0c9d0b24876727b3f170d055e8298a6b3f2e1f063c4967e2eba3b4714cfc338c15c63be690cfc2d9418ca2b1e974fc2d74631e16b30ff585c6c14c60c630b4982a4c197a0afd11774e27e631e398f1c8785acc539e30d6978fc7e4c2d36302d1d8fc7e5412a52b1f851b8f25c3f2d231f862487a4467ce1ec89a8fc31241552174d064e4a47e2d820980988fc24f4423f0ce310694f87e3cfa3b7a970fc31641872093c930fc200418923d1917f78c2a42d36099b0ecd85acc3b6608730679856cc3e16261897f7c200418921feb0b0d85acc10e60ab3048588c625bdf37a105864d7be3f2625ef9d948318a73df08e11afc4a7be16ba1f9305318318c674622ef041185bf412a628d71ab348bbe3f260833127b4b3be10020c490ff58586c2d66087305598242c13e62a6e9bb7c27d417a233209db7c2b0c4e512b6f9b338260266df38c7053148dbe16ba1f93133782b0c2fba095304118318c103609b30f558de3c1199266f85318c91c19992a6f8598896bc1a61226f85078bd24575d2c6f852482e345d420bfb0ffd879442f360a5b051d85b6c1a523baf8fe882ac2575f298705074cebe10020c491c598951c166225af97e387a44619129af85ae85e7c40c235d90bee4babe3f26095304e185a6c2d6615ea9957c298c3fd60a1b0b5985ecc3f96247d05ca82f543e2a3ed89f97c5d746a5e179b063d82fec140a0b8d0f4687ef42bea34089a97c5d74140e1787062687f3479b2090706838216c1ab617fb0b3d87a34140a15f512844b0be10a60bc70b138beea705f0b5d14e787ae42d7a34ce9fe7c5bd45f9f17ad0f464df3e2f36238693e7c8d643f253bcf841987e4a579f34f704854cf3e3fd60c1b0b59876cc1566178b0b9588b3a539f0b5d0ec587fac7d9f16b90f7e8318a6d9f0b5d1b548a08c12161efd1f7b48b3e640e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d5f0f8082b7413ba7b60ab24d6924e491664985ef85efc3c860d4ead24c577c3c9e1e4304df5c926113e748904f687c2411127849055f826fc12be16bf0f07981242bbd78498f488227416621ea90579826cc191560499aa6877bc2eba091316159b6243fba2b7b05248793c13ae1de70f37830e41a526b810b0487cd4e9e227e532805b6262eba1e4f04eb8779c3cde0a3f0b0788a1cd70272090b5787d143b261e230fe785b1c3d8e15c717f785e6c10b61e5b04318321c3d0e17870fa38591c100e0cc30f36824f4d082167506be5d22610020b5d2bf891c243fd20819068787c3c15ba09dd0547829dc11ee0bf70ff68244c585622873458835da8e130c4905ae87e4cb8e220d906ae82acc3e3a0aa90b4e820cc2d660cf30f7587fac12620c63043185d44167a0b83066182df4157e16bf04df8577c3fda56092004859daac131def04eb8257c3cde091339048779cc41172098bae82b8c623d620985248214c3b2616c70f6385e6c10b60a3b05e38289c1a5230710b69829543ba61e350b049f3c280130c010bae828642c320cf7154387ee2afe30801062482d743f26577106ae82aa41152089d041982cc419e60af30b79827cc2d6609b30ed9821cc17e6094b0b45877ac141609eb0b0d82a2418c6086304f882cf417060cfd0f8082804114209c30acc83214579172f1aeb8877b413c27f70a178c5cac2e197cf18524828ec3e760b6906945d3c614920a3b067d834a414aa1fa4ac78c7aec3b76179b0f2d82f1c2b8e307104c95fdc61892577106ae9edc415520b30abb8c2004b8e21f0122b05edc616ba0cf30f7985acc2f660b6b1dbc823742dba4e60aeb8c2d743f2678710b6e827743eba66711c9287e4c1aba08891492833cc3fd60b310b4887a445d5e4e7185ae8218c2efa0a62b338c31243f260aa91dbc8254c2d66099b0679876cc166215b3106c571c63cd60b6b0b5985ecc15661ef3106c9f042f0e31ebf05ae87e4cad620add1c9282d749f62247d31589044418c54fb1862482224c3625bb1055488ea476f15bb1a4d88318c3fd6081b060d8586c2d6609b30ed9821cc1566090b06358322c12e609f30ece88eccbc2149b185ae82cf448fa0862b0d8ccc143f260cf32f088254c125a76b1917387a6aad63160f127b59ac62c1e5f30a358c7aec1376179b042d835ec11f609c5249058ac618920d5d13e782aa476f21e9b0b59826cc19e60a6b0498824b43b3968b18f1185c14129616b30f7587fac17060c62af98decc4e6621ebf31985dcc6100209810ecc82a8411717b318f35982442d660ab3106c5ccc63bda09e13e8858cc616ba47d1106c87b842ec20ab30ad982ecc3f6616b30ed985ecc10e60cf305458592c11961dcb061585aac3fd61e1b0625832ac13361f4b0b7595f44872227cf043182cf418ea5431281887a44113a08cd134287e32a86316710f8a82f543f2609530bb182e542d8a0824a818c56647e661691044a899fc12620bd50f02859e2afa30bed18b08ba7a8fa30c49218882fb488a25ed1055987acc2b6616b304d9876cc19e6080b0ee585fcc14d6099b0598978442d221e910b94832a4ec221d9d197c8fccabda30c490fc99b644af220cf3057985bcc3de609f30b59826cc3b6617b3043982fcc1096094b05a585b2c2b961e2b0455826ac18d61f6b0b4d8322c2d160ccb051587aac3bd6091b04f587f2c2c363cc9372892d4419121f293ec882f5296a30801062482d743f260d092f489fa44158a175506548225412a608330fe987a7410c61f8d059e82e0c5b7e0cfd046685a947c4d6e5184008312416ba1f93045485aa4113a3b79064497a4417aa761105ca87e54186609f1043182804167a159915e48b6fa88a35b9136c895e44d0a30cf304f985acc10e60c6b0b4d8586cbf2328f9063193e463f2608330ece55e4618920b312c4885ca419115b918559856cc972316b30ed987facc723099b21c8c9f3c18c57d91851989a143b396d91862487e4c10160a0b0b59876cc12160c6b0b7985f2c16625e1106548dbe4c9417e91b94882f52bd230b5d0fc987c5417aa3b7905ca830cc2d8a0863041282cf42ec57291840087e4c3d5208910b4887a4414660981053c85e343b3a08a10b7896842b1230801059897844112208a104c05824610020c490f35835ac16d616b30ed985ecc15660a0b0f7982cc4bc2208910b948260411420c88a188da844fa230c4906ae8fde415520a0b0598876cc2de54511862487e4c13123f790f94826b4c94151118b32835943b5d4111859e8218afc2333190fc957846175a0d30b708c22e473b217c4bb08c200419120bd5045082e5413e15a11924982152d4231e6b05b585acc2f660ab30f799f04618920d3105988c37c155239a6aa08c2ea43ea2291f05445e046b1c24de10f35825ac1ad60b6b0b59826cc3b6617b30559878ac3ed61df3050585cac3de60d31059898f84b5420af71ad358f8610020c4904a49ed843e0230dea6f0c200418920d5d34f082524f6c21f013c505a78618921f93317082bdc3e920a531ad387dac11d616b304d9833cc3f560a6b0598832743b3a351f052694b86185a2666b170c31243d921fa90698833cc15e616f30b59826cc3b660bf332b05638612160d0b0b59826cc19e61fab0f3587fac14d60d310598835746a3e086304968ed7af6c30c490b24915841aba0aa90598833cc15e616f30b59826cc3b660bf30485995863c565c60a2b0c31243cd60d6b05b585acc3b6617b305f98282c3de60b310b948c69a9cc30c4906ae9fe842d660bf30485878aca8c20aa9059882bcc2de609b30ed9971863be60a2b050585cace34154618624891843f520d31057985bcc13661db30ef98282c2e565aa0bfd0c312419e61fab0ff5834c416621fa905548d47c48c2086304968b45ae74335a70fb5823ac19d616b304d9876cc2be6080b0615834ac3cd617f3049582c2c1aba71a1840083124b5421649044e822a47ef20a890b32827c4140216a1053a82432b5430801062487b242f52099d0f4482a241aca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d790b5f9ede29ef350993cf48767461ae505906355ede6149235210bc38211c2f360a5b066d878ec72ee5d798fe8834a2daf308e5392c535e6c4b20a48babcc30042eba1d8d05fd87fec100e0c070bcd8296c3cb60d5b051d82aec2f0e0bc70b6d8571c177636e91e938c1c41562087905c9876843c060d38b13cd10e410ca0935069a87f54e0f266b904f687fb4c43268793e5c90ae2d0f30b392ad49bf62e0f30a490fef85fdc3f3e0bdf067387d5c3c3e0bf7392c820fc17ca15e50b728313c18de1eef2964859c43e2a3dd9234c92c6413be1edf16708336c2f360a3b069485e743fa27cf10478832241016160b0b5985ecc3ed61f8b1e648c24acd73080105ae97ce417da42b90bf487fa4191e4ba93e5c50ae63d7e7258be5cc200416ba17e9060c824043e020a770f7285ddc2ce21f150be28332c13661e730605825ac88d15f398f5f9ace4f6714f39854782f9414ed57398bdf82f941a9d473994c38293af6731e4f05f2826fad6735139040082d742fd20c190547857942dca1777047b87c545d4e08cb066585acc13660bcb05ea82e5476f15139a9648f764d4720abf0b5f8227c13ae1de704df85b943bde469936ac834fad4730c010bae876d4143e1f5f0b6f857942dca086f0b7787c548d324b19254c510e6923216650f5f9ff62d0730c010bae8f52410f260398fcc85e645be17fd9bbec98864dfb3160f392c53f6613060cb8bbecd91642c1e72590b5f8257c113e0abf28ec52f662eba1ea304369d9a42dea0bfb060385e6c1ab60b9b058385e1c3e8e0bbb0f968f49c10f216030651547663c1e43593f6c50766530e093ebf6cc30041a7e09d70ef38793c2bbe09bf06628d534d7021e6f0f8a99d64d9b25cd906369f082f9b36c2105c657366530e0a3eb66cc5d7417f60807060385e6c3cb60d5b0aed8321c3d0e178705e38571c17761e6d18388f52410f25c413a4085e4aceb31f930f3585dac2d6608730b4d820aca6b30bd531acc2e5412a5435984eb8779c2bbe6d598b7a935661492175d042987a8c10da766905fd87fec2f360a5b051d8321c3d0e1f47302c85b6c1a5236e90f3685e743fa21f6d05588300c3c665698b92cc2fb48ed26da8b12cc2fec3ff6179b052d828ec2db60d291b748eebac8b3160f29648f764cd3246993bcc8577ae0b336e912fb541662d6629ceb02cc292414760b07069485e743fa20aacbbccc29243d460abf04af8275c2d7e1de704df834fc113e086d0b7a9d9a417f61ffb0bcd8296c14760b07064387a1c3e8e16db06948dba43cda179d0fe887db4155a0ab106098584cad331745065159a6617da5168a34cc801cbe320c630b119d8a295330c01052485d742b6a0bb50fb382d5c18be165f0ac6831b417f6179b3c4cc28ec160e0d29244cc7f44e133179d0456542663f265f190631820ccec515f1984008306c3b66178b0b5c8901c15b20cd9119b82a6413014b1985ae914642d661f6b308c8f324172a1e9d195c8e4245c6e0ad90bee514663f261dcb05ea828ccec514919a30c82afc113e7c18b08cc31ac3ed6169b0ece8f32451f20a1b187b8d1c2cc331e1f220c5186613da6219047287afca432160f28b454866ced27268b10cc577c84331fed04df5f0663f26416906299dda42c1e7fe90bb29efa28833083f0f778313c2fee1f9f067387d5c2fbe7de8a00cc244cdbd17fe9baf49efa2bfd356693b345bfa62eba08530ba187d0c2e7e086d162c5efa6137e1e4f04eb8779c3bde1e0f04af85afcfbd309131aa69b7a67a562c2b3c545d7a6a5923dd93cf4597a6984229490ec65e7a610020c490fc9828cc10665ce90b598202c15161d8b0ee587fac17aa0c630f9487c54112a3cc90b418322411d6773104d9828042fe609f0ae74c200418920bf30fb58f32418c60c1b050d876cc2f660a0b0bc587f2c2d720bd50f9483224154209f0a7b4c7e341199776985f682394ced3160f23b4c31243f267d6906ae8ba7c146616a918b08ef2417a97d698fc9879ac1ad60b6b0b59876cc2f661f6b044d8286c62c20a930be98318aa2d3098339649788282d35aa92fd482ce43d7e726904df5d9a610da5620ab34c2fec180e179b06ad82e6c2f0e0bbb3c545c9a617da08e536d48200412021f013c348ede42d6616730405911a62fc23f78bc34c79ac1ad616b30ed982fcc12e60a0b04f885f843d115fa9840082d74ab5243a904df82fb4db5217e90ff4829dc97530983065c8762cc75316b318c750ea611ca17650fa7576a661b20bfab6d4c7e4c11ca21a92be8556a616ba1f930eee8598c3cc6087f0ba782fb411ca0c930b8d8226c153616b30ed9821cc15660d6b0f058f7647ef15aa98b8987afc2d7e1e0f20549f2a43bce6ca8be54c3004fa52175cb654cd5343bde091316158f4ac13ae78a9860085d74198a3d493854c21e418720839146a502a6c2526b290aef8779cf65217652f1487c5c885208f6bd94c763c152e4428b594dcca42c1e5e28b994c5d941aca158eb194c28ec19f62b66be94c56d43b6a1f9f0b778563412260bfb19498201af253169b04cd85acc3b6608cb0ba58c68ac25315f7042785d94bc5356c90f079f0a29c53174505c25d8a63f2609530b4d8266c2d661db30ff5833ac799229cf05318cbdc49ed7c298aef879bc12be1de704eb85afc3bde4429848982924f7921d9336809c82415c617c70fe3857d456f6085b052d834a4130e0a870b048915af7930a49042985b1c138e179b052d828ec15760cfb064387a1c178e7ac90afd834a43cda3071063487e741ad21609159382bb42da615f50efa85a543c721745065a55b262ce21f1522648793af5930a49051d8da1c2c120d28b964cf764a5930ab30ad987ecc2d661db3043987fac133616eb1e6490e4289931f9304a985a6c133616b30ed98762c11961dcb0f0d856cc2e960bd51eec85b14dc220825064c85d8ab6930c89045282f5296931f933358821943eaa0ad5047285d942cca0d6539788314c17a656490ef682784a2921f0305419e042a293080105ae95dc41aba) (ReplayFast.packedGroup 6 0x9530fc955d5610020b5d29aa85fa43fd20af7048796994157153558fc99795458c2415505298767c3eca69e4baaac28ec2f360bdb0bc4515563cd61feb25f25655612160b0b0b59876cc3fd60ceb35f250556cd4a1f6504df57956f1ca4655043285f9458c262552a725195613ae4c55060e8b184c4aa54e50bb28a37ac4ab1f930529822dc2eca69e4b62ac570c3ba54c55bcca961542c3a0b0f054f85d7cdc2958558f8f9539412ca0a65055f830042eba1ea322ca835042c32091904fb8223c107a0a3d0fbb833dc9d2a0913040485e9419f60afb0bcd8216c128e16c70be38350cda014595844f97852f32b2c613f4a98654bc2a1ef7374a878dac32b1fe5374a832dafd2b0c9f0bdb9ba562eca54e4a74ac292410a674950b0e83474163a170f064f856fca9ca0a650bf78244c10120ced0f439a454130d7495860085d74d62a1619048c82a9c3dee09f705879539414ca0cf70489820242f4a0cfb057d85e6c10b60bdb0b1d8889c3f116b1585248214cdc2a1fe5048a83454153e1e9f2a728299419de091304049159419f60afb348ac5e6c10b60bdb0b6387e1c6a423d4d0fc45785612be6e15a3728b1843e3e54e504b282994e42a16bf0ef3995943cdd7215a7f28306c3b66172b144985a74c0ca0b0d0bba85afc3bce601518fb8244c10121de90b768abc43d0d60158ef7834fc3bd25fe5848982024b9494fe58fc98318cb7ca0ceb0ed9820cc66b15be58aef9af96e7ca4be59e2f83572e7cb1e6b146b93392c7cb79e521208d4842f0e08470bcd8296c17b61e3b22f2c889cf44979e584ad89f1cfa0169e585ae8de1c3b9617cb0fe585acc3b6617b30fb58fb5c2f160a1b1f6785f728dcb2c612e72822dc2eca37870ee585f2c2d661db3055991292b9cb54e50bb2876da99cb0b5d25d29b992a9cb1f933b1492a947db178e58624825241a9266a5043285d9412ca0a6504eb8a37cb6ca1db6a7b2c5e1c178e352119b859d962b261d9304598d19ab6cb0abf29b25ad96116a222712118564aa6cb0b5d0f078227c12be16bf0f378779ccaca59650aef595964a9e4240a2b2c244c10120ba4acb2d39943cd60b6b25d2945962d6617b30fb585a6c14366e659af785f729ccb0b5d06ae8f17c48fa42650fae96e92b4cb1d8b0bc585acc3b66169b060d90e4284cb5ea504118318c10360c1b10d1826cc3b66089d051585e2c2e56169d37d28257cc0cb0abf0ef78577c3bd22846b7d2c200416ba170d0586829d43bfa0bc1055c56e96974a6da506ae52e9616ba0d6b05b5876cc2f66172b050d8f67adb4b080105ae87a7478be1feb060d85acc3b661e2b0bc585cac2e1a0b0d0ade8c04c15e95ea585ae88bbc2fba0c631d8487daacd4b1f931d2c835745f1e76292552c5acc10662360a952c28ec178e7c411b435f296444e3b96ae52cf95cb2016ca58bc585cac3d7216b91b2782002894b0801050585e2c13121e890f5c85ae42b823166a052c312410163598af92c2ca496920b29313c5dc962f260b9306098813456f57b25859492d22b64b3b971ef05ac96772e2dc6a592c2f6c77a27d24a992cee5c6a9a74013e92c5d7417b6083b061d8ed1c2f361e5b06ad82f1c3b761dc718389c49618f208791f0f82e4a824b0c0111f885d72bc4b1e2d0f065b89610da3f98a712c5c8413017625840087c8415e96625840082b0414e97a259b5b83002b44b39ef04005a8963fda7d0135c05c8963d7615bb0bcd8296c147616db19315b096196a0a130b4a85b4aa84b1fed043685bd46a9a76692b349d5e2904b086906245c09672e20800a812c20043d12170d0b508b19abf8b1787042393f162f360a5b066d878ec64c547c5b13c82c0c3d7e4bc4b5e2c31b4c7894bc58aef8583ca38953c58bb2832e2c78b0c0106628f7842f0e0847052385e6c14b60d5b066d878ec12b636e924e2c5ac44d4276f8a8e2db5e4c4324c450bb299924818a50c52462831b4f58a1e430f275eb162d1e16df0fdf82e7c87520cc504218590c7bc255f90bc38211c3cea179b052d9781419b61e3b1b7489a82918b6245043697d12a18b0a970f21828da818b1e170f2187a9abe8b0a492aa285a3c2dbe1fbf05cf90ea4198a3de10bc38211c148e179b052d8356c19b61e3b04ad834a46dd26444aaa2c29242eba1e430bc18310c2f1e0b4f0b3b8213c127a17870fc38211c148e179b042d8296c1ab60cdb0b83878ec2c0e095b06948dba487096245b6228790c149e28c70b275b116e88a093ea622d2e14137d7445845f8bd2483b1644585589da143fa2162f045f8be6483b170458bae9a814abf21ffd0b7a877d4cc0a1dbd1f97878d446124785866d8b9a42f360a07062652e163c86178306219aa143c9d438584268293c113a458517a48593c10da16f5244c51616e30a1e8f3b42821b48e72164eb8c2cff042f221ec30ff58cdbc2d6608ab168387e32ed0b0c01046285ac415620a510ae882d02d50b52c91eec8e96465725a0526428275c157e1de72382532161492175d042987854162a09f7050f87a7c3d9e0d1f049e823141aa217870bcd831ec17f20805068c8330c46514705860085d74f40a0c6d3602856d43b6a0c010bae82ed42b9e0d513f028597c820a179b0f0387f3419860a630ff597c642d6679e9197350416f1320a48bf02c7a74ec515e05860082d0412b60d5b0523998162eba16bf049e5e81618be6c04ad02cb41c9ef16a05863687a3417f61ffb0bcd8296c147616db18b15b016e1f246f92b7c831b4bff2174504628233c2f9e0923234c8318c3fd616b3187b973a2bff30c01052485d742d7e093d0bc38211c148e55f90bcd8296c1ab61f0d0f3a8336c17f61e3b04ad8e5dc45420b40aafcc30042f0e0847052385e6c14b60d5b066d82fec3c76095b0f468dba43bea16b13b7cc5944168156f9851f8a61c9ef146f9860085d74143216190f0c8283c12ee46990462833dc2dca48f90bcd8336c18f678f911378203af1f30d511184878d417f148f9b19482922e1f3086d0b7a8783cbef27f79846287f3abef3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x776d8b9c8338410a216f8a3b6daf143dca5b6d843c9049418f14b6d85cd93f1418b5536d860085d746dd215e9051d878ec12764d790bcd8296c3cb60cdb063d8316c10f608b105e88b88c168216590f3a824f43dea098cbb36d2dd459c236e90af4878ec9af20a5b062d8d5cae4db1ec90bca82f52c4db1ffb1b238b382f8db1fa30ff59d2b418354c6dab4094c92e8db08311fe5551b619b635532236c5e6c2f0e2dc6ac36dc0947ef1686d84608309290db0b5d0fc985f7419d61db304cd91da412a56fad8624833cc47cd77ad856f87a0c2f3d67ad847387a0c2c2d7bad86008292410a61ea3052e8d54c9c5a22871b7487aec137615bb0bcd8216c14b60b9b06bd833ec4c4e0a7b0afd8789c3d8a15a5329685cc42b4217d105a0834a42f321e950502832d42c661ed306595cab641ce0800a956c3124113a6caca156c31242f8a08a93656c93dc2b3a1ec8ba56c5acc3b660ab32256cf764894978ad9bc39cb343b963de719275c2b62c863de1042185e1cfe5b37b10bcd8af82de5b0c010bae82f1c45aa1fc6b396c5d7410a61ea3049e9d4b41802175d052887944ca5a0b413a7887744180628d0ba96c28143da617c2b296c300414920a510f2882d0418120d28b896c214cb1e20ce30b6985954196a1e250ed2538b61802175d051d878ec2f360a5b0f5d8316c108e70a9063c548b62eba0c79043c8966418b20c391a98530b63d7658f10bcd941d2c85b43cd065f960b2f05b34df063b560b6e05a2e9f0472876dae05b42190aef91554b2aa16b30fb59af9418360a1b10d1876cc2f660a0b05b5876dc979b6acd0b328f57aa79b08e5054958f3611ca1692a1e6c2424197e4dcd36e6c20742bbd4dcd85ae87e4c8aaa28df0b5987dac2d366be5040d8306c13661db3048d85cac1136170d04df9448416ca09530fe987c4c3d7a1f62b566d848418914acd859c9cb36aeaa09ed0f8f8583c197e7475055f8783ca9ca08650fb285d9412ca0a6538c682934eb1a1db7044f826fc3bde1de727a65bd3619860804a7a6d393413ae095f0f3792534116a08351113828ec2c76179b042d8251c2d8e0afb0bae87a8c101209130fd29ad941726080305718350a929b08090489834fc2d7e3e5705c482dc4f96a50b4a726c275c1802175d36c696e34df1a1db50bda8337c149208090489956343d0e09870ac385e6c10b60d5b05ed85b1c2c7617c70b7d82e2460e20b710ac9834a4124a0a5522b25be3612266f0d2446879b4190e179b05ed8ac22b71b08b5041a8889c1476163b0bcd8216c2d8e0afb22c65b63610de0b6f3b865d6365e925a0caac6c202412260aeca2c6c2024122645653aaa824942b25718d86249ca3455521ec90edb8227c3bce09d70ef4826fc12be1e6f0ef7826741a7e16bf2ff25ca361892408d0f648242c1a161f0b0b59826cc10e61feb05358766cbf21788db490974d43f09688d92ec87e4a911b08090b7a82bb4916a1e86a046c76a4fa197f0d9184831b496e96f0d845f85cfcee1b65650b37876bc122616f5040490ed4d4194b0d867d82bec2f36085b0b639ced2fa1b099d2686876dada1b085b056d5343613ae1de7044f8257c3f9e08c50ef4834fcfc1a09ef0537878fcbfca093ebf06c7eb487ea2ce11b1085b6c6a2e0a5b0ed787f6cf4495a0d86168a61ad41b175d1dcb8d4846a9a740105ed820ec18763b470bcd8796c1ab60bc704038771c60e2158d05c9859f444e5500d8ef485f946bcd400d8ace9d8a2ffeb0ab12ffac336c2db6179b052d85e1c3ff633f6a3fad35e4f6f21d8cadfac5d7410a61743046189de2a7eb0c011d408292287eb0a3b3afa85e6c14a20cdb0b585d7d618020a3b0f1d85e6c14b60cdb062d82ac417a20b40a8fac785c17da1726a0fac34a43ca216b0af7ac300417361e8705a087fc415d966f586b88c19a8deb4f65069287dc2b5eb0c6d2fba5abd6147e0d51063688c2419b616db0bcd8296c17361787327a87fec6ae564f5860085d74e08a16750f3a824f4168217fd0ff8916d281eb1db705f6826fabeeb4b7511848dba414761e3b0bcd8296cf6eb0bfb062d8211cdae94b75866d85b6c2f360a5b05cd85e1c3ff66d759a908d5ca9aeb16b9064c822646b1165758fc996ad444321eb90b5987c643fd629cf06318ff04b4e97e75841882ac419b616db0bcd8296c2f0e1ffb1a909d9a2b4eb24f706198935a94eb4c0105c95c9d63b5e1f190b8c8d62284eb0b192d5a87ae2b8eb083106585b1d6118a1e5105fc5d1d61892164905949b4d410ca1f650bb28259414ca51b4a83ac5d7410a6178705e3824f42dc616d2a7dac28ec3c760d3b0bcd8296c1ab616c704238209cc76973b58fc385f1cc76b3521368050ed6106a22270b1d878ec10b60a5b057d82dec502d45b58bae8321c3d0e17870f368f1cc15d951b5855f8783c13ae1db7044f826fcf96a16bf0ef39ead43bdd46b5845587e32f56b0913285a56ad63b16178b0b59876cc3ed6169b060d8c2a2f96b1de704df8257c2d7e1e6f0ef78338c122608090ef4982d4916b179b05ed96402a16b08093f9a582d6149252a504295fcd6690e6b650fc45bcd618f60a7b0bcd8216c14760adb382c5ecd616ba09c30bee8ed442bd573358aef8257c2d7e09bf31f2879baba6b3f11066d5b4d67bee5435048487e4cec5208330fe9828cc18c61feb040d8306c143616b304d9876cc2f660ab30fb5888642d16091b0bc585cac2f56089b0fe587ae42d720bd50f8a82d74f3aa51d519e785fb2a86b4f550ed9856cc3fe60a0b0f458562c2f160acb0b1585cac2f560ceb068d8226c3d7216b91bbb9db5414c61feb050d85acc2f66169b110c87f2c16ba1f9304a987f4c14660bd50f8a9a754f3ab089304de87d8ad3ab51d519e791f142fd951d585ae85f7475ce1dfd056c83434f3d217ecbb6ac200418920b5d0b5e85f742bfa29cf0f7e823642db20ad90b598318c1302090b0425822ac2d362219040d87b04178209b30f55877ac81aa16a910bb503563f26095304e187a749ed14f55860d98e42eeab) (ReplayFast.packedGroup 6 0x522d271687aec2b7636e90bcd8296c19f60bc70afd8c1c4d84a712cbce1c300416ba175d360e85f7416fa0cfd25c19210c2d7e44c3050c82a9c112e09f70b87859dc141e3d490662821b43d7615bb0bcd8296c147616db1b748b424156235e905bb5130e18020a49332195d0c2f620871051b85b5c3f2e1fed048985bd4ecd22127057655d0e9a86178f04278353c3e9e158f0ec78593c3fda09133b349c824100e38b533b25350e198a6943050f82e7c19de171f0ff697fa2d2877e430b6f87fbc117e5669210c9d9a2fc874e430faf9b90e3fda7ca8a721dfb74897a6a250b375990e18020a490b20824441a221e29049487a9c3c2e09e706338331410da1fed1279822c2a887080106249f044bc220b312a0887b2290871f9f0bef85fdc3c3e1f5705ef8339cba42083f063787bbc198a09132916930b417a62524a5c1c3124133a5383af9287b22c70778ed2ece95574f97a15df354182fa413ee1df70b878223cfcba58bd0b3b9d6f43cd60d6b0b59876cc3ed60a0b31fe87a242d1e6fbd0ff682f943c864008b541dc00c16060c630622829143c8a094523818329c3e2e16f70afb8343c3e1e6abd06bb8f7843c861787042382a3c2f360a5b066d878ec6dd22d09060791574eb794703a4819ac0ceb7a58bcb581c2ad42ece0d57060f82d7c11be1f8f0b979af147bc2085f0bc38211c5006179b052d92f7414bd4903840082d743cd60d6b0b59876cc3ee608ab04d58282c3d1271bd2a0182ad43d6a09b50bb38355c183e0b5f046f87e3c2e5e0d2d1ef091f7414bd54038400962f45006178d069685a84133a62dcb801d97f43cbe7ffcb001c791413060c62bffedaff4eb7a160f2c5e53ff63f260d0b168b826cc3fa60a330f6585a92d7fb1e6b0b5987dac2c1e63fd85ae8c584a4ba17a30b4989494197a15e30bee597f614920853227e824541a2a09670b2b85bdc183e0a1f0f4f82e7cfcba58bd0bc79d6f417ca0d6b0ed98282c3d1208f137de833bc12260ba5067d82bec2f36085b0f5d87e6c3f0e78a8a27edb6f416720cc50f2f9c3f291fb086d20de5c3f610020b5d213e87fa410320ca70f8b857dc1a1e1f0f056e82774151e4f3929be9d6f4897a0c0ea9bec29243cd60d6b0b59876cc1216094b0b658282c13d61e8905c1823c418c60a450b22835dc3cee242b10a98831c6dd21ebb11b98b4242f361ff70607833ec6006771d05e982ca45ea2253ea13ed62f4eb7a1e6b06b585acc3b660ab304858282c13121e89310c82afc12be09bf05f285afc3bce09d73bde5bef615e216f1316e5def66a9a6b81200c82004a77a0cf10578826043ce21daea9dec3124c5ba1ec90b78859c43b5d6dbdb55e986f43c9d75bd8f4e8ede42d66080b356687c2c10e61d9b13425c6f6100208a1218e586f63cbe7e5ca0dec30042dea1fed3b3497fd48fea0bfb0af485e6c6ede5c5d0b585aaf610020b5d0bf487fa414ee1e45045c5f2f63b16178b0fc585acc3b6617b304859bfb2897b0be5066295092b17b0c010bae9f974a87a5b3d050c858642cee168f050782f943c861fed06629d9a44c8e0bb8ad9ec2d742eba443d04b38595c143e1e9f0bc782e7c2e3e0be50f2187fb4198a086d3b3482fec100e0c072b3485e6c3cb60d5b05cd82aec2f0e15c705dd9a0e418f208791e9387b3c165e16451dd48218c167a217b05be834e4127a376f0f3e8fdb2a87b0b5d3c6e87e4a887b583d06628793ab07b095f3f6e8275c3c9e63dd0581903143c860c630fdf822fc148a3de10ad791f762f0e08470bcd8296c97bb0cdb0f1d8dba45a1163dd860082924d3ba091106888305c3c2e09e7043687fb42dea5ff504585a776c3ba1fbf0ff685a74dfd161dd84df82f94c7397edd85248214c1a3a171d0ff382f5c2b7e1f53059f8353cae7266490bdf87fb497b162dd8400831243cd60d6b0b59876cc1566090b050588fa4130178ddbbae879ac2d661f6b0b4d8c584a4ba17a30b49832f4debb17dd0af18254aeebb0c4923ae85924d8b9475d8fc990d74d59a080b0b5987dac76f21fd3292e50d763f260b0b168b876cc3fa60ceb292e555762e3622673bf6515763f261e6b06b585acc3b66169b044d8254c3fa60a92bf2ec7914c4ba3a590fb5833ac2d661db3040582c2cd5995a5d85cd85b6c16820c510b585497662c20a92b12ec2ce43c8a3cc939665717618a226c6b62ecca8c81494c5da82e827dc143e178f05cf87b3c165e171f05f2820c46365505d860085d743c1e679d0ada876d43f3e0c5f35028573acf3b7b3923cec26fc3c9e639d04ef87b7c3b9e1fad195f58e76a84a0d3ea1cec5f7c84326fe8aecec2004fe3a090b068582c2c3e1616b304d9876cc10e6080b0615834ac3cd640a50bf987b2c125615b30ecd826243d125d1d06ae90a74d83a170d0586877042d420980a14ec200416ba1f930ff48306412021f01056e827744d0a0af50486829d4578a0a330fe985a9413e17f1db00e974742c1e551ca78ec791489d9771d862487b24654e482505d4823dc150a0d7704898315417b21fa4a18ec3124175216d0ae8ec200416ba16b50f5a82432aa3b0b5d360e85c34161a0c630bd185914157a6e1d06ae9ab341a9a2d4f06055b87610021e6b04b5835ac2d6609b30ed982acc14560a0b04c4940943b820a74a10edb074161a1e2d3a0e5b07615061f0339d05d07616ba1f93058685bf410660d2305f585acc10161e6b3566580762e561f2b0ed985eccdfdb0d6b0b059ab32efdb089b054d876cc10e60d6b0f059ab32d7db3d213b3452fb6180221bf10a98831c3d7609bb0add85e6c10b60a5b05cd85d6c2e7608872f7682d043ba217d90b988ff2c526215f9154857bb62f3231d0b776c76a43d914eed840087d0415820cccb376c78ec42a60a5b04238f782d5db324f327652bb65f7e522d271687aec52c237febe76c7aec18b608471ef08f49ae9db0ac50552553b62e8a5c74b276c76b489db0d8325665e3b63fd60c1b050d85acc3b6617b304858282c16d66accafb6dc094d5996f6d86c18c93cd949)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b05318edbc18c5580b96739a02ed64a4b250fc48212418020a4905f887fc46a9a2696a7f9c5d7410a608c30f1f85cfc135e0d511670820c419b66f350bcd820143cf617d52dfa5b7ce18020a490b588d88419b60b410bcd835c46c4d69f39aa69d00293e7688d06315c7ce118a5f74a8f9c79ac16d616b30bd985a6c143628f8a779c5b6c5a421e8cab79c7d945d3d66f38bb4857546d52090b058587c2c2d661db304398762c3fd615b306758766c92e60b0306318298c51f230a90fe19a234a6e60a4f0f1f830fc195e42730ba2820c4649e1edf16848336c2f360a070583821342dea287ca9b9df5cc3c9e6c730aef5f5ce18da16bf32b987f3c118a5f7504df595ce2e2669730fe75e5ce2dea626d0f465a5ce118a6af4a4b9d31cc3c9e3cc906318298c6152688d21398c93cece70a3f060085abc2bbe0d3f0fe785d1418da2c6f1bb792db47cd1427385ae87ae46d9e2b18b639cc93c705d4c7390598a3e2e8e70b0b2a39ca3dc799164738bcd8796c2b8e4f64ac39c762c119615eb0ff585c6cc00627cf1de78266c3b6615b32dd98270c49ee0b19056c832e2b767080105ae82d8c2d7a08931b33832e413020ca534365b6ce17e253f4a6d9c2fec3ff64d790bcd8296cb4b979b38ad9833acc96569b38ef2877a4dc4971b385b18ecc2a3671703064187a7449ed7eb3848582c2c3e1616b30ed9821cc3fd60ceb0ecd8c58451f16ab38f27833143c1e09d704af828fc1a7e5fc506369d9b299672dd91e645d2ce15661f6b3259cf324ca6544b398b085c0c19060ceb127b876cc161667e2b059c257c113e7b9314019dccc137d4f338ef69104aee6744bd069f55cce3f2667e304a985a6c2d661feb06318298c6b520ac330919ee4afa670bed2e99c23945d3d6d33afe28b71a9a67653306275d4cec26655338f27994ce7bb272cca299c7e4c156615b30b59876cc3fd6099b3b09584ce1492175d059c833143c861643042199924a18a40c50b1785a3c173e1fbf0b6f824f4d78a178704238291cc48a179b052d8356c10da0cdb0f1d8256c6dd2644520fa5c0ce3f267bd33ae982c0c77521feb0b5985a6c12a61e230b2e9438ce8c57bd38ef69104ca2262aa91dd487fac183616b30ed982acc14164dd3b81292f32eba7165d2dc99cc4cc2467b933769823944c7e098306419344c6b5217553cc99d18adda70801062482d743f26169d1f6c85accc43216ab0ff58a00c10c63ba927388af343c4635a915e28254c3e7a16830bca85ea43d36099b066690e74df2609b30ed982e443bce1ecb058d856cc19d609810bf19114ce6a6086511e39564ae6a766190f278275c10020c4905ae87e4c7db216b3310c826fc2be6080b046585aac3fd608631dd4939c43c4635a915e28254c3e7a173d045e85e542f521e9b04cd8333413661db305c887b2c163615b30ba5826042fc6445304af83314b0a544538b3287b64134958538b629014ca0a60d6510ab5414e12e27f930b445014e13ee4008bfc9c227cfbd24122b7c9c5c3c3ebe0d4f05ef83314fdb947938ff69d9a2f72733671f6c56e4e18921f930b618d6a4e8c679930bca87e5412a61d9b043987c2ca7055593915385b9417ca1d8ebcc9dc24ca3262aa9063199f8c48f95193840082d74e52667e30f4e8342c161609b30ed9823cc1a960ceb0bee833f491260c84b949c200416ba1f9304a9893dc3d361d9b067e826cc10e608f306a587c2c190a4b832449c34843da17093862482d743f2616491f6c85acc3fd63ba90fd48567412a624f70f4d833f413660d4b06425cc4e3f261dcb0fe585acc2f66169b050d8c7329a270c4939369e04c555165138fc98242c3e1616b3043987fac3b367612a889c7e4c3cd60b6b0b5985ecc2d360a1b3b09db78c12a5561385358f93acc270c0105cd87d6c7ccd5a1385138774c2da54a138f35835ac16d616b30ed985ecc15660a0b0f7988364a8855413851f9d8841a7d4413bdf19b072f027090b058585acc3b66164b0ee587fac19d60bd52be88218c9ce2090512bf885eacfc70c490ace94e0af7c735a71f449c092d7c70865067287b9411ee1777195387c54754d5de38fca85c12dbc70a450f118318aebc70c7b053d85e6c10b60b9b0bc3826ecd07149e396738dba2e3c737b105dc5478e3fa61d9cb0f1c57ac3fd6171b1c9c85e8addc70c4905ae87e4c15661eb30ad985acc13661db30695879ac2bd61feb049582c2c13360d5d0bd18254c2b3a1e9d0f648227413861f5d055e9d8943c1950e38bae8318c3fd60c1b10d185acc3b660ab30b958a24c7c462f8f0bb282394b8c65e6320b187e0c14864963381282fa4194e1f170b7b857dc1a1e1f0f06079098c3fed4963840082d742d6a1eb50f065058e151e0adf38125798ecc9253a30bae8790c3f060a430bef87d5c3f3e17f70f0f8339c13be1edf2131c24f4198a5fc4ae31c29dc3f1e3dd90f275d18ec706086504ea87d542eca08e506b285994dc460d5d28d182c0c18c61feb060d8a24c2d661db30f1585caccb4666491f118793cab4653a3841f85a3c173e0a370f0b87efc2dbe6bc5049f5568e3c8615deb2d1c200416ba0b0d2e8e9788c3e0209dd057a5468e2d7e5ea30f275068e2dea17ad32f457a8ed5460be904fb877dc2e1e168f2f1185fdc3fda4008b551c779c113e0cc52b919bc8c13ae4ca305ef9a28c107d4ca3a2519a28c151e0adf2f115128e1a1e0b5f2f1182f7ad14715df20518797c2c1e6c1d32165028e6a9a7de935c094442de470ab50afb9788c3f3d5723860698c8cd6461f5f372185b7ad64709bf055f9048c3fda7de8b191c3004149209410bd887ec42c520a370fcb82e5c2eba1fed048992c3458563d2b1acf85e92c2477e2306245048ed44a5110bf11c5924be495e23b60e8f57adc470b5d0f35835ac16d616b30ed985ecc1216094b0fb585cac13d60a1b06318218c16060b3d321187b74ba3a0b82b211c200416ba79c305f487fa410320ca70f8b85bdc2bee0d0f0f87829dc151e08f70bbb85c141aee0c5505ec82d1410a6) (ReplayFast.packedGroup 6 0x1e0f055f8577c113e40f505f28790c12be5cd90ef38d53480770c0106628275c18da6cd93ef49f364eaf167db85269d6328fb76f9325ed5ef6e149216b13b428a9f297b716bf0f079f76c3c2e0b9f24ed5f76e17ca75db352d8790ccbb575db8ef39176ccbb71e1f38ed5176e12be089f04eb83314c73949db84df9c76eab46095f04eb9dccc2bbd7edb8559856cc2d661db33d855db6e2f0e0bbb336dc30042eba0879301c831e2d5b70ab30ad987ecc2d661db3043987fac133616eb266dc298cd4160c62aa6dc772c4f321fcaa26dc7e4ceab60a4d31059d6341aba7d33044e85a74f4160c631fe08a7bc1066095304cd876cc2b665533059c9be4c86b609d70ef39756a86b7439d309985f7abab715df3a998783cc165755bae999226c5f322aa906ae881e4a936749b0b5f9e26cdad60b3904eb8331494b66649352d9716c3c860b9f0b4785b7c9b356a5ba0628339a94b71de737c99716c98b609f7050f9be6ab8b71f9f0bfb9be6a98b70c010bae8783cdf3615b50eda8317c2cbe1fad04c687fec9af20a5b0af4825446ea16f9bb7c99366c2e3e0b9f0f0f82f943c86479305fd8301c2f360d5b05cd85e1c17763d273ae982cba9b37619b041f87b7c13be0be52fe28b71c96da72251e939c0cc115d619b8fc99b26c127e08bf35e292db4bf8a722533f191db43ede0d650b8a8be3c12a616b30f4d8772c1366561305ea5b26e3c86621935595d26e41b2261eaa4ddc09478be7e6b20d55e26e1892099d327587b2291377feb3b8d93c6c9ad61ea70f4782a5c2cee55eaa78dc33148635771b860085d742b6a1db505da87d9c16ae0a1f0faf8317cd83615cea18dc7f3c1802175d370d828642c321e19040785fdc2d1e613305f2835443f72235b0add878d414b616db11845b86e13ae561aa70dc90acf301761ba5e5834daac370c010bae9006c2b6a1db505da87d9c2bee0a1f0faf8317cd8364bcb0b5b5b06e12125d333ff585b7c3f3e08c506a8831b4c0361e4304c6976a4a295601ba6b58213a80371de72af55ffaedfd6538b38125bfaefcd653ab20d585acc3ed66be4a3f5c5d7411620cdb0b6d85e6c14b60b070bc3856ec5b8e08791ec98580c12060cacaaf5c2314d3d565ebb33592f2c126e434b2baa5a7ae16ba4fcb0b079a9ac3eba1db72e999bbaabdd72d0906575bbae16ba1f933e75947cc51260d5d05318318c10661e2d055e8a7dc3c1a64eb3dc95f3aeaad616bf044f9b5ac16720abf3475593ae18921649059492f14c24568ebb8759bdac18c570eb8ff58868c2d665e6323ce821945f1d6f6bb3b59444cbcc66219262e59dae3f260d5d041989f3c3d361d9b04d9821cc2fd61f0b06919798cae656d6b8f27935aee9664b913cd9555ae3f267e6b381287acc2b666ee304d9876cc2fd6099b344688fdafcd74ba52caa8357478be4bcd1e2c8306accd77fcb06ae879ac44ce4a12b535c2d74a05663ab29d585acc15661f6b0b4d85f749756406b0bdb87edc136e09372baa95bcce7160c770f5b9e0b4b5e9406bae99994cc149e0b4f06a787d3c2c9e1fad2dd5906ac6bdd5baba6999aeae3fda71f2a5d5c32dcca66178ea9d5c7facd25563ab859c9caac3d3e0cb7068f974cc173e0be506a88b39c2e3e1fad2a36822c417a26aab3495906ae10021feb060d8a1742d661db3050082b843ed6172b12f09d18ad5571e1f0f218978ae5570b5d3915835743e3a502b38959a4ac3fd60c1b0b59876cc1566090b042587dac5f1e0a0b053c85f7410ca1f552b9585edcba664dd337c955cae9a565d333f8587994136e15b70b9b87cdce44a0b9905dc85d6417b22491059b534ae84564dd304db831dc2b6e792baa369278c59c1692b853199f2c18c5712b8bae8214c16861f430669878fc2e7e0d510fd6820b43c0e09070bcd8216c14760adb166f5c8ae16ba1e6b28b282daa8457542b051f951b493c62ce716708d58aa857093f045f820fc1aa25fc50fd69b72c7bc2536ca815ca24c3d3a2eaf05315ff2e18927b930b249ec929f9709090b0792f2aaf972ce72de559f2e779e2eaea3e5cb39c444e5bcb860e9a02ad7970a1d31f252f2ea69643cd396582194be162e9f39c593402db97613311b95372e3bd24ff2bae5c300417361e7b05a085f64108959cb863d829ec2f36085b0bc3826ec5b8e0c78bf65c300414920bb10bd88335c3d2e16d70acb877a4118a69211abb85622e5971de70fe78783c12be09d72a658d37c137e56f332655532ee71664cb855f8793c113e1f450b5f9432ce19728df04df5432e5d3e7f0b0f3297e2c147e1e6f0ef7834fc3bd20b9916709c89417720c3905ec820e4541d534b84eb8779cba95434ba6a583122fa971de91e805752e113e0abf38a55352ea2167b930b2482aa48a166b0b2b85824c2d2971de904629fc32e297095f33255452e2d620adb042d8241c3f9a17cd066187c7443460a62b325c783cbb160c010bae93e2c3bca0cc50fe7879bc2d7e0a3f05cc877a46aa23d4905dc8200c758e3f8104df8ba7c3cca5f8b0ef7834fc5a824b6d05a057e2e51262107148953e2e3c9e57552b799ce2c2d7e498b0aef828fcb41609beb9c5dabb4a71715b33771876cc133627ceaec5dfc2cf516558b0bf2826faab17418b059c82594c31615df28c5828fa93171dcf05e79462e3bd27d72b0c5c923c449d418b8f2785afc198a1fcf051f826fc1a7e1de92a368b382f5170c4905ae87e4ca3e6289306ae8298c18c67b9310fc820cc115216a913e78babc2d66099b0b5e832f411961db30512858942e96460abf85c2d945d3d5f0b843285f943bca2e9f0fa755c2e55b245331a299382af6171feb04cd8a3e2d6170cf304f985acc10e6169b0b0d90e42fa171ebb0edd85e6c3cb60b9b051d820ec8bc9450b8fb9823cc2d6609b30ff587a6c8721510b86ae8868c3cd60c630b5985a6c4f9d4e0b8400824c416620d2104e85182e18ca16c4bd05cca8c3fd55a0b846296bd2d4170b5d1db787e4ae4170bdb223692c92c4170b5d0fc9879ac16d616b30bd987dac2d36))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79170edb58c5e6a4241bca18bd224c10017d17860085e1c148e179b06ad82fec12b63e690f465e45e14921de9243382724165268173d0b85afcec2e09350ef285f94a82d7617b30b9085c3f9d66178636828fa8c2f08c53ded5e85e149a67db2e0b9605c2e7e0a2f04369085e118a1e512ff35705e126a1de50bf285afca82f4417357a9262a882f0a4d33ed9605ea70e6a7ab40bc3124555220790f649536c3c1e5c673ef357f9e2d6216db052d87f6c10921f890ff89b7caf7cf0c0106629c82c5b8e08490fc48d534cde943e784a88858afbcf15df2db382934cfb61ec31fe087fac103616b304d98252c1156169b0f5587e34e5ce16bf04af834fcd4f6086d27b3833143c9e1f6504b282994e66a1deeb973c5afcd4f608010fc98257c1a7e086d27b3833142e8a1e4f0b5792b342f2a4eed05ea82604d60e0b790b9087c646b525de304a953d9e18027b671ef099e9c1b022550bdb3d081c3c9d5b678b5f9a59c147e095106368257cb2ce16af0ba285ac446ee2a111a8b9b7cc3ba22db72cc35659ef4163ba8b4b3c28fc12a20c6d3d338257c137e0b650fb2879943cde1e4f0ef783314d78a4aecbd33c257c96ea63a70b5882124198a0b710f27825943cdd5c6784328779413ca0ae52cc35519e3c1e6866b233c5e6c3bf544678ba28b422f0cf16f5292387a32d0cf1de72433c275ce0cf0abf2cd35419e118a230906a882b6c496617ccb7d3caec4160d4fa786008ddbc6a721d8cb3d3c300454223de105588291c17a235f6b9d3c5fc43be253f4b1d3c2f6c1076179b0f2d82e6c2f0e080736ba5569e3db60bdb0fb882122f34f299106315669e113e0c01052485d743bd264a70ada876d42f6a1f9f365387a3417f61ffb292385e6c14b60935051d87a1c2db60ab10694825a417e208ecb653c31b410da0c5f33ed8597ac94f63872b938577af14f0b5d14498298c18c621070b618e842c14f0a49066d85b6c2f360a5b051d87f6c74f157278b5f9511cb64e467b0f2756c9e10020b5d0bae82ce4959a53c70afa832342dea1df50f869d09c10ca09350bf28279415ca3409069e876f4f84e1741382383484c44e093f061f829bc13de7c071957961cc931616b326a387dac74223378b113c59448f0a16b0be13c3004e0f60b4121a382e6ae84f0c010bae8ee5ca48e093d0fde876f472f208010ba09c11c1a421721051f9f5cc2ca23f8123c285ac42e8a6bc704b29d6ead78f1e2f0b378248c66f153c78600829242eba66c7043287d94772e52472023831b43d1a17bd0f3a9c1ec3f120bdb0bcd82e6c3eb60a3b05a0834a42ba20c610401824f2cd8f0c01052485d74e88e6e47383d93d1c3f120bdb0bcd82e6c3eb60a3b05a0834a42ba2444706308762c2f165ab5040185acc3b667d73384385a6c183628f9061f53d1e2eba093504f282b94d28e0a3f161c87a342f7a34090bfe916d4868f179b0f6d82f6c3ee21d88a6a3c2fec3ff6179b052d82e6c147616db3ded5a51e18da086d049f829bc13de0c3f19578d24cb0e56e47ad23824d4147e56478636879d42ca24ef30b585691ea48e0a3f0636879d43d195247852482fec100e179b0f2d828ec10763a78ba23c5f94d4195447852699f6ca70d44478490857446c9270470bac8dd9ae08f080104c08ad4417c1404786008ee5c6a426c450b7a821b4f4f6179b05ed82fec3f1208490f4682884e0f55387ae83834fac70f16bf3f43821943bca09e505728577c8b0e4887051f5161e149a7d732cc3c77bc3cde1e4f19579d6ec2d860ad92f525fa1e772e76870aef5ba1e3f120a59383d5da1e910e0a3f0bae831b4950e37c11e3987632950f0a4905fd87fec100e2a790bcd8296c3cb631b9051d85b6c10761f3116cc834a2b10f772504295a21e6d361792a443d9f6c84f5708786008292417360a3b0f9d87a1c158e0b41069485e74752e16ed06aa8295416256b07840087fac183616b30ed982acc2f162b6eae83c257c3c1e0c01052485d743d46520705d885ec410e21f570ec4821b42dea0bdb041d85e6c3cb61e870bc38201c168e0aed1ef08d4843d1a17fd0bde8250aa40f567b059c9081e980e4accbe03c200440f24e253add5301e100215df043685bd4b1f6174120fd9a834137e1f653cfd823142e8a1fcf0b5796ad440f23fc135dd826043fd6081b0bca85c846cce16b304d98e4a43e3208ab0fb585a6c14560bd5063a87e343ef2236ebcfddd3ec2f360a0704269041418a20d711ebb507ee2eba1ea3049a85f94e9f6179b050382c1c109a4105062885ac42db60a5b0ffd8351c3d1a17bd04a185a7417fa1f2cba7dc300419b60bfb0b58820843d1958fb8bae955ec2fca0ae527bd85e6c3bf60bfb0f4685ef416e94f7b860085d7417360a0705838321c3d0e0ac71eac82d04109a1e6d05ce87fc417a22de9057682ff41625557b8624945ec118a1fcf1fe09aeec3fd616491951545ee1802175d1b1082d043fe20bd119248200c6c91567b8f278577c8cf71de52d925e9ee140e084d20825a9ee84f615dea53dc5b4c173a0d13059185cca84f750bb0f07830041492487b0488834442e4e09e70ef4821b4d7da1f30a43dc227cff75707b8ff89b6caa0f70a631337887343fd57fbb8edb877a4cb76095f06009c6ec1a7e086d1bb7936ccecd16bbb86248aaa47f821ec30f6487fac113a17910b5991ad466dd75bbad5a82c64197165bb860082924176217b10b6b918ec3b1171bb849a82314ac7608010f27834fc3f9e4acd103c8ff043d861feb040d85acc136608ab0f5587e349dda0981049083004ecd216f505fd8201c9ab2179b0f2d82e6c10760b41385dc35c4109150bb844f830042eba753b050c82a9c112e1e37050787794198a1de904369acee7a921ebb0add876ec2f360a5b0f2d828ec2db6083b16105d4ee18020a49309d834442e4e09e70662877a410da6bed0558584ee198a095f0edb877943bd2563b3712834faac7716d716fd918ee4d727668bd1dc3314d3655a3b84849136c13da1ded05f69b5ac167247db0616947cc2d7e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33c6b957c24d4166a1fd5051a857942dca17e50edb968ec99ae1ead04d6856b42d7e544f3d978597c187e09df239788c243cf217bb0fdd85e6c14b61fed3dba51cbe3fda4b74bd97de73ce65e16ef2197827bae65f4d2f0437829bc865f6c4f04bc879e4a05e6920a697d383cc25e1e790bdd85e6c19b6512f1cc08b424836e0bcea897cb424d8ed612f860085d749f9e1da92417856d4176a0c41061e8317c1aa216b105248214c19b60adb0bcd8216c147617bb05e38241c1a5209790be6820c4153a26f70f9185b4a905f5fcf0b58940be19b6179b0bc38d48491f95fcf95b182944ebe94fcf862487b242ce21f153ee79b93c11320c991ac485ae472121d8b05ca8cc12fb9f1f931eec82acc2b6616b30ed98772c13365358bce7c31243f261edf063787bbc3f3e4e0f2e2783544e59e3dd90559856cc2d661db30ee58266cfc221ec90f8a94d62e59f674f05949b33c19622c233d3b964dad99f0cdb056d85e6c10b6178705e3829ec919e7a770f5c5233e2eba0853068c83264140a1dc305e1824f42da60b7d05e9893dace9f0c49052485d7410a67e3729278336c2f360a3b0bdd85e1c178e0d2904bc876a43d9216710f8a9b93c1a320a050ee182f0c127a16d30b918217410262c2eb727c7ae41716178b0fc5826cc3b6617b3066585f2c2c165b490be25493e14920cb1349087f447d215c4f8f3c9b13e2f76179b066d8e602a89f7cf7334787b7c13be0c6f0f7787e7cdb1e1dcf058c91b5cd6ee08af0b3894e3c7bb2398105598336c2d66179b0ec5928dc2eb253c4a9c7c20043d7249d70ec59103c3f156d8f86bc83544fc6e080505e18292410a6398121fa8336c1a52179b0ed487f443cf60bc7250785b4c115e1f230fc259a3ec01e0d7939478597c187e1fed2fba5ca3e2eba5c8f3187821bce91e0a6eae47c5d742dde09ef3a47c3544a26e7e3704028330c14fa0a490bae935e487ea5fc52fba9a4dc1a523521049e827b419b61fd10f7a9f1b42f36098d0fe182c1c3d9a0cacb187c30042eba4d793287856d43b6a1e8d0f4982632ca1f0a4921fa834a43b521fd1250782ac419b6179b05cd82aec2f0e1fed3d7b5383e12160b0b0b59876cc3b1615b312038f7649ae94a0f862487d64a9ae1f150f648bc7c161616b30ed98762c2b663dd90b5c5103e2d6617b30ac882acc2c1609810b7883222c01f0c010bae877bc8fee15b50eda8597c9af21fed0f4651fdea7ee1fed317b9addc179e48f70be754fdeebee0bcf0be7935e4bf8a4b6d0ff69b5d2ebef08952a6b87fb4fdee0c3f055792dd42d620ab10b2885f443ba253f4bf7bd35e4adee179b066d8e604bdd556f785cd82aec2f0e7af7a3fa9b5d43dea09f50657824e4ac6d62f78537923dc2cdd7cf78524827241652621936db951dcea6e70f70b77857bc13de48f7a5ba8e602e1ef69770b588336c2db6179b052d82e6c2f0e1ffb2dbb9addc2b9e6d7505e756dde10de5976b5bbc5c54163246d721bb9e9dcca6d43779eec83384156615b30b59876cc16e6164b06258214445915977b6ba829bad2ef0c0104a883144179e0a6f061f8317c8dae0caf04188b424ffea0cdb04fa894e2f4ef0c490ec587e2c2d6617b304858582c3d920af10f2e87a22d8ef15cf043791b5c3e5d54778f6f8277c18de1eef0fcf82544c0ee46d73a9b8773ac0ef175d0429822bc584654ed066d82b6c2f36085b0f3d85e1c178e0a270fc285c8c3e46093d0b698238c153a6c54b6dbc3004956e45b70f6f9fcdc3b9d45b7bf5b90f9c15620bcf04f7829bc187e083120dbd1b5c195d7eb78bae82b6c2db6085b052d832ec3ff609590621825f417196ab78eca8cf1a956f1e510aef830042eba16b1066d82b6c2db6179b042d8296c2f0e0cbb053d87fec46920a7d06ac87e042c42352105c65fcde13be0c6f0f77825448dae08af1611953b419b60adb0bcd8216c15761e7b065d9a75c3f0a1e590b9183604127175378f28892c42d6165378b5c87ae416327274ac9bc7d642d7169378fd68f422926f15ad396b8a08aa26f7e372ceb584def46e0bd4a09bc7d64a46d7e378524831ecde6a179b0fe88d89aac6f1745251b8aec45a117a378f8c823e46b521fa2a51bc292414763870a91bc242c1a160b0b0b59826cc3b661d8b0f65856cc2e960ac5341b5e0de169616cb3a765a0de100216b91bb382a94649e0b2138235ff5e10020b190b8a82f543b960bcb0be585acc13661db305598792c1996091b0bc587ae46cce0981046087d042c4a09f90b6185d8a8baf1dad103c9abb2b3af0d5105fc5a75e10624e28a4ebc2c642e2a1eb90ec589b2417157ed7852483544d2420cdb125885e6c13922a90a36bc56543eb22228ad6bc77a43f5a0cc5359d5cb5ed4160a62a96bcf3242eca7e5d0b758ba247bb16cd7b7d3832b299af1dad0af093c72a9af1f590aca8e42289af564727d35e35e149217870fc38211cfa2e5fc50bcd8216c14b60bd10b9a82fec2e0e1e3b0f9887a3412a209cd384c834a296af08010af98202c3b96171b0f4485a2417aa08c104b882f1449ee0c830b495e55e14924fb52610834a46dd2179b21f385b1c3e6a6500af2bc5d7410a669f3350682f6c18763b470afa85e6c1ab6093d05e38771c11c63d52a12bde15c116a2227051d834ec2f360d5b0b638209cb10d78578bae9980410a5685784298b0acd10e20faa82bc30042eba7d253405821243f120a3b0b1d8adec3fe2179b042d87f7416821ebb0b5d830846991639785748c18a872f089f1dcb8d544ad2e6e97058197a5c2d7e15df06c187a0c3c9e09bf3df39a02ce4160c7937438adeabd2f0c6d1fcc5ba5e2c1e7696a74bc2c642f897697bc53834faad2f0a490fd68b384c14e09c904a897f9a952f16c304de827e2a52f49c5060058a5e2b2a33c6a14bd2f2c2bda09bf051f9c25c3f5a0a490fe78227c1aa239812ff382724c14d70978fe7834fc113e7edb35769602c3c9d6f17bf6d834fa9e2f1fad1a845dc5e14920c0d358b94c5c2f9268670bdb5ac5e14920bc93433832daa62f) (ReplayFast.packedGroup 6 0x16bd0ade87e443b3a17a3051683333f6031f93315f8254bb6030a4905ae8214c1526169304f18358d92020915068a827dc143e1e9f0bc782cbc3d9e8d010f72833942f5e71b306776340616baba010bd782d8c2fba0be3067782f643b4a0cfb057d85e6c10b61ebb0fc39337b92030c010baebe804143216190f0c82a9c112e170f04bb859dc16ee96014f00c2ee5dc031ebb04dd85e6c10b64a37053d87a54d8e9960185ae87b9419ca1f7738d9833dbf40309d769006e80692420b990fbd823ec2f36085b0bc3826ec7bc23d48e900c793c157e095f249f95cfc957e16bf30ef9e7fc3e3ecc010b576b00612b64616e600c2d743f26800104d385a5c199e0b630bee8578c15fa0be304a982b3c2d360c5505ec9db7c2d662627069b85e6cc3c60cdb14018b4242f9d8001b96f9b7fcb17e5cbf35ff9dffe5a1257ff90df8f2042c8608430edc8dec2d7ff0b5d3eff82d8c2fba0be3323f827bafbff166f1401829badbff0c5505ec9eeb44c4e164304219fcb2f3ff15c50f8f8200418920b5d3e7f830443c221da704d382e64e5be3c8105738b4243dce62ff065e87af443f20ccd0b5985aaac5ff0b5d335f85f72f9ff0b5d3b5f85f741a7a0cbd37df905fc9afe0c5505ec90dfccefe08591e2085e6c19b61ebb1684948b42f9e6bc5140182f3aceff3c8105dc8b4243d7617cf0bcd8a24c40fe1fc30bd150dfe17320a95396f8f204eb7d4d7f85248233c173272df1e40832bc50060aaf043685ac415621e512ebc505fe2eba427f046782e64152a72df23588f204195e0bb91ea48a00c10060aaf1480821b4f7b5427fa23f82b3c173272df1e40827bc5a12647f9401857ba88ff1f930ef18254c2d3616b30ff585e8c474628030fe797efee5be0a3eb7dfc200418921f930ad8876c42d2e099705cc82a54e5be3c813adf91ac42f2e0bb90ef185d64430e0952badfc315417b20bb90f5d826ec2b76179b042d8296c17361e7b0bc3829ec2e8e15fb3396832d2ed7f0b5d0fae99afe2bc646bf8fc987d8c12a628d70f0d52afe3dca0ce53a5f98afe16ba0baf38d9823bab97f0b5d0bd39c6cc10cd74bfb85f82d7415fa17dd05b1879bab17f0b5d0ecb9c6cc2f2d70bf85ae9dcfc2fba0b63065e876bc2f461de3123e5dcfe17c61deeab9fc300414920911068882c44182e15a705d385cc419b60adb0bcd8216c3cf61787053d8f78448561fd5051a82e142b720bf8a49fc300414920b5d0fc9820d43c6a0d3525ef824441a220b110f338305c2b4e0ba72fef920fc2b8a0b630bee8578c17c60953063385a6c17b216b3131387fac2f3617a3063d9bd32907f49810fd38f784173217871b7b82fe2bfbf0b5d0fe182bf43f0a17dd04bd82d8c10b649810fc38f78297bf53df28ef5cf7ecdda36e8a9efc5d7410a617430461828bc135e36e9051d858ec4f26179b042d831ec12f627010edc85e12a3bf36e930efc28ec3c7666ed0bcd8296cf9da08cebb6fc207485be7d0b114351b7e10020cc10fa0833e2d5bf081d233d8c31ae5bf6bc511b954b7e10a617c72d0950b7e8cf63de117d88889ad9bf0af50f065337e7bc22286ba6fc2d74197a1ebd2f1285e8af1bf1e450f275637e3cd60b0b2db75237e4c3e20792d125437e10621fad366b9a4dafebf0b5d0fc98254c66ae169b0f4d85acc13661feb0f65829ac14c60c63056185f743dfa0afd1f2782692dabf0b9d060987db2eabf231f05985557e137e17e51dcb9457c3c9e0cc534058b39c3f9d515f840087b0cd776625f0ed48260412421e4f2b2fc3004198a720b3df38b71c44a2084929fa8308418f1625f8fda82e44a0f57c5f8ecb85c549d2d6c5fba2f82424c0bd745fbdcf87b5cb475645f84058282c2d661db30fb585a6c18364cdaa82fcd37c137d605fb7cf829241a4e1dc92a335be7e3dae0a492a338572412be1e0f3d575ee7e3d6e1727048b8345c3c6e16b73b8b58e7e3c9e1f653e8f9b67abb3f09e9340b5b67e3f266f1f05318318c106615e72a4f87b5cae3e546705948312416ba1f9304a999fbc7db21e9b0ecd87d74197a16bd0b59826cc10e61d8b0b8d85fac16361f0b3db78b78c3d921f5904ce8348aa93f0b5d0fc985b0c12a65ea50b4d82bf43dfa16b33add8786c2e361f6304495bc7e3fd616b30af39cc7aae3f1eb70b938345c196e17b70f1b85adccadd731f8f6b8fb64165254670edb5f47eea3e0c490ba49a14489dd751f8f6b9cb34b7222ad8a28fc200418920b5d0fc987fac10360c1b050d8586c2d6609b30ed985ecc10e61f7305f98262c1096094b05a585b2c2d36091b044d87f2c13e60953051987a742b3a08330fe98fb6417aa0893044a87c5419520a790fb182b1416620931270587d741a422e67267759fbe13867b351757877ac104679a6a5f7d3bb45f8d73efb1f794fbe13061e4eb1f7cb1845d3e0ad5047287d9416ca16a7064b824dcf2de4bcb1b1c8357457be16b30fb585a6c6152081b060d826cc3b661e4b048d8226c8ddf0c4905ae87e4c12a67b930fe982aa43e264a970fb15f3be14c60c63065e89b8299df08010b8282214194215d8a277c200418920c110508824c291df63a90ee55c3be18020849175c82f6c10761e750bcd8796c1736080705a0827d43b197b6f8fb293f62b6df52ad06ae5adbea6de36a8a5b7c59143c8a1e8ea9b7c242c16161f0b0b59876cc10e61feb06758766c926d656f974f827b4a62d796f8ad6898fab2df0c01052498f147bc20c3f0bc38211c148e179b052d8356c19b61e3b04ad82ac42d620bd10fe888dc294df0c01195885d72a4df1f190b61832e43f461605057c5b1be55b24acca637c2d7414460d05048285f743e320af91f84832e290df0b5d0fc98242c16161f0b0b59876cc10e61feb3b57833ac3b3608d93dd7c254c2fba1e230b6187e8ae75f0c490fc9856543eb241373b5785acc1566094b05a585b2c2d36783705629a0dc2f161db30be582f54112a1ec904a982ea43c460c84bb57c762c3b961feb309b832e2f55f77170aef56abe49be5316b557c7e4cc6b2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4738f18356c2fb27900ecf0c579c3dae1db7607087e4b93c359810f07a1b83e3c30c010aeb85f5c186e09970b4b92fb459ce546d16e387e0c14861787052385e6c1ab60b5b059d87aec3e0e095b2f7689714e3c586e1844f877a412be1de70f2782afc137e16bf060e95f2c772e355104678b71c6a9a3d26e170c2f9c102e16172be58269bb9c30c0105248790412821eb105d885ec4124e1fd7051b87a5c2b2e0a9705f2b83843bd2158905ed820ec2f361e5b0bc3876ec5b8e3d490fcc8abebc1c31f93068bb03875ec270250ad99bb8c3b6622ef04cd8eca35ec30b5d3a31a450445de16fd16f78242b2ec30b436db079d8617ca1fad23f571d8610020981053a823d43c19db61a6e5828bb36c31de95ab07ad862b120c1d390572d8619d236a9068b87c2c2fca08730ecd9a23451f27ecac1b0c30042eba1db505da8317c2b9e1f2f0b2f83514a1bdf561ad1db31836ac30c1d2b4b7558616ba1f93069585cac2d661db30fb585a6c183625ef0bee7a5863eea1d9cd4b0c308c9f21c961e0b087fac2d66090b0af387b5c6d522f8f10d17058614c60c630af3be985dcc21ed735b77b98616ba1f930f6b8daa41a16370715549944c136667ef0bf587d7447edfa6194f787e4c46b20c490b4d87a6c133616b304d9876cc10161fab0f35829ac2b660d5d064e859243c92586d66309e29c9f21cc61a5e59d86c2d6e1e37068b9006b28c30801062482d742e26b72142d082b242d9216010580a9e841526171b0f8d8226c193616b304d9876cc2f661f6b05f585a6c14560c1b0f958298c18c628f934469a82da7821f5d1c878348b4f430b5d0fc9a76843fd6081b060d85acc13661db30f1587dac2d36091b0b958226c2d268d4104a987d8c43f215e30f5e9b37b3b430b5d0fc98298c18c617d3057e87e4c12a624f70b4d8ce8c2d86298ec2d0c2d75e9420a930b498b185a3422e9f1bc38772c1796dca10fe57468610020c4905ae87e4c3ed208e95150823242e02b6a105318318c197a17d3057e893db6d430b5d0ff58206c183616b304d9876cc3c561f6b0b4d8246c2e568d413baa8578c3ec60cbd0f5e8783440ce0af4d150c7c7c6d526b6f04858aaa4531ddca18b59826cc2f661f6b048d8286cf9ddf4a1862487e4c2e361f1b044d8326c2d6609b30ed985ecc12161e2b0fb585a6c145617cb060d87cac14c60c634790878743e3e080105ae9a82c6d5228f90f00b4f043ebaed40c790cde1c58c22e9edb90c3114148a16450f22825143baa08d50b6a82755a882d7c16290a64843d620927052b8775c3eae0a9777a0a04842d660a9305598242c11360a9b0ed9821cc1ad61e0b06ae97db443f2d5411f119fb2c1a2dc52184088349c3cce17e77c608339b3243be21589082c3c2ebe082f43e08253b62431f1f40908313c2fee1f9f43e08773b02438581146bbbd037c430c010bae82a4c2e361f1b044d8326c153616b304d9876cc2f66087305598242c3c56169b0ef5835ac18360d730f958782c58c20d5d04afb1084143216190f0c8229c2e2e1ef70b8785fdc12ee0b7710fc8f88cbeda0a0f0407878dc10621de93f6b710863e3e8fc164108239c17be17570457aeb043b9dc8218af38200418921f9304a9820cc3d3ac3410bd18f88c1a9a09b10ad8878042e02170d0b44877831f8316a7064bafd04189dd7c18ff28599c18ae0a9f7c608787b0f831f1f0af3b0f0410161e0b0b59821cc2d360a9b1630acf070b020a92e9e0c2d742fba0a750b7e8783387830801062482d75f58209b10ad8876c4199215d70f0085c042eae09974e4085a243bca1de96f60a07042d2685810b4d8266c2d661db30b39834ac19d61de1058685c3413fa1ebd0bee607062e3616b30b4da1603bd830a930b8d87c6c2d6609b30b658332c3d4a179705ec8a4c41a32c6c185cc85f143b2dfac1c2608577b75830a930b8d87c6c113616b304d9876cc169616cb0b4d8332c10d61deb06b58306c1aba21f91f118277c3dbe7225532082b1418de1ee505cc82ee42eb20bd90b5287bbb09830cbf7c60fbd042d661e2b0b4da160415261f1b044d8326c13661db30bd9877ac1ad60c1b0f95835757e8321f91f11b0d0476f1ef4185ae87e4c1a561feb0f0d85c6c152616930fe98254c13361db30675bcd0416c617dd1370827f42f46356717577cd0616ba76bf0fb19d37c197a23a30bd170d0616ba1f936340820cc3eba17a376a0c2af43c1a76250b866350616ba1f9305b19bd73aa8308010ef287b9419caca410b5982acc1216169b50a09c09413121e8948a082fbc12de16f15a2064506c03a421d3a3168506176e3f250b9ba69043e36089b04d9876cc1996086b0ef5835ac18360d5d10fc8f88d4c830b5d0fc98254d8d021f5d05b1bba0334831f9305498778c12a5ca418fc9879ac2e362c61054985a4c3fa6095304cd8766c3b6608730ad987c2cbeda3f250b9b82f8c16c624f6da20c79c41301d4418fc9aa1043ed60ceb0b59876cc2e36099b163082a4c3fa62246d420cb185b602171b0f8d8226c153616b304d9876cc10e60ab304c585b2c18d6169b0bb985a2c19961eab0435877ac1ad60c1b0f05835743e3a1e0f0f27ae604113e1f1f04af87f3c3dae8d812b9fbf6047c46092705f38205c3b4e57ff7d407f6062eba085310fc8275c157e5fbf05a193fcb1b0308350f1a8275c3bce085362c08334ca7bdc581855f9cf7b0b031f930fe98254b73030d35059a828d43bca1ee50672a7204113e90817a4085abc16bada814b4087d742bce3e2310fc879bddd030c4905ae83274474608a90bd185af42c4996818af38f88c76f2c6818fc9820cc67c1fa819684887e43dcdda8185ae87e4c1ac6095305e9820cc3d3a17a30661832f413863e2305f38205c3dce52df36868b423390308010624826c42b621689048b7d20610020c4905ae87e4c142a0a67042b82ebc11de08b70b5287a942de2098104ec879c43eba17c56840ca39c13119081862482d743f261fd37d809dd54142a0a6704a487d24175e1fc5064e9cab43d32) (ReplayFast.packedGroup 6 0x1f352f2b7eec6171a1d8d0b3a87bd413ea366cd5d8d536de7626dcd0edb7cec63b6e8db12a0982fec100e179b0f2d82e6c1476083b11139e8946ffe1def314b879bb1b6354130b5782fec180e179b06ad82e6c2f0e0bbb1e937e6c7836292b0dcd8c2f6c1076179b0f2d82e6c2f0e1dbb1e937c6c7a3624c6d04df746c62e6a1f351dcb9795c137dc1b1b6e683314147e1de92f4b77ac69f223352cf58c28948c161624d758c2004158209c105987dac6198a0c6d25ba8df0456f6a6b19b7494a5b8d63175d042982fec100ee4b10bcd8796c3e6a178705e38571cb8021792e958c2fb5056192b1da58827b43b6e42194158c2394190617031326921b4f725ecb185fd8301c2f360d5b05cd9db6b696394b12259876db2963ff3104df792c62eba0bfb04038301c2f361e5b06ad8576c190e1e870bc382f1c2b8e0bbb0f368c1c42f260c79043c97104e901ff319aa6900ec147ddf31862485da43ed208e9067487b542baaf6314e9887b2416161db306758c5843b6ec331268083314d36635512992822fc6f4e09a30f618bccc2c5e20c70ad770cc69a02dd31049f8331498d9dd31866297a5b3a6308010624826c43b6209170662b94c411ae081d2f4b794c7a26231610fb585acc1196081d34d98d54415ae3c67063c87b0c1a32c6c10b4b744c618020c3714df9c82c6dce35710fc482b5c78ce0879056185e8442f60b7d19787d8c63dae0c490f649adbc5046090b0f858aaa42d660873066287fac3b3628f934469877d8462e231165f96f2c71fde2319447827b4ece5c23184db9cb7c1a6dfc3185818790d3fa2ffd15a18833a4122e6b6f35e2826db686394313e998245b28635a3b0edb790c612160b0b0f8585acc3b6608730ff5833ac3b364cdad418c2004149a758d1fe087b0c1322507b0ff582b042d661f6b1edc7ff4618ee0c370674968eb3fa36dcd216f7bf462bda1e83426873f46772e5056c7e8c3125dba217690fb4823a419d21ed546e8a774589a208010624820441822161104938229c2cce0be733d68fd1c164e0cc5617087be4183a1ec321cb82b9b3ba3add106247b747aba20d5cd6e8c2d9c12ae1ec8c6e8c31242d4e0c970f647574769a215e7062487e4c193a1e490b5493ccc49ee70cb051987a7417aa0865044f830041492095f7f68879042c521fd759687fb461802175d6b6882864154e170f0b3b878dc141e5ad7040775b4610a6cad106698305c3fae1fbf0f1f82d3c2e7e1fb70ef4833156ac1cad1855f8779d25a2b2d19bbf8867c5bf592d1de68876dc3c9e5681051fb33441a7dbcd1845f831dc3e9e093f0ef4b3346198a5696c668d5a04772e565eda68c3124113a24f70ace8579d89a31ed70f6461347ad2209d50aea87d5415aa15e70f6bb7e4458c2a5510f8f82d743f26f551103c8be64b44a0d5d3c53b1d4418c629ef041988bbc2dfad56104a9878342d3616b30615998938ea30c4905ae87fac10360c1b0b59826cc3b661f7304258252c3ed63e230f25828ac2e5617dd3312b1d843c1a1dfd236f85bf42cf20c850fd490c5beaa3f56114f787fac434616b3674869547dca2d9517ab09882dc7220d5ceca8c31243f2609490fa48294d3ca20a630631a294502a216b30695879ac5dcd815185ae831ac3ed6a9610bee67947cca20b5cf728c312416ba1f934128825243e920a535528b99463fd60c1b0b59876cc18d61f6b0b9585f75d2c20b0cd528c318c7f828a51f12885acc3f561e6b064e83573c4a30b5d063587dac56518251903c8987c5f320d5d3c538f17c10020b5d0ff58206c183616b304d9876cc3ee6084b04a587dac7c461e4b051585cac2fbac761058685c342dfa1dfd047a82f0413820cf90b3c9c24c3da20c84efc8c312416ba1f930faeb0e44974a2c6106aea4e442d8686910531858543fd6081b060d8bfbc2d6609b30ed98f88c2ee61e4b0b95ac6442e1993918f8fb8e479d2216b322aa70e47432216c3053187fac10360c1b050d85acc13661db30bd982acc3c5617730f2585cac16d65a251630835743e3e0c4905ae9e29c7c4676250f06ac6462b7a087504fc82aa410a1a191c74887fac143616b30bd982dac58c20d5d0f8fb3a467c46f560c748cce8c197e1f1f7ab075a4618921f934a30878743e3eca90c348c2d742d860a631ac88306c2b7a1db3217872a4616bac9610622829142c8a1e450eeaa4f843eba089f0f27b4244b302cc917c487b2462eba97610429732461802175d050c858643c320aa7044b85c3d892309774f0082ddbf1230c010524877a50822094105d885ec42c521fd775b0828dba123ef116f88bfc451e2216b7068bbdc43fe23092705b3bdc43be231eb104abbdc43de2308a70b8b878dd1e23ab1144887dc4716221f930af3aac453902080b050585acc3b66169b060d8254c10663122d588c8a8c500623a2c588f4c4417ca8d11063b74c476a22fd110fdb831dc1a6e172766887f4471a229d110af3a24433a230d270beb85a5d9a2349e37288634462c2e0c3744886d44617ce15d7448885edbca230a49748887edc166e0d3704db8b39ca8dabe10f488fa845122217d7488862447dc2223a33a319bb8ce04991118b4b8b39ca8da0a4904cb8235d7c2337936f08e18442fa22ccef708c7e4d902216b3040587eac3cd60d5d0f4e8327412a62ab92c366184618020a490ee885f45b8220d28f508c3004149208170ed38269c15ce0d511673951b42e621dd10be8834a43d2adc11d60885e647962b5e0d608d672cd8ea1e850b4282ee42b76253f052d87ccc2bf63b4ec208c257c3bce1e0f04dfa6046157e1fcf0b5f95f2b90230ab304859c0952281b0118600a3f842eb99011860082924148216410488834442e220c170f0b85b9c2b4ee76104f363f86143216190f0c85c3c12ee080f05bb8283c10627ed6fdf0c214c3ebe0cdf062f87cbc2cbe8361278b87c8c6f9e0cdae9f0c20c547c193e1ee70b2785b3c1a3e18524951b4e8da17310694829443caab5e10f5d894fc2f361f233ae56d786180220c716e387e0c1486)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169b04cd85acc3b6617a9040592d5d101216890fae82f148d7d93c9862487e4d1b921f150f648242c1a1616b304d985c6c14d651e30549637263f26d5c95ae4ddac412a5d5c98fc9b17242d661fd342847172610020c490fc982fcc12161ec90f9487f4ca79a0a9b04398782c2d129ec904c4787263b9617cb4a6487f2b03931f930baa920941466eec8cf64c2c8413e1eec9862487e4c12a6169b0f4d8266c3b3616b304d9876cc10e6080b054585c6c163688090f8582a4c3d92e2c905b1859c59a12d0813c9478b2616ba46bf0fae87f8b05930c010bae856d4176a0c5f0ae783544a0ce28d90be67d3263cd60d6b05b5a53262d661db30bd987dac2d36089b050dadc23b1931ebf5aa4a35253a921f1f406482a3c15be083f0b6f87efd8c92bd4941a460327be929f490f418577bbe9315ed0aef67d27ae9215def7a4c270c5d5e1deb0af1826cc3e360a92eba4c76b42c1e080105aea99242d6a1eb506808220492c66397069585cac2d661db306b58c63c1aba0ad505b28f88d32918349841f876b5dc91bd498ef68779418ed9d4984878357c3bbea64905df635261002168142a46d52610020c8172a4655265b461f92f2a4c2a0411cea6490b0b6152610021e810baba9924186d99498bcf8863c92c60d2b059585cac3e5616b304d9876cc2f66169b0f258246c1ad60c9b237783573dc930adf46c4820fb9c930b950ef18dc23ec931ded063b6d9262eba08030ffe83183cc932cef7bf8699263b5aefd0e324e712415d20bad59248577bb49322272b40878ec69622dc6e524cee5c5b8e354d282b6c92718928d8904df87b5db89248df0edb87f3c3e8a47caee24c5834a9419c49fa24b312558931dad0aef731262bbe8c498ef6a3623e8930cc56224826fc3b6e1de92be587f3b889308010624aa624149a15ad0f6194b84137ead893905a2e251b129b8905818d69c141a1ed70fb5833ac2dd616b30ed9821cc2d560b0b065587ecc3f1a1f4d06668227417221ec904c0876a412428cd10edb66e2640f21db70ef487b5caabd8b898f5b85d5c3bd23551042487e2507126b6f7fd860e2618020b03043c831e42f420c2116a66b62613da4d0146c4e134416061f0305418d69c3ed60ceb0b59876cc2c961dcb0fd5879ac16168fd0d4c4e2a24135ab18905819e29b63139a895f44826dc127e1de9060e8d534fbd2cfd0df44e7a25f51284d0cf44c7c0c150635a70fb5833ac2d661db30b258772c3f561e6b0585a3f45f51309ed0edb877a4872d9a898f5b87b7c3bd24d0121cb62a271912ec895e44876b509a209ed04df876dc5b8e1de91dcb6f226107e1edf36998277bd913d0890ed6ac22509a18c898581b5223e9131edf0fd68277ba913d0890ed687c0c150635a70fb5833ac2d661db30b258772c3f561e6b0585a3f45611309ed496874226107e1eb70f6fa6d8413bdc0898606affc43d5a09ad0ad6a6c233e13596f59047bc2610021e231bb19778c19421ed0db84c2d743f26525d18b085a4c12a615e30be985f74197a1fa2cd84f4c247bc20847052d878ec198a36e92cb774c26198a0a3f7684834fb46131ebb0add85e6c14b60b9b051d85b6d4d61ed098600af0242eb9cd09840085a6c133679290b59876cc2d32080b0ad98d1730a131e1b0b8d82a4c19260c830fb17a4262eba1ef504fa824f5d41239490bc374426169616cb056287a9342138e090b5985c6ca4ba08eb0575826cc2f661ecb0fa5ad8231c130b4b0b65ad826158a16a4eb04c202c3c1616b3043987dac2d360a9b18b098f351a820a92f504c30042eba1e750b3a8b4c3e4136eed06946c8261802175d6104b402578120bcee104c5f3c6aa621531ab16f026bf8a4b6d3912bd02410f21e750b3a8b7c3e8130c010bae97f1496da7225063cb6024131a1ef504fa8a353b0131ffb26bc8296c2bd216db21f36202619d6089b18b098f33a013355310a98b50ce7be8008e004c20743b6d80098b5887f4456c5bff1fe18b7cc5dce20a4d75b8827b5ede2ddf0fbf8c7e4d8fe2086305318320c1066d3f0e3f8c2b0db7e2d3f118b0bcfc3b7e31f6b067585acc3b660cf305859d57be7e31f9304198318ba7e31f9304a9893dc2d3617030b59b90c419e6755eeef8e37c481ea1ed73b99830b46f8d8df18f6182b0d9de240f50b89885ec16fa1fcf63588d5343e8a91f10ac6877d456626f2d063c8c1c43b7638b5342b647c7bde20c79336d85e643f321787323382dd3bde3175d0f5d876ed1de220fae778c7b5d28618ef18b3e991cbede309096578a9bc4198a69b3069f69bc6185a1ed714c3879ac1ad616b30ed987dac2f5631fae578dab6cc4166c5f4978830b4644d92f18400a23c5e1e21ed75fb882b0c6b520c630ff58206c1836161b167785acc13661db30439822ac5e3e1eab04b9827cc3f1a17210ff082a455d62165d0466623c761e2f0f18f6ba6dc361e330a530ef8889c2d5e1fcf1dcb8831c7b22f070dfb8c298c3fd6081b0b0d85acc13660873045587aac13e61f8d25f78200459de09810690824c43d223ed8cdb8ea0c44c3deb71fcb887b5d5ae2a3710f3585acc3ed63161282fa0dc346e3fd713865a0dc7e3621db6feb8cc5841906170306758e404b6ddad718484b55c41aba089d2259982cbaae31f930f3585acc1216169b42b8d9f8c12a5f971b105b90c41aba089d6f38bc5c4a0be1ed73cb77c5c6d8be1ed7062487b24f4163ed90fd48298c2d66174d1c7c779c612121ed7226d7b9c63daece70d738d5a054f61ce71fcd8968ed00e20c2d6038827b4f14e0cc54e38826dc1a6e40f51aa6a49c43d761dbb0bcd8796c178e15c718389a15b24e3175d063c821e4418e66db0fcc884cc3c063d2ace38f31c4444e66ed0fe7731c614922a111dcb87f3c42a6f07105cd87e6c2f36085b05ed87aec11b61f89106382fc43fe2163110157c1c618020a49336d876ec3cb6083b10cb701c6f14ef560c038eaec55f61ffb185249ee7ce0ce09c905949767b5f63f56104f687f3c147e0d3f0fa285eb5d962fbb0d3d8d31b4772e) (ReplayFast.packedGroup 6 0x1d8905ed820ec2f361e5b0f438201d0cb1c65984629a4db0cb3175d0b7a8ff3c15da76210bde85ff46811ca5984f6857b413ae095f6e2c856b43c9e1e4504c192b34d5b62ad9362f77166f1befd990f56826b4175a16bf0aef828fc1802175d0edb8793c1a7e1de904c187d942deabf993cb99135cbf8a4b6d1cc09591c2cea0b41066d824f43fe2179b0bfe916d37f33175d049a85d14118a3b970b5787f3d573254130f46859d4127a17fd75cc877bc5612080905ed85e6c8b69eb99a36b9cebb57330bfb040385e6c3cb60b9b051d820ecf44a59010ef791b5c3cddfd99a9f798e7b7b3317690eea8daa5fd32090b058587c2c13da095d0b59876cc10e67eb30ff5833ac3b363d734b548c2a493e628230fe1a0d8413ae66f3207a74666167209d7474c786676e42f560d0ccc56b58e52b721131f7fa662baa1dd56a148daa33d330b99054a82c94650e0c78c74ce71a4188a0a450b22825143baa16d504eaab4643d5a09ad0ad6876b58e321fcf0aef85d7410a69899684c832bc155ec5194f8483544bf8a2309362782cd43faa0a35066d82b6c12f2179b042d82f1c2c4e0a7b05fc820143f320bc3253d824f33133175d042982d0c2e861f430f1f89ba42e7dd099e28c9351d3e12596f0feaafc6410620d3edf8cc2ac419b6179b0bc385d74147e0d3f0b7a826343cea16753ae585c8c1279c719860085d7410a615b505da8573c3e5e165f062f87e7c10620d514164822c419b60adb0bcd8216c147609071b7487f342ba6fbe0d68cc7afc12bed1e90606a14642d5e1fcf207a85afdf231c519869a9cf7b0a33ca1904df7e4663bca1de94e0c9877dc2323de1385685a34148e1db906ad8f2055801e11990df8831c3d7609bb0bcd8216c17361f5b0f3d85d6cf7b60a8d0446a58642f322e60cb0cc3004168217d90ee88318451a217311fe58aa442be209851be5728663cbe2c610af387b5dc8321f1f0b5fa30643cee0d770b1b877943bd26adece0ccd544542220c71d888bc1b1833b7210581a9ca4a366b129540c7906612121f1f440c8583d6e420b035394946cc2d7ea819851fb31a584118819869a87f54146a1ee50672befa410020b5d0ff48306412021f01047b9f2e58fd216b30b398202c3cd617e120529ab344bf24ffce3f4c242c2d9632a6fdf4edc842e060c830ed18c5844c9aa7293a3187dac19d61f1d0b59876cc2d3a080b05458232c3f560b0b1473879bc2d5e42ad051f87f3c14922309066d85e6c1476b9e90b128804da1d1b9e98624831c411526eed05248354446120cdb1ceb82b6ba3d30c490524ad5251a929d4949b4834d43faa0a350ef287b9419caf36962b4bada5fcd280e90f5b82fdc3b9e0c6f6b04beb042e060c830ed18c5844c9a74630fb5833ac15d61f1d0b59876cc2f66169d05458232c3f561e6b058587d2c51cefd7128d990ab43dbe09df1611bd2241aa22ce121fa8336c15b6179b042d85ceda1d29eb10638822a42b52f208e874c7714193a16890594823c4f9e180e9840082d743f26a6490f4185fa43fd20c190b1b823dd9c9209530b4d87a6c3b3616b304d9821cc11961ecb0f859af8bd6d3cb697b24820fb96d315ed05f687adbe6d30adf0bcf857b5ead19369d1b4b7d24137da369fab4af5a42d3eee6952b46f5a7dad21fbf7734bf9a3dad38d690f87a99242fbd8d69d334a95a3ead3081f056f85e7cef5aaa6924b1695a772d2c569857b8767d4c92161edcb4ff9a42c1ea6490ee7adc841606316110a98d54c3ed616b30f35bf5c4a366266361047f9a6151e083f063ba79a69e6684d0f734c7c7d4cd20a8f056f820fc2c5e15af4268877a5b8d1a669840082d7524d216b50f5a85e7cef5a1e0d5534c34ac3e5616b30bd985a6c1936b3c0c934c77a584d2160f5324709a617ee08af0ee7adc85b8d30b0325f6671a7b1920c0d0f5fa31a398d3086d7684631a6137e0cbf6034ba1a5b0d215e7040087c7dff521e816434b0223b0d31f27058bbfea3d0d30b6704abbfea390d308650ef287b94122e1d97067482fb5ac129c80e034c205c2faeffa98f8fb9aa42ed21f690474833a415d20cd50f6a857546d52090b068582c2c3e1616b304d9876cc10e60b730b2587fac11e60d4b06758766dfb5215ad04ae8797c2d7eb9a96a147f6a7e352ada90f2f85afd73527eb2d6d4f96a4156a08df052f82adc10be086d4894796a62d7eb9a96a148257dae5240f4dcd4c57dc2c6e317f0f3b87fdc3bca0cc5396f7c6a610020b5d12fc8797d2d521fe9040c857dc3e1e1f010b1b8c5fc181e1e770f6887794198a0b053bff835db2d533161266d79aa77252b2a90b078257dd5521e5f7394946cd80e1eaa985f6876dc3bca16bf0f2faffc36553160f4e548797d85525a3b415470aa7a56282a984af85afc3b6e1de55ff8672a6149afb290f2fb9ca413da095f625482c0c3b6e1de50b5fbdbc389531f93356d9b17dcc92d7290fdbaffc410ca3f25228f8318c10660801062487e4c12a67f5f0b4d87a6c164216b304d98260419e617f30fa087bc417520930eb94c77942d7ebff0f394c98fd4e531e5f6394cc5847e92fd70fd94c242417da08e5659482c0c3cbe44b2e594c312416ba796f2477833743dba952906ae8c63c721e16b315e28202c3c36171b043485ea42d260bd50b4482f143ec5952985b59444c2f669549050d8318bf2531e232ef16e4a63d5a09ad0ad682eb43cbe16bf6094b44a562531de50edb744a612be9b08c894d8f143bca0cc57684704a617da08e50b0783125c392d4295b14859242b3a482573e482f536c530c4905ae87e4c3d92b429741482e543bc60bd50f8a822550a12a1090b59820cc3ee6098b04258252c3ed6d109053c8c584a4ba16f177848226c13b21db30fae8306dde921fa2da14ed7243f25d429848582c2c3e1616b30ed9821cc3fd6171b06758766d6e11e829862487e4d9f92170306418c58449ee1f6b067585acc3b660b0b0ace87b2414661fd305ea87c550a11cfc98624a072417aa93c90b2485675cf930c4905ae87e4c12a6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac9057387b9d640a0b031a9085e1c108e0a472fe285e6c14b60d5b0b9a823142e8a0bdb0f1d8256c134e1da7630285d9412ca960591df82c9ddc7217a6e302ef01419d21ed511df82c9ddc727a250bd38219c16321f5918446c817fb729bf905938269c19d217655e02bcfe43b4dbc058fc9ad01411d60ceb04d9876cc1a96099b68dc6d0163f263cc9640285d543f2ae8050b618254c49ee1e9b15f8bf8e3d00b1ef91cc8b7ee3900b0b5d581c85f75bc72164b0f2585acc1366169b040dac1e3fff399790f8fbdfe3bff31dcb0be585acc3b661f6b1e64ba0e3eff3abf973fc6dfe6171a1d8d0b3aba423cff387f9585c9aeac2f9d87f9edfc82f3c118a48fcedfcc7f3d37f308c52fe298c5b57f3b3f9069f85abde7f31745247e6cfe7e6f2dcf95b7c833a42eca1e5f48fc83124147e1ed73feb879bd2bf20895243787b2484321da945bc657e616ba0bd51c848772c179617cb0fe5823642d6609b30ed985ecc3ed61e4b0bc58286dca7191f98baa87e543f2609530b4d8266c2d661db30ec58592c3fd60ceb2937bebe5bf71b6f9f37c826dd2df30a1d437c79be771f215b7126fa1be63bd27856fd7cc7e4c3eaa17950fca8254c49ee169b0f4d823642d6609b30ec5823cc1a960cb90b5c85de4862efe38ee7cc220c2d068f795a7c82b5c11aefdb9048b6d3e6147ef8f91b5482c2c3b660ceb0f2f8f323f1f3d8f95c7cff6e43b6dd8f985ae8297c2b6e17dd050e909043bd21f6b057598e9c2cde16b30bd98212412ca1715058c91b5c11961f4b06388c68b1ef30ce90bb287b5c3cbe0c4905ae87e4c2fba1f6b067585acc3b661dcb05858266dd772bbb8c5bcd2dd4f2adf379840082d742fd21fe9040c87c043fee0c0f4d3cbf6e42c6e176529e29aaf4174615a342bc85acc3ee6094b0b8287c142f2a1ed0c2bcc2dcc2c960af9044a9ddb332f3080105ae82c0c6a42178704238291c2f360a5b06ad8336c17b61e3b04adac9e42fd21fe9040c82bdc3fee0c0f2fe28dba42e8a0d774d3c832e4a78a0a650b1b823dc143a7a24cd3cc7e4c3b1616b304a585a6df2520952d93cc31243f2683b949dcbc1e4102a0c150b0a8215c1292091f058f822dcbf8ab339067485d942e8a16cf1bc38e4241a5e1dcb0be5823642d661db318b882acc2f16171912037c1e63daee078d83cc2d743f26b0393dd7781e7ff7215b704db8937d8771ffb9867485d953f71dfb9a63787e8b3f7336e9599cadee413da0d3f61dc828fb6f73e8390ed982c2c2f96099b0fe7b2ee5b772bbb9d5dc82f53b7730c490fc9baee6112a3ad8d5dccec7c3f25cbb9d9dc830fc88ce0caed9dcd4a5c2e8a16aec9dcc217c14be1fed61dcc5bd4f1ad83b9850e9f293fb730c01050e877a56272d13925ba98e9ce1de095105fd87e241ae21f310bcd856844d8d85b9859c82f943c860abf58dc8331466e61fed1aa6b92c5ed61b1b98662a46e3a373376304a9646e7a5721ead475c87afc197e15e70f8f8797c2c1ebff0f75cc2c9c176e08b7759c63ae62c8a1fed0fe7951b5d962354d48f8856342bea1df51fe18acc47e360c7905b6835b42eda1ebb0bcd8a6d3a5731f1f539c8b1859e721ebf585c87fb5a9720c0f0ffba32e531729f39659c632e6148a164530efa42e3a9731fed645ca7ce59672e8b94c5c8217c15ce08d76738662e63d8652e0f45cc297c3dcebff0e45cc29142c8a61df505c6c2e6135a15ad061f642e61aeeff390f3b682e63f9e16af2a36afce3fe7321bf5f9cc831c7b22b338cf9cd9bb4a8da354d599c73ce62ed20ce90eeab6ce5ce723059043b79ce660b2eb38d39ceece43fda16f572588763376730a1d573876ce6477e3f9905937ace6156e1637604472ce6139e09a70f3bb0223667336e9230b74ce61802175d1e5089e8416820b9b0bcd87aec17f655a71fa0821e43b1a090325377d4e6157eb539e8cc832fc3e3ea538f29cd49bc2fb9a539f09c826fb8a731f6b067585bac2d661db30439833cc16161fb319d7624e6e59a6adb156c6c4e6950ed1398ec68df05d211e1398f5f8797c2c1e15e7571c7f8e6144608d90f82778e63e3216c30b7c7b8e613ca37fed71cc7b5d7b32a83905f682394f1bef4c970e4b50a5b87253ef591c8793dd0721db30b358306c13369439521c8f76364730c490f648793dd0721db3060d8266d48723dd91acc770e610160a0b0f0585acc3b6608730fb585a6c18369838ca1cc31242c924510d21cc2acc3f6616b3043985c6c2dd6b708cc1cc2a6d6e11e8398ad9912b35073ca5950cca80e58012e038d81cc2364144635493b57780e74c9215ded01ce00e4f1be73eec01cc7ab4135a1dad05d6be764109e0b4f054b8313c126e0a4f0b27877a50fb21e750b7abc3630fb30c0155acb4f6410ca1e6505b28763c2b1e73a70bf882dc46a8dd3d9c1eca8f64188afcd8d1ecf8725a852fdd8c1ecc24d5f9b1fdd986008c19c18920b9b25b685e6c118a0bdb0f479c1ec5612590105948763c2b1e6ab70f647e7663c8a09830fb285afdc2b2095f051f85d7505b217350ef4857a43dd236e90f5b856dc9af20a3b0b1d97f1496da179b042d8d5cc19b61e070b83aab645f9e16750f3a824f4a7ea0bfd05e8832b4139a08b0d56cc30042eba1ef504fa8d024168221490ede8b1a42e5a08b0c16cf23642bbdfcd9860085d7410a6398125b695a5c19b60b41057285e6c3fea0bd10ff88321c3d0e0ac73309879b4bdea08ed0f01824cc1625c8d98edba03641a7df0d98f469591c100e09350f2d9491c107670bac06cc5bd418028f590f3aaad643fe20b415fcc92db31eb30c011fe79e5cc17f60807049a85e6c3cb63b973c3382e6c1076cd59337a8212356b30c010baea1564168209f505e8a55642f361f5b0bc3b3564126a44d76c04ad9243d1a17bd049e735663f12083b0f2d8201d32b21d8ccaacc336c17b63981049a87e230ab30b9b25b685e6c126a2888ccacc30042eba1e8d0bde879d4127a0b41040182f446c91e15986008292412820bb10bd8821c41a2e1f57066b85b5c3bd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd65050c858643c320aa7044b827dc2e1e0b770b3b825dddc0217b905dc82c0c17ca8b250b477759782ca095f0ef38227db2c9cd65860085c4c3c8631b33af18831c3ba21ebb0bcd82e6c1682179916b876597ea7217136e32a45953cd2b1650faba369362cb09d70b5fa16e322cb0d170fdb85edda949c165e432a13443e06a64905818768cb30222a342328257dacca0b9f7a9c7599618020a490429af1943c2a0b150b2b87a7c3f92178f0f6782cbc63660d1f133989e4c6a7e2b630ee887aec46b6179b0bcc89b1b78cbac656e32c2d3c152e0d4f71526b19618020a490ef4a6044176217b10b1487f5c183a4b250ac46119618021641060b87a9c174e15a712159f52b90cb0c0170328590419ce1ea70ef495cfbc0cbb5a55fd2a56942cae0a1f4fd26fe97ea728b2505cf67e9618020a490bae8214c3d4617130bf2a56943c2a0b150f4f85d4c3c3e178f0f6782cbc143a1e430ef49a52c418e31b33af1ae6c410921ebb04dd877442f36085b1a1d82e6c2e8e1fdd05a085f0c60d18da58bef82f7da549b5a58581b96952b4b0abf6b527969618020a49042987854162a1657050f87a7c3c3e178f0f6782cbc3bca1de95cd88831c46e61ebb068f85e6d8e520b9b05cf8c6cc143a1dd1042482d043f820c2111ad75a97ea7217e504af830041492f2a505d885ec43fae0a970fab877a4143a720b0ac47ca962d7ed2a4d952c360d09a1d2a5ea528797dc54b82a542688360c3c9d82a5bc6f9cfbd6a72dca58aefa7297df8a0865049a834d42bca17e50b72a3493a94b0b394c52a12956a71a4a58606a99251b1184a58b8982f95564a1e5f632466296188a0a450b22827556a72171305f2aac958e4a9f256b4887c0c16061da3279988a8d5e499f258ee7bec94115daf25c792877a530218f25869b82cdc136e546d13c99278d964a3792e392c273c2e5efb2596739278ca8da9b25e9f0b2c958649ab258606a16e3964bde11052462c974332e198f992f6925664b5bcb060e8ee5d94922dc7271670c963d460a5d055885cc46f260a5105368f16d6bc1cd25c2dc82fdb1a4bbe2505db824dc2e6e37470f9b822dc122e0ab7059387915224a99258f189cabc16063cc90fb5b80942d669b45069b644963d5a09ad0ad6856dc136e4d0167e26f89618921f93571287875cc49ae2585338215c103e099f05c787915bff23786f312c7afc2bce922505228791496de098f064b87fb5704a5a0b05278a00c2c9e086d3f3a648961002f8250f408325c3b2e9c810bcb87fb410160a0b0b59876cc3ed6169b0be59aabc799216972d058235c2b5a645efc12f20943c9db8258f56826b42b5a164f67e28293b904b1e5f55c287ab4135a15ad0ff6b7f13c04b1f6b067585acc3b661dcb04cd9aabbbf8b0d3f67e2828fbdf8b0cbf5be28793b9f8bd80925b697f14dae9b7c58f2287afd2f8b8d056bc28583d1b8a0ce96de2a7614116ddbc5a82faaf15db0a0b26d5e2e8f143cae09cf055bab6146d52500d1b838297b478bbdc56ae28daa4e8e66b6edee2eb714cde6169734a58235b5b8b0d372d05826db1b8bc54549a287b5d2b89d5c5f6c28245b2b8b15e70f2f87e4d938a09093cd9968ec3b660b0305858266d0ae1c9c5cba28937d7d8a81c576c2834dc2b6e09b75562a7b13038b8939629c8f3237d8b2c733f6d9b1bb3d8b175d042985eb42deab7f905fd8201c2f361e5b064387a1c2f0e0bc70ae3879b460e24f6536af929d3558b085305818310c2f0635212566a24e42f0e1f8704238311c55b209b70bcd8216c14b61e5b0559856ccfdb60bfb061385c1c130e1fc70b4385acc3b6615b70f368ff3c60e21feb04cd85eb42dea1e7575048318c14c649f336af87f0c19860b370b69835141462099516f485b34139a1dd306718b75b2e8bb345069b96abc118a0b031e6487dac2d669b458f358937cb5ea09b72d06923f42b6db345850eab614b55d934585338215c103e16cf1bc38772c3f9616b30bd987dace9660a1b1e64822dc103a500d34a582c7c4c22091ee2a2c5d9414ca09655982a9c15560a8945045bade14175d8945cf2282c0c6a42178704238291c2f360a5b06ad82f6c3c76095b718267917688af6454b7c834dc49bec244fb22f5915127265eaeb22c5a0c79921f39163987dac11d60ceb0b7585acc13661db30439833cc2bd61feb37d6829ac16161fb319d7b7ac3848b7b9f044185a0c799208c52d7a87dac19d609b70b59876ccb1bdb44584f69095c2e6e0d374022ae114799235d944226e116959a8939156c826dcfdb641a30adb6211679921f6b0b7585acc10e60cf30fd98cebccc418045bdcf8f324118a5af5247e87dac136e0d3f0b59879ac700db785850eb0a13af0b160f6f82bf61412120ce965c28299c10ae081f1bc389f24e965ab85a96b968eb970b1ed70af3831243cbeff052d1d82c0c1106168330919b2b3fb0b1f1f66c282add3b0b0a1d76c2c953c84adad8585819095b9b0bff055842a06154b0a091714dfb0a15a509a585e4c28937db30a0b27614285e9bb30b36a94d82881e5650a6574e4c2c5c5416329185126fafa143b6d918584008312418221611067c606162c9690850f256fa17190a8a8505818f3243ed60ceb057585acc3b6617b30ee58266c3e966aaf0b6293a5c62ae0c7106b18ed1c109208b53a8062a1640f242755942cab65ff61d28584008312413621db13e2f70a16848279e51a9085e1c108e179b052d82f6c3c764e20c642c2004189217690f6a8daa413621db1274b8765cfe0279e51a9085e1c108e179b052d82f6c3c76ed04d842c232c199690858b59826cc3ed6169b040d8cfa3fe0b0b0b2a398aaa3be0b15d50bb28299412cab3055582a9c15760a08ef045b9af2c175da70591df82c9c10ce63e50bd36ec163c625aaf4d82c2c0d2df21db6d582c245c3b2e179714df98f93660b0ab70fd79af2c15dde3058f188dba52c0aed052d5782adc3f5e0a1d771c7b416122e1d9714dfbb8e31a0b0801062487ab4135a15ad05d6bffe419020a810608828442c22) (ReplayFast.packedGroup 6 0xcab5860085d74188a0a450b2287915916a0be9050c858643c320aa7044b87bdc2e1e167705bb825dddc02c4b50bfb876b5c72a1de56648712d6181a0bb9069a87795d52aa95504d6856b56021c8b58600829258e6a09410f58830a4124e1f17052b8355c152eaf357a9c82f943fdad034d79ac7d5c3b5aa64971caa5d94146e09090ef2827b5cea9c7358f8f8583c3cbe1de7619a82d9c17ce16a70ed38269d266ab54905f2b8cd3266b16bf6bca78cd62d7efb255aa470cd7ea7217136e9a82f943c9ddd3584af85afdca6a15d706a7a6355564a80d504f6876b52ec9e5358b5faa4d5e26a0c970bab85a5c93c6f1e10ed6a9653526b16bf0606aac95df89f1358f2785afd31aa9f2504f6876b541a9c1358ed6a992541aa09ed0ef3ba3543c9dee358f22a18d413dad6350f0f876b56549d635d624a565419ce08e70babb7d930c6b15e704af87b5dd46a4cd70aef7a8d6113e0abf711a8577c3b5a64ed4aca858348bade2358b5fba0d42bbe1dad3276a56542c1a324f4272b8e54156615b30ef485acc3b661de70ff58266c93e69835065782f3c1a8a4296cc1adfde4ad2de8358aef876b4c9da95950b069bc5c649dd035860082924167298d50f5882ec43f620a290b148249c3e2e0a570eeb85e041082f5390b89b1f55f6aa0cc573aa71f562eba16bf0f56826b42b5a1dad0b6b8335c3eae50c50662bdb551baa0bfb04038301c2f361e5b06ad85e1c178e15c705dd8c1c4e24a4f64c6eac5d7410a616bf0ec68df043dea093d0bc387e1c108e179b042d8296c11761ebb0b6385aec12f61fbb0fe3821e418f21e79183882d642f260b93067185b4c1a660a130f198b6a41a71f6d58bae8214c2d7e0d514f4c9386d39aa1d8d1be087bd47b26093d632c85e1c108e08b50f1a85e6c14b60c7b046385b1c3f76179304bc87b8c13a60804ce6ac5d742d7e0bfb04038301c2f361e5b06ad85e1c178e15c705dd8c1c410f2b8e51dbd82e4b31ab089f746ac5afdea7217135592a03543b5a9b95066282afd81a9a0d5cbb2a362381ab16bf7992603562d7e0bdf66928239c3bbe161f0bcf833158c920a450b22a7c93aeab0be50bf2824dbceab0a490b5f858a5752a0a96fdaac24255aaa0b390f2285d94113e0c494dca8797cf3665a3b1e64876cc160616eb05859848c10e61ec90fd98f7648019ad55daaa8797c3c9e0be56aaa6d556113e9b94eaaac3314113ea9550f078275c3bce16bf4caa8257db529995585228591592a9a9558f07ac95392abd1550600829042c82a654e8aaf8554157ece54f0aac292410a616bf0f0a82c5413ee0a1f0f0f87b3d9aca0b2ee72ac30042eba095f532a828642c321e1962486995613ae16bf752a8339c17beeb6905f2a7c93d4abca5528fabd4e394ab16bf0b898779d5649b2558af383125a0aa0b390f228257d50aac45505a48245c2eca9c8104058282c2d661db3063587dac2d360c1b1e6497e4388ab16bf77b2aae142e261727068b85eddb949a8558b5f85d9c3cae0d5705afb4a93a0ab16bf6fca82ad42ece1e5706ab82d7da94a1f8eefcac5afdcf2a97650f588349c12ae0c970babb5e57ea721713559279e5612be1de76e32bd4e4157e16bf04eba1293372b0c0d71ca7ae5619d21dd5059385adc2c6e08b705db878dda529e3959630bea552b2a8d9552ca824dc3f1e0a77064b85a9c171e9e68c6cac2fa4114e1ef70efbada532b2b1e5f0b07aca934b2b0b390662bea543e3e08010b5fa3a5419020a8104088249c16ce0be75aa4a1345494a0be50581829142c8a1da704d38b39c93c616bf10dfa6c931d2b160f0f2fada5709a2a4a50f8182a0c13aa9765153f8245bf52b1ded0edb6ea56e4162dfaed4ae16e417beb294f54ac2f943bca168f05f6878dbe52b1f4f594af02258c91d2958bb4833a415d215d50f2faf253052b0cc559927f2576f8a179ede4ac292410a6ba15059cafc55fa2a0915058a8315c6d52090b058587c2dfe0a16b30ed9821cc3d9e1feb06758766c118a3cc9147c9adbc504649f30b8f8347c3f860b2f04189e2337e2b0a490429824742e3a15d71b548242c16161f0b7f8285acc3b660873061787fac19d61d9b04628f32451f26b6f0531927cc167e163f066187abc3f5a0d5104168b93cd241fd158600829243dae36a9048582c2c3e16ff050b59876cc10e61d8b0ff5856cc19d61d9b1e648a3e4d6de28230531927cc3f860cc321398c93c2d7e961504888344416220ce705d38279c2b4e0d4516848336c15b6179b042d879ec14f62084cb0afd4e596c2fa150f5b8d37d5b89fa15926f99bcb742ba2150f588349c18ae15d70beb8325c122e1de56044bd1254c921756d10ac29246d52090b058587c2c2d661db3043987fac19d61d9b53f28259c2cae1e9f05e485e3c196e1de50662a0054173efe993f598c5852d5209ed0af685c7c55520d1f0f0f87b3c5422c658c00af3f94160635a70f0f828744d0aff650b8f73f96d6de28f915548347c2e3e1ecf2a36b19634fcb93e50ff382f5c2b7e17b706a7833143bcaf5390b89aac9417be35a71554a604327cbf2e55d72b3795ea720ce70f0b87a9c62c20cc524f98aaa4ae7dcde58600829242e2617e574f282ec42f621fd7054b87d5c2b121e430662828749649e9e586008292503ca091106888305c17021dc9067387a9c143ad8e4c0f2f9b94149a6b6f134282c0dadca0a1d5b7282d3cf476173edb72ec6e5df89d6e58befb1924189de6e58b5fa1b94143aad88c372d9bcd564ac4e4dd72c5c9c1a2e1fb7049b87adddd720be57a9c7cb96181aa4a553248d69c13da6b6f0631927cc51f22aa90edb96605e9ca1e17051b87efd89c9f4e5e5b0a53943d4e66f2ca72c33152022ec916324713978c9266f2c272c360cd5b66aecdc72c7d147bc5d8e58662877a42e62720b066d82b6c2db63c81042485e6c10b60a5b04ed8271c8de9ff658436b4ce37ecb089f6bb277d963eae1f9f46d27bd96e7de1e17051b87efc2f7e16df715275d963bcef538cbb2c30042eba0c450522859143c8a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe375048485d95bcead6e5549abca53c6ebf5395ebabb6d524eaa274febaf79d575c9bd75d49abb8d3baeb17137a9c675d778eaf5390b89bb9d5a2ea0c0d05aea15d43bba9335549a824d5b2e985758b07ba5d5266a1e4eecbac5afde2eacfc4f4bac2ce4197e16bf4d5abc5d613da9ca4d8bac34d55269d1758f5fb79d43bbe1eb704738587c17ee17574f3a779d63b5a9b94cf3aeb125f6a9ee75848485f943d7e15e71630bf6d418928a75059c8583d94ea0857040f825243e92161f2690876b4f159ca758f2fbb8d314eb160f0f8fa89d43cbe9275eb72876b55b11a275e81a8313c3f1e0c97609a6f1d62ed21f690474833a43daa0cbf0f8f82d743f2616bf4dda827b50f6a15dd0eee8598c3cc60963050b820dc10ee2461048582c2c2d661db3046585c6c2b660c93043f8dd1c143a1fdf0ed69bdb42e9e0cc52fe28b71c96daa309063c96db41a321fc50bb761ed7ea72fbb5860ebae543b5a34decddac7afdea72171351dabae542c6e0b270ed6aeb957b6a85b4d1dac579d0b6aadb57edac5f955269bdb586248245c156e4cb2f6daf5d555269adb58b5f93485aeaa15e772da829dd052a1636f2daf4a543b5a179f6b72616d6100289b50b408245da52a17e50ed6aa4d42ead89b5862487b24121616b305b98762c2c961e5f6b5ab5d555d6ad2950ed6aa4d5adc9aeb58b5f8c5fc14ee1e7706629e4abad6b080105ae82ce5f56a17e90ff4832e3f56bd2950ed68577d356b16bf4be2824d59f89) (ReplayFast.packedGroup 3 0x8b70b0fa4cd4171e74b30bb285acc3b963786f0fac7b5c2d7efb550f5b85eddfaeaa9355592ac5d410ca09350af285b942e6e99250f9b65bd7f6aa0ab6f37ac7ac4124e0a570eebbed541a2dbaf584848275d7eca17130bf2878c43bd20abf697a6cbd63baacab4e97aea4d585ea1e4f0b5fa0a5385eb0b5d0b5f82ce43c8acf750fb4823a43daa15d52690a13d417ba0d67040f8357df92a1dad694a613d610020b5d065fb43d42fd21fe90f9382c5c15ee0cb915e78daa3a1eb15e777ba87ab4135a15ad0ed68587c3dbe09df7ddaa6ed3deeb1f1f5e4a6bdd63f5ad774e7bacb1842c1e1e5f0f8fbb8d3aeeb9d75043285754197e8774e3bae4cd4129d87758f8f8797c2bce1ebf0b0785afdbaea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1dd5597ab79d43baec7750eef60fd71bea09ad0ad682eb413ae0abf051fabdd41a7d8df5f5cab79d42c1e2c610af3afd942e26e6f56cfa8795c103e96f4ecfaf87d410ae) (ReplayFast.packedGroup 0 0x89f0f078779c12be1ebf5d7aa0fd43c8a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b47 : f 47 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b121 : f 121 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 95, 97, 106, 113, 124, 128, 136, 145, 193, 212, 215, 242] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 95 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 242).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h95 : (2 ^ 95 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h95, h97, h106, h113, h124, h128, h136, h145, h193, h212, h215, h242]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 95/2=47 by decide, show 95%2=1 by decide] at ek; simp [b47] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b47 : CertH5.Sinz.extAssign p w 47 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (46, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 46 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b68 b72 b96 b106 b107 b121


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2d700d743aba0d5c055d0ffec12b81ffa015d0f2e072ee065c1a5d052e80970717418bb03fe022e8217400b83f3bc37f81f3a079d0dce05ce80e761d9c0d9d02ce86670267700ce0f4e82ff41d380d3b0d4e054e80a743938193be049c089d004e87c703c740e3b0d8e058e80c743a381a3b814702474023a1e1c0e1d818706874143a021c1c1de0c1c041d040e800707fb41fdb01fe03f686fb417d807db877b037b40bda19ec09ed807b07bb41dda06ec1aedf82bb00bb439da0cec04ed0476c01d83eda0f6d03b60db6e0b6c036d0efe875b035b6056c096d00b6879b039b7819b069b414da026c1c6d0636c08d810da006d0fd607d6e07ac1bad05d680eb076b60dac05ad0cd6826b006b7c3d581d5a06ad0d56055680ab61cac0cad0256822b002b70f96039686cb41658065b0e960696814b41258025bc3c581c5a062d0d160516808b61c2c0c2d0216820b000b70fe607e681f343798179b01e60ee6837340b98339bf8273007343d9a0ecc06cd0d66c1598059a1ccd06660266e08cc00cd0fa683d301d34369b05a601a6875341a980a9bc1298029a1e4d07260326869360a4c024d0e268313037f702260426801343f181f1b03c60dc682e3407183b1be0d8c058d0cc68263006343d1b0746034686a341518051b872303234091a088c008d87c303c34361a0b0c030de1d0c0d0d02868243004343c1b07060306817f43418141b808307034181a040c080d800307fd41fea07f41bf5f82fd00fd43bea0df405f50cfac13e803ea1ef5077a037ae1af40af5017a873d033d604f408f5007a87dd03dd781dd06dd416ea03741d7506bac0ae812ea01750f3a073ae06741a75053a809d071d60c740475043a867f001d7c1f680f6a1bb505da01da876d60db405b50cda826d006d70f5a075a81ad43568156b015a0e5a832d40968116bc01683e6a0f35039a0d9a82cd603341d35069a814d024d7009a0f1a838d40c68346b051a011a870d41868086bfc1068006a1fd507ea03ea86f560bd403d50eea8375017570cea04ea807543da81daa06d586b502b5405aa1cd40cd5e04d408d5006a87d503d540eab0daa05aa80d543aa81aab81550255402aa1e540e5581950695414aa02541c55f062a022a8215400a83f2a0f9581e506e5413fa01fc1efdc1df8172a03950eca06cac0b28332a099500ca0f4af074a034a81bf43528152a0295872503254092a08940095c35f83e2a0f15038a0d8ac1628062a0afd017e0e8afc1a280a2a0915008a0f0a8385606141a15050a873f01057040a000a87f9419f80fcb0df205f280f943bc81bcbc0bc833ca09e50f72027e83b9606e41ae5057280b907397067202728239401c81ecb047e007e81d9436c816cbe03641d6506b281590259402cb0f3207328199434c814cb80990719418ca04640865801907df43f4a0fa407a5e1ba40f7d03be86df02e943b4b06d202d2866941348034b87a903a940d4a1aa40aa580a907294194a04a408a5fc01483e4a0f25039205be86c960b2403250e92814902497009201be818943448144a0225870903094084a08240025e1fc40fc503e286f102f14078b0ee206e28171433883afb8071035f40d8a1ac40ac580b107314198a04c408c5f0fa207a281d143688168a03458751035140afa09440145c3c881c8a06450d220522c0488388a0c4502220422f00220fc2825f402f83cfa0f8581e1039f4370a0b840385c3b081b0a05850cc204c2c0cf8030a1a7d0f420742fc0d08350a0a850e4206428121608840a7d004287c103c1703820d8282c1406083a0b068202828241402083c0bc1c080c0a1a0505020e0281016080400050ffc83fe01fe70dfc05fc80fe43bf01bf302fc0cfc827e403f03df3e0ef806f90d7c82be00be439f3067c027c823e401f03ef383de01de436f20b780379875e035e40af209780179e1e780e79033c869e029e404f30e3c063c811e410f000f387ee03ee40f721bb80bb980ee009f43b720db805b9ff0cdc04dc806e43d701d7206b986ae02ae405721cb80cb9c0970117200b90f9c079c81ce61b380b390e3e80ce074e7834e014e4127201381e39071cc347014720239021c041ce00381fd907ec81f606f660bd803d90eec817600767c3db01db206d9063e023e821f6007c1ad90fde83ef07367066c026c8236401b03eb30eac06ac8156412b002b3c3cb01cb2065903de0dde8296602581c59062c811602167002c0fcc83e640f30373305cc01cc876641b300b33f0ccc04cc806643d301d321a9982a600a6439320c980499c113001321f19078c038cc3630163203190e8c068cf028c05de80ef412303b7a0dbd816f066f434320a180219c383018320419040c000cc3fd01fd209bd03f40df4f82fa00fa43bd20de805e900dec13d03d7a1ee907740374e1ae80ae90174873a033a604e808e9007487da03da781da06da416d203681d6906b4c0ad012d20169075e035ee1e680e690334869a029a602681c690634811a021a7f00340fd486af41f50157a07a986ea02ea407521da80da9c0b50335209a9015e00d487aa61cbc0ea9035486aa02aa780aa072a4195204a808a90054c3e501e5207290d940594e03281d290694824a004a61e280e290314868a028a7c045038520c2902140414800a61fc80fc903e486f202f2701e40ee4837241978339304e400e487b241d90097bc0d9035920ac901640e648332604c808c9045e803207d2707a403a486d2406903a9306a402a48252402903c93f07240324869241490049200bd871203124089208480049c3f101f1207890dc405c4c07103b120d8902c40cc4f04c40f9e806243d101d12068986a202a2405120f3c1c89c19100912088900440f84c1e100e121b0905840184f874201cf4367a0b3c05090484c02103c120e0903040d04e0a0802090e04830201026080800090ff883fc01fc786fc00cf417e203f01df106f8c0be033e209f100f80f78e0ef006f10d7882bc074f602f01cf10678834f013c7f823c003c43ee20f7007710db8c16e006e21d7106b802b8e097001710f38839c019c434e305380138871c418e008e3c10e000e21fb107d803d886ec60bb003b10ed8836c016c70cd800d8814f43d601d6303580d5882ac405603963e0cb004b10458802c07cc40e6305980198874c41a600a63824c004c43c620e300631868c028c404621c300c31e04300831001887f403f44127b03e8009e86f4417a007a38774037440ba219d009d1807407b441da206d01ad1f82b400b4439a20cd004d10468c01a03ea20f5103a80da8e0b5003510ea8835401546095001510f28839401947878f038f40c7a1c500c510228c10a000a21f9107c803c8e1b9003910ec883640264601901e91074881a406a47c152005221c91064802488224600901f110788868f01c4701880e88828f40a20122300880f08838440c203423c142004221c11060802088204600101fe107f0808f00f870ef006f08678413c003c30f70077081b8435c015c3f87380338409c208e000e10fb0c1ec00ec21b610e1e05b0e03601d6106b081580258402c30f3007308198434c014c3c04c038c20c6102300430801861fa00fa103d086e802e8701d00ed0836840b40334304d000d087a841d40187be06a01aa1021e82a8020f4007b0fee015083f743940194381280228401421f200f2181c806c84164207dc0321e1d200d2102908248004843c4307100310868841440044387080308408420820002187f003f040f821bc00bc1f86f702f743b820dc005c10ce0c138003821ec107600360e1ac00ac1016087300330604c008c1006087d003d0781d006d04168203401d4106a0c128002821e4101ee0720e06401a4105208090071060c4004410420801007e07c1f000f021b8105c001c0876060d80058104c0806007a070740034086a04150005030e4006408120411000103c3e001e0207010d80058080c061ddc1d01068081400240700800f00838040c003403050001008300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c9053c85a443ef20ab10b65829cc17e53ea9843987eac3cd6174d0ed64eaa610e60a730fa585b2c79530a790fbc4b2a62fba1d831aa4492a610f217b905a2824e261530a730b35482a62b9208d104c04bca648121dea9b94c2bac701209ea9d94c79cc18b52b29935885be266531e730f7548ca611720b210b5c4b4a62f2a17f89a94c331410f12529843987b2c1909292985a68c4a63db60a869094c81c446413e298fd9875cc10e60b73044d8206c6221322986008860412913c298fd98260258530a49043085aec3db61e3a9414c30043fba35210bd887b6c2e7616c705ed82af413761e8704be829242f42164c92e4c234c70e2175305a98278c2e260c329764c20042fba16d9056c82cf4130222c9840d8f32616e61d729664c2f6c3d4e38709264c20042fba09810fd9875cc10e60b730fb98252c10361de1059e85c642d713d498f78827c45d0135498fc182cf24a9316bb0edd87b6c18760aa706538e1c419260b529324c252414921649050485bc41a513c498b5d82922589308b90fbc891264d620d4a9c24c58241a5128498ad28a64418a5204984398226a7f130c2b0515821cc14e6089b05f58c44267130d09054e829227b131eed16c4c2d443f6135898b7689626166217b09cc4c55f4157929898400823a42c6a0d2b0b95821cc3ce61fb305a582ae445131e6104708260259132f09045c8252c169608730f39877ac153631109784c20046a1231110ef58206c10e60b7304a5875cc5c11350984008226c153608730f3987ecc16962e0984c082304157126098fe18dac450412a098fee82e8c157a0cc30b6387b6c3f8d2409843982baa701308730ab9877ac2d3631109ff8c29cc13952ff1861d820ea6fe30a59062c8efc6157a0c3906a04cfc63e560d630ab985a6a5be316db0eed87b6c17b60b270f53887c670e20b529f78c30043fba22f1055e82e842d8e2c91052448bc618021fdd12b887a7410f23951055e8596411fa0d410b6d8776c3db60bdb059387a9c46e338710ba94f5c61a820a5106944d5c62ca215f892b8c7a744aa139718efe85c1252e3096106708260242e317dd069582cac10e60a730ef585bcc2d960b3d042885f0c15f134718694824c475213871846982ecc3b660c329038cea04138d3fb18fee82af477a23bb093d8c7b6c1a753bb184a487f74157a33310f638271c2c6215db05ed826c43ff61fbb04a887be4452136b192c882be24d630a730b654eac618b20a591a984cac65b220d409158c2f6c138d3cb184a4834ec16761edb0aed82eec3bf60d290bca857e25e6317dd0615877ac2b4a2b31860982cf266630c010fee87e6410b2353186a0894c6157a083b061d8771a62630c0104a482e8c11ba1db90bbd87dec11f61edb0aed82f6c2db61e3b05dd85fec2c76167b0b9d8791c43a20d410b188cf4277a30d3b15e8c7b6c2d8d33d184d885ec461a2095105a8834a413da0c090fd68218243a30c0104a482e8c11ba165118b0826c43f620c210598824c413da0d29069685e54135130d184a4826c4108a09511ba8c23541a51275185008214276a30b3d15a8c21cc3bd533518fd9821cc3ee53d518fbc823e43f86085092a8c924478a139518600825242d8e09c70ee387b6c17b60c3b069d85aec3f76083b1dc84f146180209490bbd823ec19f61edb05ed87f6c2db60bbb0b9d856ec77230d410524859242f8226909ec8c5dec3f712d918b6d8d6463db6177a92c8c5b2c73230a73064d4a646185608730fcd486461a521e79043d87f6c13f526918b788e9827523094905dd85fec45230d29046a8761259231edb0b5d4d2463db617fa9248c5dec438228918f6d82eea612317d9055e4824612920bd90b1887ee413623be104a885b1c138e1edb05ed85aec3f76391185248a44618120d289888ced842fb92111859182cf27c230c01069d85cec55021edb05ed85b6c2d8e09bb047d8ef84149216490fdc8208417420d409ff0c2cf45fc31dbd05314df862ef61db893f0c30e415793be18fee87d0c1a860abc91f0c20042fba0b8d0ec68cb842ffa09810aba82cf243c317dd059e82ff418a61793067287b8a55c30aed16c04cb862fba1fb30eb9821cc16e61dab044d8206c3b1a096306b185ff4177a0b3c93b0c5ff416793b6184b18358c16460bc3059e4f5861a822d6185ec87ee26ac31edb0b6d495862fba098305c182cf262c309490b2885884136216f10498834a274c30d290634826c264c31e490fa9856742bb92c618f2487d4c2da61ed30ae44a1863c9216bf0bcf857227f430c0112d085924137615bb05ed87f6c2e7609870fd887f04169925a1860085f04184231a18fd88ac8416993ea184a487ec42f620d510518834a255430c011f9082924137615bb05ed87f6c2e7609870bd8876841a993f218600826842f4227218bd8835345643173b1990c2f6c3d0d23218fee82d0c3c860abc9a90c30041a7616bb0bd882684149121218b6d8776c3db60bdb069d85aec3f76322185248592412921fb10bd887aa418d20d289410c5db43f860d629010c7bb43eea0b4c97e0c7db41486158c93e0c30043fba28c10f6d85b6c177616c706a08870410f229c18ba18250c157921c186008252411f60cfb05ed87f6c2e7615bb05248592413420c0904d887aa41a5128c1860085aec2ef60a49043c876e412860ba11ca08350266831e090fec829243b7215bb0fed833ea72831fdd0b6d820ec3db60c3b0bbd8771c10f21743055e4a906180216db0b7d85fec1a821679051c858c43b0928418f28827c42c921fdd0b5d87aec3db615db0b63858ec157a0af50b104b606180209490bd887ec43c620d3110c0c79441aa22e8186a0834a43bb63a8185ed87eea55031fdd069d85cec3db60bdb0b63823ec10f21db9058187d0c15793f018fee8234c2d8615c30efc856ba56030c0104a4824441a2209b09680c79cc2d1535018f24834bc3d5e15c89480c7f742db617db041d87b6c3fb60c3b0b038281c3b8e09c5055e879f4114934018400879243f660c8b04c0830fc2b91) (ReplayFast.packedGroup 6 0xc6b0439855cc11360b5b1b9c8798a426b15dd1d1a82bac6c6b1f4d043987eaa746b17dd057585bac10e60a730ef5859ac167a0bc306164a0d6129208d30b2887e6410f21f7b1cea8576c2e2a0c950efd857e27bab1ef90ec24b75610f21fb90bec8ccc273ab0c010bbd823ec3db60bdb0b6d82eec2e763c549d6ac26d416a52ad586a08cb562db61ddb041d87b6c17b60c3b059387a9c3b8e1fdd04698b7c470e21f13058985d4c66ab0abd11aac278c18653d558fee8234c2e8e16c7055382874157a38710589821641866087904f1833ec2ea622558fed8229a78ab0d411e4c859441361245596f48350270ab1edb05ed85dec3bb609c7043c8de561a821659055e4ee56100a1f3504d84ce562d8e0abc91cac7b6c164d3d959e4c826c25b2b0b450fa2858ba4b2b1f531ccac2bac532b087310024c656764a3d1490cac79243ea60a5d1a5c4da5616e6098a934ac79242fba15dd052e8572419160a8b0b45821cc14e61e730b0d8226c12d617eb0f31895843d7a1ecd0b21857f413593d158bee87d4c198a3aa50aee8297413a61ddd10f287af43d9a25e504398586c702a09550b2a87dbc3d3e15e514a24e05677ca28158bee82cf42c860beb0ec9829cc11b608b29df2c5f742bfa09fd1392822cc1ad61573056d497962fba1e6b0ef58e214135921e58400830043c9209490bee8798c11360c9b054d85a6c10e60a730f39855cc3f660c8b0fa587aac3cd61deb0fad85b2c2ed61f2b0ae4895842b5215d105e885ea42ffe09810fb7829e411660a1505a08a51413fa1e9f059e856f4113a17f505b2826b42c6a09cd054a833e42b5e39a504a8834a417761fbb0f6d82f6c2ef61ddb1eb04969617b20d409cd2c3004618a17f906a0857ec17b21edb0bfd85e12754b17dd0f2d8256c1ab608730539879cc1136096b0bf58798c3d7a0b3d0afe857744e4b1ecd04d64ec9610020c010f2485f743ea60ca3059187c8c2f461ead0fb785774168a0a5d04e98796c1ab6175b0439879cc16e60a6b0b3985fac13162561059e857242ffe09bd0ae882854105a09810f8882d04172215af1862884141a8139c58bee8560c2f060b3d0ef582fac10e60a7305758226c12d62cc50f9188d12598b1e630aee87b343bba088d04d64c3162db609db0f6d8576c2bf61ffb1da2c5fe43c6a1f8499a2c21cc600923458bee87d4c2f0622e89aa2c27f4116525458ff0828042fc129458eec82d543f72360505c24b9163ea60c8b0ec587aac3cd61e5b04e98f11610021e490bee877742bba17ad0446829742bfa15c906aa87ea42d4217f495c2c20042fba15830bc182cf43bd6081b043982dcc3be61d73055885ac42e8226858b3082602750b15dd05e6827343cc60bad1642c8fe41135348586aa822ca490b26050bee4e2162bfa0b3c9442c7924440a175b0aee82dcc1952098b0ae44ec1610021fb30fd5879ac1302174d0b90856b24a0b08010f24833442da220d89082c2f642f0a1fb91b02cd6442ff526058ed68798c2bfa1ebd059e488163ea63c0584b18b0163e4609d29a02c792417ba38058f9482e22500b1f850fb74c0163ea620058f2d8274a7ff3164d05a687bd43d0609631f548226a67f33b790f5848fe610e61e6a9efcc25241a8216db0eed87b6c17b616bb0fdd8fbe670920a48977cc300412920a8704c387b6c3fb616db05dd856ec72220d40927cc7ecc2ce61d730439879cc16e6089b06ad8206c46d13b79849082ac256f308010fd98796c1302236904908ece24af30c01047a85f0462f30b4d0b248f9e6130e1fdb0add4d9e62fba1f5305728c16410e6094b06958226c2d720ab906b18258c2f7a1ffd0bbc82cf42c6a17eb0f998f0e257730a8719dccd5841a8123b98529876f410452db98f06835026b730aeb04f5821cc2ae61deb0f2d85a6c44712eb9860082a1c3d0e1edb05ed85b6c1776173b1f5083502697315c904e98262c16e6175a985cc8a24100120b98ae48fce65a0217ea979cc5d041301373984518274a4e730aa50b624ece615622b398f4d82dcc101523398400829842ec209809a9cc22b4169a1f870aed85a1a6273291106a0484e62f0e28911e4c4b8e610020b6106308260274730ae90f74834a264731f330b1a488e64ac223689e1cc79cc1ab609d29a1cc30042db609470ba3835042bda09090f06830726fb31dfb0aed87dea77b30d4d1cec859b267b30aeb0439877ac59522f589aecc76243ce6170a9ceccc4a4188d29d9847d87ee263b31e9d0af48fb6655422fe8976cc2bac13d626d98439855cc3bd61e5b0b4d88da279b31ef10b244b36618d20a489a6cc300410f21fb9062c87f641a8120d98ae48224413012f598bee87bac13d61e730ab982d2c2d360ab90b5c8358c12c61ffd14acc5ef41679315984058d16242b308010f24877ac2fd6081b0439879cc16e61df30b45875cc68b316b10f58832442d2220a8982cc20042fba1fb30ef58796c46d20a9b0f3982d2c2d720ab9058c85c6413021ed9059e4a66615d609eb0439855cc3bd61e5b0b4d8ea6659522368954cc57242ee20b88914cc28342cd93c99958c8252259330949118c878c4141a166d06238291c3db615db069d85eec5b022b198b74827a41a51231986008252444322d810b74827a464520d2905dd87eec3db60bdb0bc38776c115a3219847a8350244330c01069d82cec3db615db0b6d87e1c1a822019847a8794411592fe98600884847f420d409df4c30042f82082111f4c7fe42e6a0bf896f4c7e6410f135e986b18258c2f8626e894f4c21cc3be61eb090f4c2cc43f093ee98439877ac3cb623689374c5f743ea61723045188ba6167a3ce984e985fac3ce60d5a9274c79242ed21f690ae44c3a61916168b04c5821cc3ce60b73044d85fac2eb623698bee87d4c1ac609630be18e5a6167a296986918274a62d3087304a585ae27cd317dd069587cac60d208730ab985c643bd6169b059e85c8c12c524698b4a834642c6a3069869585cac10e61e730ef582d2c595208b895d4c21cc1a5533a98f248322c3e96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df89ad1c7c4c157925a38b0682af273472ca91f11877ac2fd6081b0439879cc16e61df30b45875cc6c4522a38f83856d279470c331c388344c16a524a38fee82af46dea3a830b634828e175a09ad1791c32842fe9372384a48234c3e2a0c95056785b7c42863d3d05ec87ee46c0a1d849491c5e0c2b060b3c9091c576c3f0d3e23965488b244671362391c185ac24c472ca905e74e88e418617dc9511c5f743baa24e9064582a2c3d1608730539855cc113609cb06658ebb418f2397093e1c30043fba0abd1b7a85b1c138e1edb05ed85dec2bf60a870f1382c9c3df61ea7043c87ee43cf238710bcc87e842ea6094d06a682cb42e5a0be30fca85fe24187091b044d8798c3d7a082293a1c21cc1236082295a1c234c2d8e09c70f6d82f6c164e1ea71c388a50e18660b1305a94850e2e7622831d8682f6c187229d89d21c7f7417761fbb173e87b6c17b6177b04e3821e43f72085913f04810e19d216d11ec18226c10e61fb3064588ce4470725050f584f60e440a1e5b06ad821cc3ce60aeb0b398a21446721eb09741c2d447b29368385dd8b9f475071edb05ec8f64265071f1305a948a0e3fba0d3b0b9d87b6c17b616c7047d8abf4157920838bee87d4c3cc626950f5e87b34167a248504fe825ac1ad60a730ab98256c15b6348504e94840e3db61fdb05538229c43e12603844d821cc76092a038bee879942c2a0a1505f2820542eee09cf0b8f857bc61720ab90b5c85b6411320b3c9dfec5f74440a0d6304b18796c12b61f230591821cc14e60b3d0fcd85e6c3b7a1793052985d9412252afd842c821e265fb1f6b05758c3f279fb0c9b0b4d829cc2ae608eb04f58c3f62cba15dc907ec5a843f513f7d92b08294c106a220493bec228c12aa088495bec252416a20951043f8317c1a51357d84bf8597c177e0cbf18becf2647b11217d8f7687ec27cfb3c9915704b9f618020bbb0fdd87b6c17b6177b0eed8915278fb17690fb4823a4680208730fb9876ac2bc2098c9fdec93a43bb92fbd85e18bcf26f7b0a350eee49ef62d8a08249ddec226c2d3608730ab98322c13d624e905ee496f63bba17dd0575827ac10e615730ef585a6c167a178305e18298a657b0a45165e48af6197e0b310b374b2f615d625950439825543e961ecb063c822127e7b239505dd4bcf62f060d629b9ec5f74116608030bd64acf6146a24e9184e8258a7a7b0c010fee8aeb4506a2a7506a0834742db609db0eed85f6c3db615db05ed87f6c2ef615fb0f838591c184e1e27059385c1c148e1f470fdd82e1c3d4e0b47043c87ee45baa33310bcc821643eb20883041c85bf419060a83192e8b3744dbb0d6d0bb6876c42f620b51062f8f26259bb09491cae88374473a1d9f1bae82f7a41bb0949066f875fc6ebb38711e4c826c416a2095104fc823341a5215b504b4825b272bb0aad067f82e8c11ba239d0ecf8f264136217b105a88ce7264bb094905d182374161e38711e4c826c42f620b5104a8827e4119a0d290ada825a412da339d864e827b2473b08d318ce82d44136209b51e4c88ed43ca5319d84a48234c119a216d104e8574c17a61f9505d98f2642b6a16d50af6825a414d2091c944ec21cc1a15309d90248322a413b0ba30f118a874155a261d0f0a82f9c10de091f052283154723a27ad1e5a4e476174608dd05b4823a42f6215770f4e827b24c3b387105f18794a543b094904698c3b4483a0be71bb685c5a483b094904698797c51da2eed0699830cc2e2a0c9504378597c18be17f90522825542cda16ed0f8887e7c2d3a3db50474855da5ddb1f5314b68beb475db17dd051a893a43cc609630b4587af43ce617eb059e4a3b670da3d6c9876c252411a615d7069b8ddb618663c991286826c42eba236d84a8834a27adb1f5304e98feb42eb6369512744a5b63ea62995044d485b63c921f530ace8767416be1fbf0f6e8f264746a1f1104d84b1b6177e08bf0b76859b270db08d306998228c10de0c329fd6c7d4c5f5b09d31bd6c796c4f5b08731dd6c2bac3bb92bad8600825243fba08d304ce85e743f3a085d041985a5c196e084f06af828fc2bfe0a290ee98c1342ef61f7b047d833ec66ea1edb0aed82f6c3fb61dc30b6d832ec2df617fb04838311c2e8e163b0efd8249c3c8e08a706a082d042ca21f990ed8826c41ada0b6904da834d43e6a15e90afc85bdc3cf2254d14fa8b1342d7a210d0ebe82df42dda0d1d0f29858843d7e0b7114668a73412461ded04b64a736100217dd0f318298c106a1583059e877ac1036087305b98342c3ae634cd8ac482e241a4209809466c20042fba089b054d821cc3ce61fb30ef582eac13020b3d04b08560c3bea1d8c92a6c7f7414460b2d1b7a858842fb208450b8187c0c3ca60be305928247410ca1f089626c2e8c11ba29f504f6832744219304d860087f7410f21fb916ea8ccc43f321f59041c8220c15060c830bb7835042d3e0a45062a8276c2bb60abb052387d1c12da097f05b68328c5e1a0b51043f88bd43cc6089b043987d2c3d9622b49786c26c42bd21f09048e4ec3618020d3b0b9d87b6c17b616db047d891524a1b1fdd14fa8bfd411061fb89086c30043fba173d042c8e50410f20d41047d833ec66ea165105ed87f6c3afa173b0453826c47feb09b50ba94bfd618021fdd1b7a8a7d410f21fb90fcc82a0c1a82096d04ed8576c148d29f585d187dec66ea15db05138788a6deb1fdd199882af410f232f59ac885b1a45eb17dd0ee182f0c66ea08790fdc8b75466621f59041c85dbc2dfa169f05228315443693375860085dec3ef608fb0f6d8576c17b616db0efd85cec1a8216510fcc8ee524ceb1f531d3acb0143cc52a75860087f7411a6283506a085b6c3db6177b0f1382c9c10f21fb9199885e6410b20c8316f88354c476b0bd305f14f6d62fba2135159a8f2d410e620b505e1886d6167a26e905f585fac14e61e7304e58232c456b0c790b824f2d63ea61f4b0f658796c18f209d3045185c12416b0a6b05758226c105a1ddd05468358a566b1f530fa687b343f56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c049f7dc79242fba3f891f148ccec6222089b064d82a6c2d3608730539879cc2ae60c8b0ec5879ac3eb6092b060d82d2c2ed61f2b1fdd899ec167a0b2314bd8bcec2b91297b8bee8ddac1aaa20eb04598300c5911267b8400879245e7615c91bb587c8c1aaa16351075899ac13020c9918b5822727f7739bb05e18bcec10021e490ae48ddac3e460d551075822cc78b609809cddc5f74167a1e490bee82c8c12c6089b04398322c3cd60a1b0fad8dcec59120c0305018bcec2b9217ad0bd4822cc6ed52f3b852e857726e771ed905fa8580c3fc6376a999dcddac10021e490bee87c8c46d609630aee8226c19360a9b0b4d8297410e60a730f39855cc19161d8b052587d2c2b961eab0f3582e6c3eb61773042585b2c3f96092b0b358306c2b36170b0b1582eac2ed61f2b0ae483554116620eb04c088b6c17861ecd059e8200c135922db8f2485f7478b6385b0b8e8b56c107a0a131b9e8200c15c616c505e8876a4135a0a7904e685b3458352d5b8bee82cf43c2617f50eba82d942fe217ad0b1a82f4465d609d90f4c82694178a0a7c9e2dc5f743fc60b3d0eba8b3aa70b7080112cd823042d821dc10416822742fba158d04fa85ab4167a1e130fd4832947bd5259b840085f7476361635104d820f41426373d040182b8c2d8a0bd104d68227414f216cd0ac68e7cc3e8216250aca4826e2fba0b3d0eba822747bd61e129d8dc5f7417aa391b059e875d414fa16e304b28784a723708010bee820f414260803057185b1413ca09ad044e878942d9a1f410ac64b06e10022feb0460827043d120bd5047282be413312feb9cf98afac1512168905e04afae2c6a15950478858927bd71e490b1a8cbac3d320a7d0fe282f144dd60bd10ed482764134926eb8bd68ea14191a0bc09975c5b8c2b2a1699053e4b3ae172615930b1a829f43d3216990aca483ae100215d1107e85eb26ed71f5311b58274c622220490f2d48dae3ea61deb0bf5821cc3ce6089b06ad8f01262d708010b5c822e41642366b8570826024cd730b90b5c8d9e4113215949135cc2e42d713c6b8fa987a0c738a37ab165485fac3ce60d5b16714feae3ea61fc31d3a4deae3ea62f7304918328c3e460b230bd1877741a3a2a2b127985af42bba219504e98256c14e60b8b0b25828ac2f360bcf1055828542bca0c1504cf857dc2c262c8a9055cbcac3e7e372a9795c5e3c5795372b8fee82d3c2ffe1dbf0477833147056161316458267c3bb21fb90bbd87b6c2d8e17c7055e858342d2616829515c7d4c79d225609115c300412921e7104b88312418ad382b8fa98274c3cb60d5b0439879cc16d617eb1de5c958411392bcb8bee87d4c132624f30b5e856f4600a0873056582dac2bba219504e9856a412b60b5b0539855cc1716164b051585e6c19960a7905e782854107e0c0104a48d12c3ce209710f14824a4136e08d706628b92c18920c570b098b22c6816244b0f6b4b92e3fba16bb0add87b6c3fb616c7067d82af4589717d90fdc4d12e11fe384a9225c77643f71384b8662822742c262c8b04a487f7411a6298b0bce87e743d7e176f0b4f8818c3bb20abd197a87ee253173e8b043782b9c71153e8b95458d02c71161fb90eec8579a55170949046983254528a091e9645c200414aa0b6511794e22e18020949196a8a7cc79320d291a05821e43f721f591f058942c1a821fd91ef985eba4a171f99062c858bc175e1695047c4f82e3fba17d9100582af42b0a16c715a187b6c1766085511514d02e3fba177b19a987b6c3e2633949005c30043fba0bd90bec83504157a0a510b6389ec413613df3852a82d942fe20ba492f9c320c157939f385c8833e253e71fdd05dd87eec18f61edb05ed830ec164e09c704d38d38a45e717f105d287ea4114209d89279c5f74167a16430ef5821cc2c353f7385ae834a25ee72c730aee4ddce2b660c3293b9c3004666223731ca08b98a46e708791bec857e25ae71e4705ed823ea4ae709e30589830ca52e70c0119a98b7c410f21fb90fcc856841a813a738b638ad0c3db60bb3059382d4a58e717dd0fa98f84c71c6256116d98274c3cb6095b0439829cc1136096b0f3187af4710a272496d9c2004180217dd0699877744d2a0d1d0ad48355452261f5105e885744792608730fd987d6c130208b305a085f8c13fa0b3d0b5e8f8cc3e5e08e70bab87fdc2b5e174f1a09826bc165e162f16ca828545be233531eb04f8ce179e2d950600825243fba2bd310e9821d418ea1617061b82e7c13be1e3f04a682a1c3d0e1edb05ed82eec2e762a9295e9c30043fba0c19050c87c3c149e1e4f05a782ee4142a335290e9c300412921fdd046e8f54c60a609710eb8878a4125209b705db8235c142a33530fdc85f64157a1ec70aed87d1c158e1f5d050e4cd4e2ef62103067d4f54e1802094905888765c3f2e0ae7050a8a94c56022e538b9d88a0c17b617d914ec4a94e3fba09b5069a82d4c164e1edb0bfd85b1c61221d849829c2bfc142a3b931cc987d7c6e46086e9dc9c252411a6179d0fce87bfc2ede1ebf10318928a73271fdd04698da4c2d861ec30ae18c6526d2709491d218850c55270d291949cf26412a209b09e49c5f742c36089b0f3187af47029289386008252412a20d2905dd85eec3f761edb0aed82f6c2ef61ffb0eed8350417b23dd505dc4a44e4106089b04398b9127c271f530fe18798c11361ddd04398796c4d2a09d306aa8e04a682738e312b0876ba702708010bee87f0c3cc6089b064d82a6c10e60a730f3987ecc19161d8b0fa587aac3cd61f5b0b658786c788a08b305e88574413fa0a7904c08a054172215bd067c4b38e580a38e29a71c2af470e232829c71c77ac17d617eb0439829cc3ce6089b05c5826ac12d6168b06ad8798c100217dd0fa98274c788a15dd1392857f45e452e638b28835026cc71eed18ec4998e42863d889d31c958459520a2e9931cc2e467b12263860087f7440420b4d06a682af411ea090d06a04818e2fb21f130b0687ee4103a177b0f6d85d1a67470a23042c821e46fb2) (ReplayFast.packedGroup 6 0x87d0f508bf047f0d206f8bee820f414061ed9044b8faba775f0c01109085ec41a76173b0f6d82f6c177609bb14d7c29244c921e0906a04fabe14f226af0b9b8fcba4d5f08010f2482c742b1a0ae30ee0826042eea0c710b38877344c120a2505cc4fcbe100209810f8c87b8c7f0d3b2f8400879242fba0be919ec82cf42bba1deb05f585fac10360a5d0439829cc3ce60b7304a5878ac1a560b8b0b45875cc157216350ae48989c130208a1055087ea25f9f08010bee8226c153608730f39877ac16960b3d05f485ae24b9f1e490bee82f0c1ac6089b064d82a6c2d3608730539879cc2ae61fab0495859ac16961f2b0fa685ae42c6a0c7d044c820b41152159493a7c58d4769f0aa90b2e4ad3e12f615fb05ac820127a9f17dd0fa9877ac3cb609d31c238ba9c2e5617bd0f3982d2c2d71264f8bee8ed44471d2a4f84398796a649f0801050587f2c63ed2c4f868c85a541849244f8fee85aec4e1e2ffb0f6d879f4128e17470b6382af41a1a338f8af685872471f094b06958246c113616b90b1a8358c2ef2082290c7c3004129216c704e38771c3db60bdb061d85aec3f76083b1a47c59241492160904848c23e4c1e0d289047c30242e620d689787c30047a9209489387c7f742d761dbb0f6d830ec2d8e0aa706538e1c416a625c9044982af2421f1649052482424401e260f8b7883502741f0949069d85cec3db60bdb05dd826ec79b20d289c07c778c1579280f8ada87e541865200f8600825242c12090906948cfdc1a812bf78f628319267ef0bbb063d8a7cc3db60c3b067a8bb1a73ef2527055e4a7de1142098098fbc3094144a09c106784bbde10e61fb29b7bc35846cd526f7846285bb463b223210f218e5443c6228289a7bc5bb4118631d89c7bc7eec17b609c716138e90a7eef08010460856626eef08010575827ac10e615730ec587fcc3f520ab106908bce272ef0801055c8230411712177859587cac5cef0a730ab98346c2d36082306b14c9de2cf20b84913bc76ac15d61e8d0ae682f7248ef0aa104c04e1de10121e88943bc21841a81307791948200240ef2b6705b485da43ed208e90674877543faa0c351f9b8358c113608730645886dc172e224690dbc2004756e088106408565c55ad3ab79e5b8295c1a1e1f8f12744f2de100230b70beb8567c12021f011a004c2de5dae175f156b4fcde3cbe08010bee8c0dc3d020be90ff48599c14ae1f8f04a787804187a24e90645821cc15e60acb0655829ac15d6089b047c8798c3f221f2310ca828b43dba0a8d05ba4c0de100229d7040b85f5c187e0b3f048087c046802087305358226c788e1e630f918865253af3ed70acb82e5c55ad3ed7867f8bb5e55ae1eb70b7f8e39a75af087306454ab5e3cbe22d6996bc25d4130122d78f2485f743ea63ee7068e82b744bce099d0ece82a5c3d2e08b7055b8313c16be163f056982bdc622e0d630f3187a0c19460b2305b785d14562e1dff0b0a8c15c59523b67059e85f3c2d7e16bd12b887ee42fb23ef0982bc20042fba1deb05f585fac3fd6081b0439829cc3ce6157305b982bcc15960a6b0b0d828ac2f3608cb05e5875cc5f0e0c2d0be6829e413021f9104de82a3411f21e210b2182ce41a320ac50ff78584c718e15a5054f4ac5e4ac20b1d05c1877ac728e087317c385f3419560b74988bc5f7411360c9b0439829cc3e961e6b0ef585bcc2d96166b17c3830b42f9a34010fc88af9c14f208f9063e82cf416460bf51b934af9e19461dd105d648f9e2c920a4904f88d79e12120d4092f3c939c10021e4905088784479cd3ee79173879242fba1f530ace8767448ce1edc9173c225c49cd3ce795c3829ac69cf08731bd34939e2e6e38e78f24857241916098b043982dcc1136175b133a4ed9e524617dc95b3c33fc7ccd336785ee88d9e6652170a9eb3c2f8417112d6784c482e2416ca08089cb3c7994102a0a0f10b3c7dc410493e6793338567c187e23269333c79242fba1f531593856743b3a1f8f19308919e6e5216eb1fa3829cc137a166b0be64be9e16ca23a69bd3c7d4c3cd61e5b04e987c8c175923a78400879242fba17e9040c8343c3f1e15c9052a85fc413492ea79c238b2a467e126a7864985d542e1216649953c30043fba0b45043c87ee42fb20bd91bca4a29e17760d289853c201c120e1ec504324bc9e112e2d269b93c798c590a09ac9d93ce8e412912b278f2f88c9a664f1e9d055f48c9e112e36271693c7f7c2e6e31869293c234c194e09a71e514c49e15221eb09093cd89c630d3e27861d8771c46413627911387d4a4c4f0b190f8c85652544f09650b4a858d2444f234705754f09e134a16d69613ca7043fb934278b6d83502484f0c010fee89f0410f215810ba18e544157937c79263830b24f8f2d6116ea4ef1e18ce0c1505b34cf1e13ee16150fff4f71e14aa163496e3c5aec3b761edb061d82a9c194e237090e3cd31c2c913ec7919c85ac25d8f0a8705938269c129a38710ff682d4a458f0bdb0b9d4f31e2b0e0c3b057d4d31e677216ba9263cc2a4193538c786008cb54548e09f106a04fd1e2fba0aeb04f5821cc2ae61deb0b4d8991a468f087304f58796c2ae6169b1d3a4e51e2fba0a6b0b35821cc14e61deb064d8991e167a0b230f314a91e1a123a869923c5e9413c922478adb8b182788f08010bee82ed43f6a17cc9c23c79243ea60915068a858d27f0f1f93044e4be1e100217cd0f60830b2770f0aa706194ae1e10021e4906088784418592d878fee85b1c2f8e0abd0b0685a0a630f1ddd164382e3c78d52e8784a385d1c2bda0a1c9d43c952418912a8786498cd4a650f3c870fbd48a1e168a244a9e43c576c3c0d2c8791b58b7ec510e0b8f1f7d4a21e3ea609d505c78fe247c52333b188885b941aca0ae5044d82a6c10e61e730ec5879ac17361e5b0fad82eac2ed609d30400879243e4608b30aee829742b9220eb04c0822743c260ae104ba827d45f812ffb8b5d876ec3db60c3b05538329c70e209529efdce54477c12dfb8fa98322c1316087305b98226c2eb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15ed343082af43eea1de304a687fb41aa56861846e87c4c2c1a081d06a6833b43eb97fa1b39087f72bf433f7306195be8612921fdd0f89830e415060839040e858742cd21f08a5d0c30043fba08d305d187ae418b20a5906a082af42e1a1f1306a6820745b0e0ced04d98768a93430c010fee95a848c42387105d982a9c56861edb0bbd96b02ad430c010fee82c9ced8208a6ad50c2cc43b616aa18b0a83054145d72a186008252412220b110bb387b9c11ce1f450bcc8765446e564a18fee826d42d6a3b2705dd87eec3db60bdb0bbd82c9c138e08790fdc82d4c96021752ab90c23f415796721ae90826d4764e0bbb0fdd831ec3db60bdb061d82c9c138e7ec0ae90d9f0470e259c121e087f742d760b2726e085d4c3f760c7b0ef18578c17b60c3b04e38e7dabc431ddb1664967029c43387121105d886e5025a80ab10c5d4c7e7a3b26a310c5d4cd6026220ad10c20ec1a816a218524859242c120909178758886bd821fdca110c234c16a6175305898578c1865742184a4878a4125258c0a210c863c65aa57c13410c5aec3b762dc70f6d830ec154e0ca71c389bf0616a60b133be0c7c4c66a957c1908783002cf830aa70f538269c3db60bdb061d85aec3bb60c7b26e050f063db60bbb0b6392b049b830c0104a4829242c9209f10f788c4e2b3831fdd0b6d820ec3db60c3b05938771cfd8360810ba957b0616a617530f898e03aed831edb0fed85b1c19f65ac0bd60c8f9c18015ac1843c8dfc43f714ac18edd830ece10152c1851785ffc14fe0b7f06628f84455c14cc18ef585fac10e61e73057585a2c7f7958c184db82b5c176e222b0b5d876ec3db60c3b0b639c202de8317dd0f7e8d512ee8309e50b1a55d06100217dd05f487fa43c023d50b5a0c26542d221f78b9a0c20043c9217dd054085a0418e20a71059e85624513a1deab2a0c5bec2ff63276bca0c5aec2b761edb0fed85b6c19f634d8b0a0c319c3d3a1796bf20c5f74167a08230f7e8798aec8308570f4e876dacc830d3b0b9d87b6c17b616db0b63823ec654d52419d218850c79322d80be20de1042aee16f7043b823dc18ee1f7710a18ab82f0831e9d051782dfc11de1daf05ff85b7c14fe2e53157057e063c921da905d48dddc2d61578184008fb1c46727f0111cf56e06589624a2b5c0c234c2ef608fb0f6d82f6c154e08871c388a03adb03558126c0c5a6ceb0315733980556063ea60d6304b182f0cb8020d2304e98796c1ab608730f398266c3f3617eb10f053a0610021f231bd3822cc135a1fe3179156a063b7e0a9d0afb52a06664e0cf6b940c5a74193a1776b140c5a7419ed42818400879241122172904c087c84131154818400826243f520af10500820c2d1030b8d05de8358ae1031fdd16e3982062bc61de31cfb5fc0619720d650450857629e0333d90eee5dc063ea61e5b1e5a91c0612aa09d2bd80c2b0413015b01855e9ac062bc62b42a580c23f44be5730184f587772a60308010f2488564920223690f2d8356c2eb608730f3982dcc3be6167304c58d162920308010f248226c3d36087305b987ecc19163158a700c7d4c52d20962ab00c79cc6a7d66018fb089a128c0317dd0fa98358c12c62fbd2e008348c2ffa09d31527889dab80317dd059e930064f5a1deaba00c20043c92089b0f4d821cc16e61fb306458202c51fd50018506878c44e41400185e18e5a27fff307704c04bffe6f8e0d629bffc79242fba1f53127f82f0c167a09d306918258c19360a9b0b4d829cc3ce615730b3585dac13d61fcd052e857243bba0d55045987f8c113924ff86b18931c105928ff8f588f9fc2d6120ff84a482d3463420a870f43825443db60bdb05dd85cec1a52357f869885ec24aff08010f248f88c7d8e1eb11f3fcc49c3d2220a89b3fc2b446b3e15dc9d3fc5f743dbe28611f9c82cf278ff1f5304e98208c3cb60873048d4a1fe1ac6296d0b2a89cfa7f7f1fdd1adf87b6c2bf60a87040282d342c9a157d0b068a8226b7f1fdd0ec385b1c199a08ad1a9c87e1c108e15db061d85a1c17f6164d04028583473112cbf846982a9c174e37729c5fc5f74487e16b90bde8a77a7e7f0c550b1a4bcfe101a373f8676859324e7f1e490b4d8f3f42ae61f2b04f58b0fc2c69353f8f2485cac19d61eeb0b1a8ed3c2bb93e3f8f6d8ee1a5c7f24e91b1fc7d4c13a63a3f8f2487d4c3e661635197e8b0fe155215dc9a1fcc27c1915243f8bee8252c11360ab90ffe8258a7fbf17dd12748acf419161ffd1b4f4af7e3ea6217714ef8208c708e0d2314ca8246a73bf179506944a77e2fba0b3d17e7877ac4e860d629b6fc252412620cd5069485e542b6922df8b758b9dc13d52cdf85ee8eef42dd60d6305398346c104520df91908271c431e0bdb0fdd8ec9a76bf2123059d4ad7e171a1d8d0f508770413012d5f9b7b820026abf087314af4957e67b20ae11b2f4a57e2fba091b044d87e6c47720d629b2fc200415d633d904398ce7a64bf0c010fee834ec16761edb0aed85b6c2df616c70efd835043cf20abd0ba887964144623e899cfc35847851239f85758ea7c67b12d9f9190835326b3f1e490fa98e88c15461f3313a74867e5fe20d409f4fc2bb416a20bb09b4fc21cc12960ab89d4fc21cc3f662338994fc7b6c2bf5229f8ebd85fec3c7208449a4fc5f742f7a16b91ea78c27e10e6094a904fc5f7445d21f52978fc79cc2fd5371f8ec489c7e46ce1ddc9d8fc20042fba089b064d82a6c2d3608730539879cc2ae61fb30b058322c14961f4b0ef58212c3f960aab0acd85c2c16960bab0bb58316c13d616b9055c8c98417d23def067f8c01277df1eed15f7c59243f6223ef9163826ea7bdf1f53066985ccc1aaa09550b2a857743bba2a6f14778225c65dd26ef8bd88353442523c989977c5f7414f2336f059e8280c3db226af1bb74a3be10021e490638829c43d1208569bb7c79242b923f2f0f948e1da66df08010f2485f74107a0c7d043e857643f260b010f5082a842b922fc10f9487a2411392a6f840085f741112206f059e8576418fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3995321852d262fba1f53049e82d8c2ec61fff061787c743dca08530fcd8316c2cb608730f3982dcc3f661eeb04458c2e46809414984c9833fc11fe178f2a2499924192e7a48b324c3004ef121fdcbd24ccb54193e0c9319a98e9cc3e6e6249860087f74198a35293624c7ee410721fd91bca55126db127f89055f8325cc0920ae52ac48595c95121e0eb024c233c1aae4a88bfc4dbe24171e5588b7c4c2b9411ca1f4ebbc4c21d418ea09df058f8253419260a8710818261ae7131e5b06ad821cc3ce617cb0ee589ef2db13088f0f6782b94ab1359090bc79da228b1317450ec25e6263ea609d30f2d8356c10e61e73044d85fac5952243f06b18d27c413d7689855f85fbc107e0c970f9b823fc193e4a89864982524e1120d532710989c43bc616a70f538583453e615db05ed834a43e8e0d470b848ce3ae1130949046982c9c3e4e1edb05ed82eec3af6090704a385d1c154e71090443834a42bda3871043482d7412d217091353858741866160d0f0682e542c7217450ada564263ee21e95310482f3ae213094905dd8ba1c2e120d28bf04cc2e4bc131fb30b39875cc10e61e7305b9834ac15d6089b0b458356c10362ca93a18588263ea609d30f2d8356c10e61e7304a585f2c1a56099b0b398772c2c6a30b90b6299e44144a089905715ffc63d1216a50b1a5bfc6ed621e6504ea82f543dca0ae505b282394936264713ef8937c2a7e31ebf05ff8230c3f9d7df1855f82f3c11860afea6f8c257c92e20d1d054485a2483e21f7f057f820fc11fe178f2b7882afa83e31e91052e87ac42d520bf305398562aade332d5064f87f74192633532c7885cf453e6094905e787cdc192e17ef041c834a4934217090f5a9c1c4472a4620ac78c7f74179e1f37064b85fbc2f7e0b8f114392684c4e20d6f0fa28354c114616af059385c9c114e49010f6d8576c3fb61e6304a385d1c2d8e162705e38261c3b8615ed055e92e843eea0afca4b8c20042fba52710bf487fa4109e164f061e858f41a9e1df70f0782a3c193a0c9319a988a1ce562080ea938dd6c43bb962718fee8778cb6017c71860087f7418320a1904878aa1c2f7164718b8e87b84f761787184a482eec3cf60d6906945c1c612920bbb0483834a42eaa1664afd8c5dec19f61edb0fed82a9c114e38710f295eec63c9253b105ee9f6c419521eb0a9d8c2004eb62170134485f6c6eb021ff2aed8c5f743cc61efd06b15d6c615d609eb0439855cc3f661ff3171c9724293630cff0fa98e6543bba1e490b4485774195229e918025dac6171e4cb0ab58c5dec3ef61edb0aed8201c3c0e09c53e085cac6114617050f65821cc2c36089b0b218258a996344b12458833fca16164b190518200289630aeb3f28821cc3f662e38a458c5c743dc26c50a858c5f7488622e390b7082d843f66167304b9821cc3ce615730ef987e2c159617cb0695829ac15d6089b04cd85a2c11960d5b05e5990c4e86272310f3187af4e2622f3b3b185c4c63ee21e950b1a904c63ea609d30571859542d8a0a24bb18c76647446169104ca9ad04156216350b02829e2e46317dd0bd187bf449e609bd1b1f87a4414ba0a2cba18c258c5e762e3eb218c7c743bb944318f249f944b8a21f1d35689ff443f6608730ef990d42ffa34b512468877cc17e61ff30405821cc14e6157305b98582c2b961deb042587f2c1a36159b0f9587a6c595215dd0400879242fba1f530f9482aa414ba30050f449f5442c6a66910b2a825543e6608090f31828043d7a1d9919d49f902d5a31e490fa99034496a248d10ef987fcc101608730ab982dcc3e561e9b04b185774b1a30aa9191c8c01291a31e490f58925442e521e88a068c7ecc2ce608730f39877cc1a56089b0b458356c3d6209630f488b8fa96a31e490b85879cc2fe64351a30887ac2faa317dd0fa987a542c6a30050b2a87ccc2d8a1e63051287af415c54951840087ac4af2208910f9082602fca308010f2482bac3dd609eb0439879cc2ae61fb30b8587fcc3d625791044885ca413021f210f445714695226c518f2482f74680a0ca90b8587ac43ce617f2ac28c792417121f2904ee5c14616ca08e506775814610021e490f6a85974b3221da93dc887a22af2308ed0b5859e463e72273904125ee46e72217c504788a7dc3e717391840082bc42b2a0a0104e087f0c73e63fab0418824143cc565918ee2826928b231e49066e8e012b32308010fa9858d43f520bf10bf88274c13021e131313822cc3e7226e90aec59a4610021e890b1a87c842caa0808a548c2bac13d608730ab987ecc3fe65c918f2485ac43d62428106548cd9ac9231da904689ec04131158918556881dad1231e49057587bac13d608730f39855cc2c16170b0ff987ac42e522d66b388c597413b94711a6608ed9af6231e490b94822a43c494b11861f85afc64c22f291db350c4610021e4915c28ed9c3bd617eb040d821cc3ce60b730ef987dac15d6168b0eb987ac4ac220d49046885774130231270b2e558463c9215c92308c32a42bb97a118fc18760c148615bf0f0b82a3c146e3a7ea108c2cc47d3d7c118eca85e6411496c11858e8777298231e4527805d046764e4dc0aa08c33b4c823080d06a651046180243e10bbb855dc3eee32d50f769df843db60a872ff0c2d341a9a4fe1847a8b6e2efc31fdd0b6382a9c70e26221045387f6c130e0b4d06a687dd44b4543e1ba10823fcbdc20bff0b6f829fc3b7e161f0f76857a4431e6a210b5d856ec3db61fdb0b6d8261c44c55ee18fee8234c95c215ef040f85bbc65aa15e92be08863cd0414ae184a48234ce6c2179d0fce821fc3d7e15e90fee9fd843db616bb05439eb04404209db041d8576c18761f470ee396d82fec31fdd0b6d85d1c2d8e7ac10add87f6c130e20212db0c2af43e26160d040e5cd86129208d33fd0830a43fa60c5f0fcf857a43fba4e610f6d85b6c128e1747066385b1cf58215ed0add87f6c130e6861101082af29cc31fdd0b5d82a1c164e0a493d608276c2fb6083b0aed87f6c18761f47056382d1c3b8e) (ReplayFast.packedGroup 6 0x8ff064b901e42fdd6979a6c09d9e292f30c93068490ee2a2f308010bee88f842ffa1ea1059e831f419717679a66082afcccf31ddd233cc2bac549e4478ad3cd31e4ff4223210b638271c3db60bdb0b5d87eec764e5f38a63cc20ec7c4e5e20aa3cd3c0415ca0cf6a23cc5f74ef726fb8ac3cc5b1c154e232111b85c1e6136a3b271f9e8254a80f320df3fd05fee619260d0906325bee69c020b3ca7dcc7774ef7317dd0f75827ac3ce6157305d585a6cd1014bb985dd82a9cbf422e86b1dccec9c431d43b992279a882fb730b4b05d585ae415722b5f0400556e61002170b05a582e243b1216b9055c8270448ed51b985949bfc483730b292eac5fae62ea60b53058988d5453e576b985949bfc2ad73218f1df059ae6431e2c26a35cc5aec57a272b8ad5cc863c65aa57c1395cc7f742d7615bb0edd8b71c3db61fdb061d82a9c19f60ca71c389e2e610f21fb9258082d4a91730c011bf887f72a17316ed1f6c582e616420980a05cc20042e421ff4af9cca6bc18016f39b300820029e730c9d2f1092682ae73177b047d87b6c17b60bbb0b9d8f9f2967315b50b8982e5418656339864e85bb4101a32d52e649b32489b175398f2482ea46e3d653994b8820028a7308010ec482e342d4232d6a49cc5b1c138e51398f6d82f6c1a761fbb1f3e578e63dda4e38b71cc2b9411714e3986008331477c216c704e38771c3db60bdb061d834ec3f76083b1e4c9f0e63f623ea12d6c5b0e61aae08c305db5d0e63f2e08c30bb3590e614fe0b7f1b9494062b0731fdd36ec9a7641a06080d0f069f7642cfa3fbf0f9a8f624efb30d3b110c87b6c3b0e0cccbdecc3004118a1fb10bd88594414620d40b1ecd26a4129143d9862e85772fbb31fdd047f82af2dbb31eed0b2682a1c3d0e1edb05ed82eec2e76317cb4ecc30042d8e09c70ee387b6c17b60c3b069d82a1c3f76083b0b268f2643c1a1fb12d6cc79441a816ad9846285aba95b30949119085b1c138e1edb05ed834ec3f7626ef3a6cc34c41a5154d98f729ada2c9b3436904a45136618021fdd06a682a1c3d0e09870ac387b6c17b61fdb061d82eec3af616c7055385cec114e0afb1e4c8ca9c70e217b10fdc82d4c2b420c83049c57566ca321e65045a832d4126a41592dcc83474193a70a928ac9b664bb315159869c92d24bc31415984a4856fc2d1e09df0f5f8245c2c6e1f9f05479ada43b7e0a15040a82f94139e15ef0b8f978243ee230b919ec9eea45e760cbf045f8ab841a761edb05dd834a41aba0d313c38877c43d120d0b0f85821cc2ae61deb0ba58b2a454055b99840085f749d321f1d2ecc82fa42fd2774936cc5766619fe6b68b6ccc20042fba0be9040c878042e021df70bf28283c3ee21e95041287f2c14e608f3058585bacb1914e99867f92a64b531569986a7828543bed469985ff828543f9d5a9985e78285415fd4a99b04c820042fba0be9040c8353c102a0be505078783c3d2a39670be587f2c10e60a730595858d42caa3004b04cd7824617233d9398c87dfc11fe095f0f9b8325c15fe0be5064f9eea4f9d2167eb98cc30043fba0c7505cf878fc3e7e0be5058f9eea45e7663a8b28cdd2a416ca0cff208c5646618021fdd1a9487ee4a23308590fcc8efc282336e19385497866171e6b68b70cd15a4171e6b69047f820fc12be1f7f240c568663fba0ba30b7697324101a0a870ac387b6c187616db062385b1c2c4e0afb06368ca9c3f7208830ad1520662f1e52e9300c54066630e0a7eb00cc30042cfe1f37064b82f3c157e0aff06628cb54934217ef0f4a9dba4fbd243e90f7697f82c7d34fe105a650fa6630e17bebef4c7f74150e09870ac387b6c3fb60c3b065d8251c2e8e16c705538229c15f615ed1c388d4a43f726fa12b9085d4aedd31f530575857ac10e60b730f2d822ac95d316353974c595413a552e98f9b8325c157e7ce98406973a612921fdd046982e8c2dda5cc9054387a1c3db60bdb05dd8251c2e8e162720b485cec1a523c990af6835741a62081d0bd885c0c156667a8b5b4c7d4c3e3a643129b4c2bacc6d35ec914ca50da6150e1e870f6d82f6c1776173b06948f2646afd456985c797824617233d923d49eea4acd20abeb0b4cf2647d3d416984a482eec188e0d2906ae834c43cd9566984a482e8c3efe083f0f9b823fc192e0aff0b3f8257c2dda080d2e6482a1c3d0e1edb05ed82eec188e09470ba38589c2e760d291e4c857b41aba0d31040e879b42f620b130f8999ea62e8a15a2a3d4c7c74c5917ba9855692ea4630e7ea8a5d4daaa412c61f233cc458ea6180209490fee821d414ea1617061b8777c2fbe094d0f7682a1c3db649a985dd8311c1a520d3120d4c357414d97ea99654877ac2fd608730f39834acf5521ed51a9f5eaa62c6a16553cc45aaa610020a9b0f3982d2c1572226b0b6c82b645f9e0c9904c05d2a689521f7f04af982a289530d1d385487b9419fe41c92da45c2a6157e50a9864e82bfac1531f5321648334ca3920b8f2b9482b94e6515729a59482bac10e61fb319319cca2d6530c93329452ca6f2527329857f82f3c3e6e0c97064f85e3c107e08ff3a94c324c65aa65299d398cd4cc49179298f2497824617215dd0f9482aa414ba67c904398342c2f960d2b044d8266c747e163504b18b2a43f060beb0bf587fac14e61e730ab98782c12d6086b06ad82f2ccd22174d209882eb415fe083f0bc7823fc2f7e17ef055f859fc3dda080d3be4ddf8462520d4cb3e4c292c3bd62ca91b3c9b7243ea6096326e48228c3e660d230aec8a622db933b1f139f537262fba1f5304b18358c3e662bdf1a9f85ef43ce60b4b183b547263e3a1ee520e4c2e3cfd931ddd2f64c7d4c15d61eeb04f5821cc3ce615730ef58316c2d362561062982ccc12c562c9bf049304285934149067f93d22b99316ed32085b326150e15870f6d830ec2db616c7057d98922b1930be11a025a32615d61eeb0439879cc2c160cf30b858202417c21d88a7a4d6d2415fd77498621822e4ce930b4b23a4c79ccf6931eeb0eee56d263ea6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3292bcaac34ec428669558f6d85b1c584d71558ba083142a2ab17dd061f8c9845e520b3caf2ac7d042c496e558b62858929cab17dd0fa982cf42fd61e7306ad9fb2413a56a558f9482f7294ab173f042187b7aa4ab1e17042185e5a84ab0c0104a48234c174608dd10a19bc54450e3c990bbd87dec11f61edb0aed82f6c2db6080704838c29c3bf608870bd387b143f4a549504d88268412620d41069487e642f2a08050ada832cc146617b2a6cac21cc3ce61fb332cacc2e4ab7145959c239b0541a562ef716af526563e863be106a185b1c832b3fb10f6d8df82bd2b0c010fee82a9c70aa1ea6ab4ac7f7411a60ba3055e9325418021fdd0b2882544a92a0d413838858c42e0630d0a64ac201414661e22aa4ac30041292165104a88350416120d28a44ac234cbf6215e3061987d542b6a0d2504325bc5618021fdd05dd87eec3db60bdb0bbd8776c138e6c49043c5cc563fba08790fdc8d36414b2083912985b456fc2a177f3c8a9b604a42a1ee5067b5e456a1520abf1dd6821cc3bd64d81333c584563dca0c52a08ac7b9414a57e15844485dfcec2a4e15854e82afaec2b3bad3140821cc3bd666790b4d855cc13d66c11057f548563ea61ddd1adc98da452bd5c15869c9b056f60a0d1d0f2f82e3c2efe54c50fbf85e3ccf4a1e650b7282b943eca0d652f329659419ee095f057f8327c192e7be4a3f2c770c2ff17be5bd7287cdc107e17ef3f72826d41a6a3b2705dd85eec3db615db0fe382c9c1a0e1fdd05d18342419261665383c82d4c16061de305615fb961a120c930b3f823fc489e08490f7896914c8897ae58f9b830043fba456531b291d9418ea1675069f825241a120c9334b285d1c3e8e08c70f6d8576c187616bb059385eec2d4e0b0704248e1c43de20953069482c942eaa7fb8a3b2c324cf0ca6c650af68251c3db616bb19c458d96136a0d351d9382eec2f761edb0aed82c9c1a0e7164a2b2c27bc183e6864acb2cdca4f349696586848324c2c39716586848324cff72430505928254abccb0cf704af8325c3e6e15e9057f820fc2fde0c9f2fd2859fc11fe4978a932cf3f47dd232fca132d0844d70a1f84ae32cdce43ea56c658684820342c3a74450ba3591967b121eed39e25e19616fe157f3432d01e417de0cef0649820341a127b45255257e9679fa32fd152788812ef4b0b2304fa826b2cf4b1e4919ec91714d58a15c929d29e694b34953a58bee9e62479fa0d5504b18358cbd8a2bdf0bde85ae2cb4b0d230ff1822caf34b0aad18c3566962fba798906aa8973cfd4a0963069190492fd4b17dd044d82a6c5f9e08730f398348c3eb60b4b04598300c15714aa58fee8863c464232d52be085aec2b761dbb16e387b6c3fb60c3b05538261c194e387104a682d4c3efa35a2b052c57a42c2a26f6bf92c5ec4be4b0d3b0b9d87b6c17b616c70f438b67a8e4b64d9256c83532b64b1fdd046987b0c2b862804a992c30045d020948a192c2eecea4a1edb0b28834ec3f617525860082eec3f761edb05ed834ec3bb617b10f1883502a24b1f970f8e8299a824b0b3d1d978c5a43bd56e25860085b6c2e8e0d410484858728c4b16f11af35e896b0f217250af85a8963dda6fc4a512c5efc16a21eed1ec4834ec2e761edb05ed85b6c2d8e44250f438898a884b0c010fee960e43eea08f5055e83504120609093ea25ff1619ee1f1d057f5bf16e78a3d891e4c82eec3f761edb05ed96f16150e1ddb04e393712e78b0d3b0b9d87b6c17b616db0b6387a1c9b8b232111315d716157208990f8c8bb228b8b1f5337228c1642d7208730b8c8226c487e096314109bb12bd8b560105a55bb16413e1f3313275db16ef820b52ab62c33bc2e320b1917645eb161a326e450b5c5ab161916098b043982dcc1136175b04b19e2141ac56cc5859882ec2998b08c504a8857e2a98b1e4906a482ca4970a1e650b7282b943eca0d6532a25831617761fbb063d87b6c17b60c3b05938271c134e232127105ed161a6a3b270bdd87eec2bb60bdb06838301c57ed7d458fee8251c2e8e16c70af68968c2c3965458fbf85e3c3e6e0cf704af82bfcb48a08ff064b97914193d7e458fd587d32bc8b0c9332225b91612960b4b0439879cc3bd61e5b054d88da2b48b0c97057f820fc11fe17ef064f8578c19260d090af491114e88b1edb0b5d9a882c88b0d092c225111612924bb90469561165ff670790524521162bf61dfb0f6d8576c17760b3b30b457e162fba0823059e8ad4412355785855f820fc11fe0aff2d3c85fbad70b3491069d52e1667b27c850f39859cc1216170b06258792c1696082b0b5582eac2ed617eb0ecd8316c2d720ab927428358c2bba1e49055482974db914e858f2485f742f7a0b3d0601890fc19b216d904398322c3e9615dd05548cbbaf90b172b054d8356c12c60d632b829e21410e66f04bc42c5f743ea6094b121f85ae42f7a5f050f998ecbc57bd5f0584e987d4ade0b15dd0f24963443ea557058fa982654647209d2bd82c20042fba630505f485fa4ce920cb8b182dd414da09430585dd87b6c2d760c48b682d3c042dca0afeba82d94143cca4f00b282c7cdc920a4f01057298a02d20b0c23049952416d00a4f010fb2835943efe0c010fee82e8cb00a0941050c878643e1e1e4f0f9e832f42c1e090f2ffc8324c1a120a6504838341c3db615db0fe382c9c2d4e0ac327105601612be58f8b402d0014c00a58f93ffc87edac00b7ff90abb500162dee7ff9857293c02bff3094904699f7e42f3a1f9d052787bfc9e020d650b4f8324c1a120a1d0ba39b3e43e8d7df9860087f74edf20a190f0c8359c3e1e4f0106b28243c19260d0905328241c1a0e1edb0aed85aec2f763b2705245dbe6129208d3347c87c54112a1f5f278083594123e0c9306849fee4120e0d07367cc7b6c2bb616bb059387b1c46423ad50524563e6107e68f9aa3c935e43d2e16ff193082bac3dd609eb19ec821cc3ce615730fb2835943bd60b4b05d585a6c3fde0a9f04b1969e42d7e0b8d28bc876329af31e5f278087d94d2f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f6d905c8b2a2bedb1fb30ef593db659527a6cbbb6c792415ca2ca90fc18760c3bd60beb0bf58206c10e60a730f3982dcc18160d0b04a582b2c3c560d2b0fb58226c13e60b8b0b2585e6c11b6168b06ad875cc2c6a15c9185c98142ecdb171d2388559b61a3a6d14b336d47d42cfd466da49c8b09af4db30b9360a569b63ea61fb30b39821cc3ce6089b06ad9deb2f8db095f3a949b4b2d8db0a4f0f1f87f3c3d7e0cc522da511b62cba1ddd0475829cc2dd5486d849087f42e0db6f4104e9541b63ea60aeb04f5821cc2ae61e5b0b4d9deb6e35a09d2abd6c30042db61e3b143b5eeb615d61eeb04f5821cc3ce615730fd985c2c3fe62e3939e65b6b62f7e54110b3f5d6b63cca15e50bf28783c141e2fa70f4a8859a935b09550b825c6b6148a08a304b1586b62bf61dfb0f6d8576c2db616c70fbd96462ad5b38f71e4c59ab67f621db8a356c9eb43f657aada05c87a32b55b08010bee82ed42f6a1e8ca956d4fc4ce5a1fdd04618250c2e8609bf0b1b8277c2d1e1f9f048b832fc117e0abd0662924e2a15b4dcd0f32820d413aa0ae50f728239416ca752d0eee59cb63b7e0b4f0b6f82edc3f2e17ff0f9f978e414fd632d846182afa865b080d06769df22ba5b4d2d0f245b4b69e727050a696c3524a371752d8bee82bac3dd609eb0439879cc2ae61ecb0ef587d6c17561e1b0b4d8258c3cc61e830f5e9e8b4147a58350b215e8b6100217dd35e6877a42fd21fe904b38595c161e088f04278593c3bee0d4f0f078283c2e0a080f05aa87764168a08d3398a9bc542ef608fb1e4c87b6c17b6090705538221c70e24b39244a5af362fba6dcd059e5cf3610021e492e4895e443d6264910ae45b736de823faca6e6d3604bc6a69d533a482afcc59a1de90f878323c149e1e4f245a82fdc3bba0aeb0f75821cc3ce61deb0b859ee343b120b4f260683274142a08c33e3858b36100217dd282687a0c12c60a630622829143c8a09450aea945343d0209670b2b82c3c111e084f0b27878042e02163d22fa8203c77c208c30b638271c1a9e1edb05ed8314c1a761fbb1e4c8d6242b1e1ddd1fd682bac102608731b8f9a3243d561e6b0bfa99e32a29b1ddd040085f7415d61eeb0439879cc3de61fab0f35877ac3eb6170b0ec496fd4d09a1db50bda87ed4142e08370ecf828fc127e16cf0637876b477c2527505ef5a13683ea57f50ba682eb2a09b7d8d0fef97e32809b1e4506218258abf1b1ddd0575821cc3bd60b8f3dc659e363c921da90bd65ee362fba25613f9a8298c14a625950ede87f8c16797d8d84a48234cf91a1f15044a87f9c17ae0b0f0ecf82e7c3ebe16df245a82b3c3bba0a150f75879cc2e161d890ef893034123e0c9306328241c1a0e1edb0aed85dec13b61ec731245f2369fea0d39066287f7ca919748d8b769cfd2a91b08010bee978342fd21fe904b38595c111e084f0b27830f42c7a0d4f2b4c8777412920aeb0f75821cc3ce60c8b0f65830ac2e161e1b0ec48590c3be20963052285914101e17f71d2189f1c7932177b0f6d8241c7f5a5635069982ca46ea26b80af06c777415d61eeb0439879cc3f660c8b0b8582e243b1270a90fbf820fc15fe0a15047f8325c3e6e540ca606c5fc43fe256b4aa06ccb5493426b2904009803417e217f104c0823c419dd600d8f2495ad42b921ff10fb8833ba9feb45f525fa82f3aafeb17dd05e18feb46e7a0b3cadfac20043e427c34a5fac7f7c916973f5860082034193a5cc92f9291c94150e09e90f6d94004ee6a1fb0a2fac20042fba0be90bf4877dc3c8a1f38a8fac2854198a6338a0fac30043fba48b524ba90bd418320a1905fb82d3c3b1e0a15046183274198a5cc91e63876e285eb17dd0fee945d43fce0bd705cf87d7c159e16df0b2f8285411860c9d066285bb4b9920a8704c38561cd9921edb0fed830ec2db61d7b0b638229c15f65919043c87ee4654e0b2f0437859146bd21e630f5e893cc2dfa0939055e9400411fa3ff4a4bac5f74856a1f52a8bad05d4198a0bcea0bac20fc8b6a1f3705e79d1d43d06743904618258c2ffe0b7f05228ef8411de52758b638271c3db60bdb069d87eec79323588ba3ac300412927fb50488834443b2e1f970f8b85bb4193a080d2f92876c2ff6b1fdd04699d6d42d861ec304e185ffc2afe16ed064e8203459323bd9063f87d4416621f6f0eee82914cb6a32bcbadac2bfc142a7e34b2dac7f0c3cc545b584a48234c2f3a085d04cb85adc3dfe17d304bf87f3c8d3253f105ff83274b43156b584008792415d61eeb0439879cc3f660c8b0b858aa64130142b58eee82bac10e61deb0f2d89584fe6a0a630529876f4b16b0b3d0ff18274a916b4cc12f9a5c2d62db6173b06a0829443f617f3592b08314abe6b0d390f228b2a4d829773585288d09aae6b43350f8782e7c159e16df0597821bc2cbe0a1505988dc8a866b0c010fee85e3cf26a0875063a8277c3bbe6dd90f975e4d6b5320aff05e79f8d4197e08bf045782bb4a4817e35b19c859fabc6b59d52c1a82e3cd86976358f2291d52ac6b1e490ae48be9cea721da90f0782a14101e0c9305aa877642cc97c358f24876a42fa16c358bee91c443bba0b8d0ec68298c177a5034ac1ac20042fba0bb50bda82632a06b0801057585bac3dd608730539879cc3f660aab0b8582e248a7215c10bba5af568e2217dd05c6876342ffa08010bee877749982371f057582cf42d4208730aba8f0a2b3ab474905d55a7568e920c5aa4eacac84b99171d5860099904748627c70bbd87dec11f61edb0aed82f6c2db6163b0b3d8791cd9aa0d410b1882f6413623293189887be475216cd58fcc8874299ab08010ba083304105964d58fdd8e90c17b609c71df05a3565abe6754a46ade504e62a6f150bbd8d5849b817f558bbd8776c138e3be119535dd56158a09a4abaac5d14d98967558fb691d5614865c14bdaac290c5abe7db8b5aac5ce411c20851067c54d563f7248b9043c50d562db651390eed575563d0e22c71570535562cc6089b26ca82a6acaab64a12d5c515561662) (ReplayFast.packedGroup 6 0x24c9064d85d04565169438600825243ce20971059b92a0c3f117e43845a82314b506080105e7859fc2d5e5c15127c8a0843f86089b064d821cc14e61fab0b3587d3499aa09810f1083004b992080d05438261cb9d21edb0fed85b6c2b760d413fc1c5bc42c915f8384af830043fba7983060c8359c3cae1fb70ec783054198a15e90b768d4a42ef608fb067d87b6c17b61fdb05dd85cec2b763220bcc1c300412926e8306888299c3e2e0cc50af485bb493aa17b0b741c3314107e0cf7060a857a4b50650b90b3f56a0e166e222b2541cf9e4b991728386629f3b2a507088922fe834742e3a1f1d3201834e4d6060aad2f4e823fc2f1e1f7f055f8257cff8a0a150461820fc87d20c97196a93c0e18020cc50f9b87bb4fbd2752931f491362d6076c6d318152c0e12921fb13dec88db2c60708ff0bc79340c3f2e16df30815340e142a450324fe8230cb2054503864b9a40cb2071f9f20815a40e107e095f0f9b83314fc696103857f9040ec65a083f0f9b999b4157d4e038fd9859cc10e61e73301e5180e2d8e0afb2d01c30043fba1fb9288c821e2a4071fb30b39821cc3ce60d2b044d85a2c1ab62e3f04b15900eeffa0bcea201c2bcc3be6755cac01c7ecc2ce61d730439879cc16e6089b06ad8206cdffb0d63292e8258aeffb5f6d057294bb4f4da08730f39875cc1a560aeb044d85a2c1ab60b7306b18258c1036525d171f557f61a5626d90f95517f6b3fa6c5d0eee567f6e3fa2ed90eee527f6e8720916b8fec5abc3e6e7efcb0fecb94cb54141fdbb3e831dafdfb0c97217e57bf63fba1db1069d85cec3db60bdb062385b1c11f62c270fdc88a0c11060a830b3650bf6118a74fcbe7ed75f4ecfa08773d5e9ec12e9fb717d05c7905f419ee725d347e563f66b121e6eb47ed50f486fa08ff3bbe834e43efe1ddd283694ab4e1525734bbbec2f3cbeda0ae52976821cc3ce60d2b05758226c1ab6363f04b150df69f727d7da356994e2bafb597d05ee935f615d63ad73dd6555f6193a7e9cb2bede554ad5a2ae0bcbed94e43b19597d8f24911b41a9276b8b8bec2224171e767cb0bece3dcdcf9417d916f87772fcfb38f71d939b9f62d3a605ca73ec7a74b4f1767db35e95ef43cca443d290a924f4ec416a7d8400824841061727d8af491e72a4fb0c010b6d85fec1a820bd904225b1f62bf61dfb0f6d8576c2d8e1f7b1613821e2b0fb0c0104a4879c412e209370bab82cdc11ae15e904629084447de1788abdec325c2d5e178f041f87cdcc77a4a81057f96a74877963bda49e90ef63efe0bcf04af87d1411fe65bd314082bfacb7b5215321e85d94ba7a17bf0bf78327c2cfe15e90bcc8ab84ae721db9041c877643fb2325eb35ec7cdc192e6abcbd5edcaf43c915abd8af48ac02d57b095f0fbf952f2e57b5fdd22368352419527fdd3ed8920f415614cbd8af482314c8c954bd841f85e3cc27a0c010fee934f4182a0cc50b5785fbc11fe17bf0bcc857a44aa235290edc82c0c484e2841057f948542eca5d3d064f859fc6682435506a0574f69b02236b1dfe534f6179e5a9d249e823fcf47a0abf0bdf9997415fd493da3569a352e27b16150ff28587ac27b643d2a1e9b8f42c2a0afeb71edc8f41a721f65251e82afcd47a17bebd1ec22bc195e6a3d8af49d472947b255f0eee5c8f6179e08ff066285abc2f7e0aff0b3f857a4f2aa2ae0aa1ed7a743bb9643d867294852887b1e650b0a83054a42a0a2ea41ec8ce4b4da204327ae580f611360d5b11025ff764f5a1ef2afeec5f743ea60bdd1dde82bac2dd61eeb04f5857acbd3a0d6304b1821cc14e61e730ab982dcc3f661ef306458292c2b960c2b0f2d85bcc14161fcb049582d2c2c560c5b0ff9822acb8ca695d2d6e8b37c13a61dbd059985e4ab5bb08010f2485f743ea62cdf04e9820f42f7a1dbd059987cccaf02475d06a493d74115208910b1a82604f2ba09e532ae82b142f4a08a1059085ac29ebb0801055887ac412420c30a3aec79242b92755d2fc08234413b25d5d0b1a82e94dcaa1594aeaec2f54aaba595d0f125d576ecba0800aaaec2b14648d655d84008348492a1795dbd889657612ca16c4b4aec20043c927e5d04c0833c42e5233f8bf2ec200414020ac1232e82ac2ecbb0ab138aa85ac2ccbb08c535125197610020981041887d0415821eb0b92ec7b94a429525d8bee900043ea5425d8b5d9a5548d715c5d96138ca9ad8bb17dd0fa982bac13d608730ab9877ac3cb6169b06b19000412c5505d9c7b98176cd7246b9052485924180209490b048242465aa308ea3cec7f7411a615c3063f855fc3ede0b51157082cc41a7648450f6d85fe42ff61e352d9259676180209490fd8884841a760d410f6d85bc4514d619d996a95f02833b5c6504b15fa76118a6fc4af4ec2bac13d608730ab98796c2d362204a34ec5cec6642164cad4ec5b94a4296a9d85b4830d449d20c8b0b458262c10e61e7305b98252c113616730bf585d6c823a1e8304b18358c440a2369049197194ba3a15cf063f82efc3cde4c1d0ba282cc45abe08bf1ac4834ec3db61d87062382334101a2c6cae8edd474179e641d055f5d4763dda08ff348e85abc118a6fc5057f5a4761326611d0b575c476101a5d550b2658476118a4a24a08ed1074179e2ca904b18358c46d25c65260e8b57cf43b17bf0600835bc157e167f0b5785d143dda20ff280090d5464314c1d8bee85ae47fbe2958b20ecb57c717d441d931188812f03b168b2c0ecbc7c5951681d8f6d87f6c114e5878a80ec20043ea61ef30f5587eac3cd61e5b0fad85d34d9da09d31bd38355412aa09210be85cfb6129617cb069582bac1236089b0fcd901346c7e3a3f06ad879cc2ce661ed04118827c1a3216d9045c587b6100217dd067185ef43f263077045c826043d4a5e54a376c5824a6497aed854387a1cc9b21edb05ed9c2d2a5db16730bf593db285db0d4920dc5f3b6182a15e9285c5b3b63ea64e8104e95d3b619c62b30aa76d33044ac164ed864585a2c131608730f3982dcc113617eb0bad895844409))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49d30b7b5a3ce12921fc924e9855daa1e77b73067b583ce464273f4a079d21b410017f73860085b1c3b8e1edb061d82a1c107632190b265edce129215e938e987724165272733cb9823fceae608b5060a85854cce57573b2b99f9cc2d5d65738f7685efa8ae708c525815e5ce159a6c5d2cb29b9cc94e6157f0ad785bb4fce708c504a89d1cadce708b5060a8585411fe6673bd3992894f4797a7385669b174b2ca4a73b27197b0ae4e71e49176c8c3a449f215c92afe85e3cec664fb2ba39c7ec42e760bdb04dd859241492090932ce521ce18020cc5212e8b09c2c920a49196a91892df670d5110be53ece157e70b30566965943f862821044d8326c10e60a730f6587eac3cb6166b0fa6906cc11fe083f0b3f97b0c2dda64b3066282f3c2dca1f6506b295e14193d41b3847f97b0c10021f53041f859fc2dda64b3066285d14179e0d6f2e0a8795499aa163504c09e18c2af20b210b8c89ba4935a09d2b259c300491663be123698560472a148b3b8d182f3ae16708ff299985efc1aa21eed041f9cccc1ade17450fd88efbc7c223a0f32ce858c4775e6f62b999cf3f46bd153338bdf835443dda4933041f82bfc19ca16e50bb285fbc179e0c9f0662978e491a94933841f9cf1485a61fb10b24833143de20bcf0fb285fbaec671e65060a87f943bca72330b8f857bc2d2a3dc6b919d88cc159a6f62b119d30ccc8661e9f04179f74c183d4c338ae787c7caec61deeb219d65943f8628213a618226c1936087305398572c3f56166b0fa69df4c3d9e71c2bbe9c2004b82a4cd504c09e18ca3460b210b8c9c4f419de0ac5052a8bcc2fba76ec32e0a5774e2f1e49d2b6e9c7b6c190d4dd386b185f0c12c61f2305918827af3a717451ac45674e101a55e30b265274e192e71d38f9b9474e3efe68d2b0e9c23147b120b51059d8848c3e594ed393d88311aeda70c0128008aee41a9946d386008f84477c217b10ee3878c4433d52d38f0482824a64942d38b5d856ec3db61fdb0b6d85b1c130e4dc4b269c7cec2d7615f10b245634e73220962b469c257c180209490fee857a48aa60875063a859d413be4d530b2682a1c3d0e55e30f6d82f6c116a0bbb0ba385cec2f620d290f348582418394d538f7685bb43bbe59650bef5154e89c67253055f5654e3ee60cf30439879cc3cb60a9b11025054e2fba4d8106b18258c46d617c310885594e12920d3b0b9d87b6c17b60bbb04dd8fbe2e4a708ff28f19f14cc3860bcebe29c20042fba1fdd069c97054e926160d0426820343c1a178d24c987994116a16150ff287794541216bd0b3e9164c168256e304909564c14fe0bbf0ef787c7ca346287f39f69e8f410e668130ef5884447ff155938f289df643f61459386009530c1a8264130b6d5264e18021fdd10c79578c157a157d0b3e8f7e410020b412b7182484164217bf3a8e87944508277d90fd885d14b9261f653ea15724e175e0bef06518ffe2e9270c0104a487f74a6261e650b728863cabc67ae30f768593412fa08f52a61829242d761edb0b6d878ec17760d410694828c410c20b03055e54c4e180209490fee9c78cd7c654c33509829242d761edb0b6d878ec17760d410694828c4fdc6086104a582d2cdc8a0b030439879ccea3a6a630f2d82a6c440a0bbeb509c7f74116a1fe50ef297f8c2f7e2eb90b26825f4541209033ea29904e3db61f3b0b5d857c43f116813854387a1c3db60bdb0b6d82eec2e764b02aff1c7bb42dda0a7f0ef787c7c177e287f39f6821cca0396be3aef1822d42f7e53e38f76823d43ca2469d0fd85778eabc617bf0f76823d42c9955e384a482a1c130e1edb0fed82eec2b763ef8b8f1c5854954951e385669b174b2ca64e2bf71c788414622c292b7187d6472ed56e384008260466a21de0bd71c3004431e2321321c820342dda41c30f6d85aec150e0a490b2485934184254c2b271d018c2cfd44e3847f98d8c3cca0c150ff287794157e7f632d3185efafec70acd3a8e9bd8e193e17ef05e795d8e50fe17dd3ea185f0c2db2209f059e85954ac0217eab1b1c863cdac60abebeb1c29242cb254c2b6b1d698c2f7e1fdd0f769658c404225a306a65658e12920a870f438261c5df21edb05ed87f6c4af20bbb0b9d856ec2b622cd906945198efd7208d2bd31c95cc2ea55a63acb29eb0ad4c70c0104a485b6c17761e7b0ba38349c1a820d2906ae8823c3c3a0ad50baa87a4af0c70801044d82a6c10e61e730fd982d2c7ffd4063841f85e3c180209490fee82e8c93461e7104b8875c42c6e1f890b76820342d7615bb0f6d87f6c2e8e16c704c38209c2c3a3be11190859341206097d06615268ee38671a3bf5197052a3470801127c982e4fa857ea3840082afc2dda080d2f1182d04c6464aa5057f85b948e4608c50ba285abc1ade30e93722893e450424f4304c08226c19361e5505908c1dc10e60a731f3485c643f561deb0f2d87d6c1556163505ba87d3416f237fea391dc48c3db61d87046698f6414a216f115f758c8e116a0b35389187b6c3b0e08cd31ec829442de21fb1059d8576c2cf643d904d45c48e18020d3b054387ec43f82164caf11c7f74a04616150ef29288c3db60c8705438593412fa16f4a511c30043fba16db0ec38311c128e174706938d0e41a8208cd0af68257412121e31114c858743c061e92a811c2004eb8608c50ba285abc1ade24f9141087f0c9e86089b064d8795410e60a730ec587eac2cd61f4d266a826041a424dc3849087ea2eb870c010fee884841a8209090f188a0a416062c28b8e1c2f3c157e61c3860a95ae283871d87046698f62bd877ac3055f5bb0efa8616d929a15db0e1866095d054985a8c2b657ac3afc185e3c180209493a61824441a220a670f8b857a42dda49d50ad85d30e12be58c2aa61c24248dd964c386b1893fc6c6a089aac61c33dc2bd26943041f83004fc86167f0b7694004f5da5cc8a7a1c792461d228210fe18572411360a5d0bc8821ccfc8a2ffea9a1db9141a32307736a15f50edc8a0d19045c5b50e100228210fe1834642d2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6adb043a829d4108208bd0eef82d443f6209490469834ec16761edb0aed82eec2df60aa70fc3834a43cf21f2d059887974453e09a306195ab6ef9b61fb1396dc34ec3db616c711909d232f9b72b7d0b289d492d9b71e490ae487dc43d2a40db264d87c6411322ec9055c8a6241296165519a25036e3ea630b90fd9859cc10e61e7306958356c95d1475b8f2487d4c117e15ef0b8f8277ce9d66f1b05a89996c61722d810fd9831cc2ce60d3b0439829cc3ce61edb0695827cc17160d5b0b7d879e4180a6a7d22e5857243d2a4ae8b32dc79248b360b290ae4829542fe25c5b05d887d44457a4f2b36655716e1a760b3b0f6d8576c2df616c70553877ec3cf20c0539cd85ae412960b4b0ba593cac10e61e730ab987bcc1856172b0f85820c42c6a1e89056c99642e7371fdd0469824641132080505118588c157a0c330b7e834cc413d459b8f24825243fba08d32c659826c1a761edb05dd85bec2d8e0aa70694879e42b5215c90fb887a549936091904028288c2c460abd061987a8c2eba0d13165f5326e2d720d4b05a585d2c14e61e730ab987f2c2e561f0b3ff882092c137094905d8908441a622190b78dc59e49e3716fb0f6d834ec5b01671bafd59106c117e0cbf0af785c7c13be4e1b045783464ff1649ab0b3787dc4c23630b916c087ecc1a7608730f6d8252cee961f59371c5846e100216b93a258252cf6d6174aa70dc25e416a258cb0bfc8588c129208d316c090c941a760d290f6d856a41a6217fb05539c3ac1866166f04d187e128837436b04bc9406c2fbe0bbf064e9bf12a0371fdd37f5907ac13de57eb0ef75bfae3fba0b1f0f8f95fae16a264cb2c6585fe43b86177d04a487f74c9b24325249c9bf1499960d29119082af41a3a0d3b0698830349aaa1edb0f268248c188e1e2d0b36507ae18021fdd326c91bac10ea0c750b268594c3c9946eb84a490c941a5215a906989c3ac2f620d3b0f6d85b6c3af616c7064e961aae9d70c8b0b45821cc3ce6094b0b39889ac617275c4b875c792411b26b8b0f4a85724ee02168b0439879cc12961673185c82ae2f6d708730ab9856443f661f0b04c087fc43d11436b860087f74193e796b043a831d42fbe64d9064e85932f2d7616b064e901ac93560caf39d582abac2d7566b065782abcc9b2493921aa832749b89566b84ca9ae2c193a5c6b05df825bce78a1fb10bd887944126216312992571aec9b2646b0f6d834ec5b0258fcb235c5b6c3af616c72c35d1c949b8a0c0d0506879bc3c7260caa035c77bce7560beeafd5c25243b920b293854968ace65652cb29d582c7c113e1f1f39d5dcf145b0153abaa5587ec41a76173b0f6d82f6c2db616c70f439a6ac93561f2f26e2832bad35709ef3a55526ae10021695068c9fe2cd55642cb3a258252c1a964f2b0439829cc3de616f313a8820c2d55730b9047087ecc2ce608730f3982bcc159608cb04288f2a2e9574dc50ef7552ae18020d510528832bc3bde0bbf0eef9fe2c3cde0b311ac49fc941a760a0d19dc53cae3c92094b04398322c3b1645cb0ae456cae3e5e09ef3fc5829bae65708bf065f857bc2e3e09df06a8954acff1652cb0457554ae3fba08d30b3788af4aeaa0d3b059d87b6c2bb617fb0b6382a9c3b4e1f850f518268c157a0c3304f187974d2095a2b86009bf2cc45608bf2ce5822bac457442b37d985ec4195e1f1f0ef782efc1662642bbfc5879ba88571fdd059d85cec2bb60bdb0abd87a1c1ab20b43067e82d32bf970a5515135bf2e12a20abf060087f743f620d3b059d85cec3db615db05ed85b1c2af61dfb0f438b4a42efa0b590bc08288446420b4ca2e5c29542fe21fa8ace5c32fc2bde171f06a89fe2c2cde22bd2baa834ec16761edb0aed875ec2ff6157b262587e1412b21ea30ac0878e2a59709511e5887ec285970ab90b5c83464ad896ccb846c82ae299970aed16c45d32e2eda6f8b159e5932eb1966c4aa265d7d2c2c6978cb846c99d2ab19709490afd921143db60d3114535832e2e8a774b3fa5c9ec46b115f4b8b8c85de44dd21662bba5c252417763470b3a5c322c1516168b0439829cc3ce6094b0515859cc3b960ac526a55752e2b960c2b3baa5352e10020ab91cbb826945abe0d212b715652e10020d190b4a858d41a560b2b0b95821cc14e61e730fd985b2c3f96159b05a585ae460ee09810fa085d04124a16f90be182b8af8971f6d127c9a352d8970b510afc5312e16624588ba25c34642d2a16b904a58eaa41a95584b84a482d4484220d3b1e5887b6c3b923a90bfc5c315411b22468b7c5d49741ac54f8b9654922d410363cc9185c51e2e9da6166cbdc5c7db413c27634b5c5c236418aa2988b9c5d4f8ceda5538b84a485b1c3d8e09c73fb9924e43db615db05ed878c42d6a0a87052387eec2b62164d06a8824b483520d28bf45dda2c9b2a6e8b867587bacce21768b8fb582bacce21668b84a498314efc20d291e4c87b6cdf660b270f5a9188285171fdd046998674954a16bb0edd8b71c2c1a1edb061d82af4154e0ca704f18a50aa117670b04da8ec9c17760c7b0f6d830ec164e09a7233159c2e3fba442104695ec2e11a633533d318d02a96170c010fee9cae4c0ba1649052482eec2f7629f3048487b6c2bb6173d06a085dec16f6082112545c42e19d23c7ca885c257c431e25513ef99f02c3d06420b047f82afc1486084305e782bfc90e6605d212e821e4fac629f2a105c7bb47db17c0b840087924c8160881050887844b3e5640b85c78c3a449f2173724055a02e1a320824a405c93a4bfe6094934698772416527272aff9da35411fe0c010b3f9054c163a0aff05e7921cc84ba2c270b248292410f208212a615f7ce12920aed15709594c3b920d513a39597ce2fba1fbd0bba5e7cef8720c00acf9c5c5c9ba634e7044d5c7ce18aa2a26a8f9dd9f4163a0aff0bdf9abcc15da09490b578257c16a22d813a3987724aca56af38b57859fc12be4e03346a94174179d7cf3a701859fab9e70aed12c45b3ce3ea60d5504e95d3ce12921f0d3479943cc1052) (ReplayFast.packedGroup 6 0x5fe73ff3da75418a55fe7bda4879cc2d560bab062d8294cf5ce56e7056294f9ad7cf0bbd0f46902e4171953e78bee87d4cd3ce7b490f398316c14a67fc7059e876f413a60b3326c08298ad3cf1e492b738294c10b60c5b0539879cc3f96324f0f759a954144956e78bee87d4c19c658b4bd73c2004ca72797d05c4914e4171a15c132f950b9eb3aa6bd528565739e9802684728739d39e18b61e730f758def289cf08010f24831c414e21589042b5c39e7eee0b88a873c25242fba08d306298294c2fc608e32f3387c54112a1f0f05cf87d7c159e086f05979b59c2fca15e50b779d3b4123d6d678bee9c19c2dde0ce3059e8304c123e1dd904328241c1a0e1edb0aed85dec3d8e4486af33c30043fba4867060c828642c320d670f2b8293c3fee0bf706079919cc4cf1db92133c5dec3ef61edb0aed9dd2c3bf6179526625919e2fba17e50af28583ce9da090ea433c7cdcaf4d7067be0885e642c0e1e070f6d8576c2d8e1f7b1df08d4a2af4f0bcf0fbf820fcb98e49c723e3823fce88e42a70f2f9769c1add7da7841d915cabb4f17dd24d3878bc19c60b3d0609824bc16aa1dd930538c29a934f5aa727539469e6b126641154087d0c1a8615b91fd853a9e2fba7aa7067182cf418265a26bd53da21c17dd5aa785aa8776484aa30a70fa18350c832942a78ae28797c2fba7fc7059e85af43b7a6527399382d543bb27b27379383164548260a78f6d834ec6b12688705575bc9e3b72177b0f6d93604ca82092305315ec9e2f321d9536438aa04f84d732784a4858bc2f322a813443825bc2dda1fb10bd882544e9b165278fee9d89c2c5e17990eca95ac455021db91a949a21c1606096f148085bb496057627b513824bc2f322a811ac49689ed10e089eb513c7d4c102609d32913c796c10e6422785758def2f84f0b550eec876e42ef61f7b047d87b6c2bb60bdb0b6d85fec2d8e1dfb05138221cad2a15b4bfe3c5f74107a1fe327e3c7d4c3dc609d315278266a8f8f17e50af294f1c2fba0aef3a768787aa78f6dc70bee82ff4167a0ce30bf75b71e2fba69c7059e8338c3b7a0cef05318204c52d969c786098327a938f0c0104a4824441a220b110ecb8239c15ce09b1069d82cec3db615db0bfd85b1c3bf63be11729824d4166a1d8504dc857e2b98f0c0104a485f743ea60d350f9a832d4bc8e0911068882c442fce1d97047382b9c8a8e5d470ae28338c167a1fe306098274c2bce1e5b0eec821cc614e089b0f6d8298c2bf647e4aea3dca843dce3be10bcc85b1c653e15f8a2a3c5f7412460bfd0fc282cf43ff60ce30aed9ca843d8e3be0af23d391c988d6e47b26a8f2629c8f1fdd046987b0c2b8615af0fb78f264177617bb1b4187b6c2bb615fb0ffd8fc042b720b84a623cf264e88f0bbb0fdd993543db60bdb3faa858bad08f1e490fa9826742b3a1d9d0f4b82adc189e0b5f0b1f85bfc16de1eaf0be78c98415d616eb0f75821cc14e61e730f35859ac2b360c5b06298294c2fc65987326a8f264c30d59878bee85f942bca1fef3a7682a7ac30f17dd364387efced0e1dbd0fde85f32ed0f17dd059e87b8c43c20c13040185714153e09ad05aa877643cfe7f4b18535721e4a8a0800b643d78e44cc54c87b0e18ef8440e23b26b243c7fd43d1944879df088a1af10f1e4505e75621e14ba16a8b443c5f743ea61ddd26c082bac3dd608730f39877ac3cb61f5b062d8fdf413a61f2332d28ff82d60f5301127c9bce2e60f0b31057691e2c9995430784ae82c4c10395d07857f85854431e590705e783314c0ba38f70b575641e10021fc327a19a81c2b5209810f1082f3cbc0f0c0106629097490e62c271e2885924a64a0821043c5a81e12ea0b9132615c81e19ae169534055881ef80e088934035f01eeff6173729415b01e1a16170b0439879cc3bd61e5b054d9bff2b00f4a81057f5a01ec00e0949043385f24bba560078b9b82524bba60bc9041f85e3c8a7577fb8bbb8299c10ae0c570fdb82ddce9e56bfb85e785b9493f6089721fd58fee3dd27272a1fdc5cdcebf65dd305948f3f4bdf575fb8bbb8299c18ae15770b7b87edc16ee787aa4fdc7924fdf60b4938bd8ace4bdf57efb8b9b96beabdf717dd0fa98358c12c632fd2932821cce5f674faad7ddb054473e5203119c5cbee3cb61dbd04e987d4c3e660b331a9f8eca43f2574fb841197e1478fe0d1b06919634ab1f74cd518935a3eee1f648fb862182f3ae1f77b7b33bd87b942dca0b6704ab821dcd0f6767d1adc87772cef71ddd29b487d4af6f717dd193085f3c15d616eb0f75827ac2dca08730539879cc2ae61deb0acd8316c2d360a532cbdc358c12c61dbd10f05c5ee10021e4906088284415617e7b86008592462f216bb0add823d43db61fdb0b6d8261c1a820a0d06a65c9ee84f624e8a93dc59143c8a174ea13dc322c2d16098b0439879cc16e6089b0bf585d6ce995787ba90a83474a1e5687b8bb69b60290f70c0104a4938e477c20bbf0b638271c3b8e1edb05ed830ec1a761fbb041d85ec43f621e3106988f5c2a7770c011d5887f72877717190be1822e42cc60a05047c5d6ee152e08b7193082bac3dd615eb0439879cc16e61fb30b15822acd1aa7740af5dc8ce4b8296ebb8bee85c8c1a0a1e05059e85c6411f22449045c5aaee2fba1f53064585a2c131608730f3982dcc11364d3b0bf585d6c19b244bb84e982cf4114617c30b31522ee3c921f53062a82364f1964d3b043987ecc3d9615cb06158796cba960ac526a582d2c3ce6172b0b1a826542b9209d30ed48228c19094d3b84a5834ac113644cb045c514eee9e60abebc9ddca04a1e5593b8fa99cba4544d493b845a82ad4126a0b35040a82f942c2a0cf729419ee2c1ada0b6d0bb6823fcce36443b0bef82efc197e643b1ec4859e42df61efb0f6d82f6c193a5bc4b21dc3274e789443ba3ad920ec163e603b0f8f520eedfb609ef0ef7980ee9e361e790b3c9cb6c84216fdbba7594f6c2cf216fb0f6d834ece7b62d811ac4990ac195d73db9ac496caaa7b70c010fee9b36c2b52))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x632f3e209b9f4a581632f94af83474f4397d2f8fbb9b21c18ed6d2f8f418230ca85e6c2f2497823a410ae727b2f1c87dda925f512f2a6c8215aa25f5283067b584be1916168b04c5821cc3ce60b73044d85fac2eb66ffca317ced3c3c917a2f84009659450421fc304c89930c11360cc10439877ac56f16c2f8afb876dc11d25282aa17d3854990d642f858e8210cc59d782f8f39877ac18b67f34a417c863c9615702f8f248777416d217690fb4823a419d21fd538e79673ca59e08010f2482044182216110fd38799c17ce1697292a8ef1c18ce0cc530bb82be42d3a1fc328858345ab39f1e49060b87f5c2b9171cf8f2482d9c12ae15c8a0e7d5b3c19ee0bcf325085efcd59e167eab67c2dfc2bee0a2f053f857a4d59f0cc53ef952b3ec942218f2f0354b3e2e6e15c8b167dd13c3cca0835061a8225c899d4ccf8fa98597413a62a4f0fb55133e2e6e08010f2485f743ea64a4f3527826743b3a1e97055b8313c16be163f0b7f8c984a2aa0aeb0b7587bac13d608730539879cc2ae61fb30f35877ac1556159b05d58316c2d3668d53bd28258c2f9e17fd0b9187634f2fa1e8d05b782bdc19820b450af49aa5c5042750f10f082bfad49f1e5f22fe5293ec49e17c326c08358ac49f4d8117de9b13af89f0d650fb29d6ead89f177f0f2f9e6dae89f1e490bee87d4ce66e4b0f04ce856743b3a0a970f4b822dc156e0c4f05af858fc2dfe1f49066482b4c3bfe1edd057587bac13d608730f39855cc3f660c8b0f35877ac16360bab0b4d9323c188a0a450b228791416de35010be782854ad5a38f72147820f4cd1e653930be82bdacd1f08010bee87634171a0bbd0aba8298c130215f5055150a3e2fba0b3d3bd2927dc3cfd4c8f8bee8957c1ac609630be782854e11e1d8d3bdc89d82e11f6539057b857a4198a6f0f30be8d402de1f17dd141085f0c3f7e0b3d0b9182c8c16de4fb70f3f52c3e3cbe69b70622829142c8a1e45051a9c7dada1f1fdd303b8234aea1f0d6f0b57859fc71ee49f6bc87c30043fba0c19050c858641ace1e5705279f83e3fee626706075b83e4e3e44e6a707d583c126239deab07c3004129216310498834a4a41e1f9919589abdaa41f6c7d266287a142d0a1db9047d9ae0417b61db304438db7a881f1f7f0b57823fcc2f9680f86009efdc3fb9700f86008252418820a410488834442e221d970fcb82c5c11ce40770f8b5efde18320a190b0c8293c3fee098f06078763c1662584aaefbc234c3c7e0d3f0eef829bc2fbe43b72e798268c7c7e0d3aa4fbc2cc4c3ed71f7b73b993dc99ed61f784a49e5548aaa09b106948594411aa6af70bbd9ae043db609a3293e5abde180227c716138250c2e861dc73356830ec17b25a20a67bc225c2e6e5077067b593ded542178f21bb5e3de18020cb70f5b876dc3eae0b5738ea8e3dcf2aa2c2704a185d0c2d8e1dc70f6d830ec14760a7b0bbd8591c10766cd512d299ab286ef095f0af4820fc192e0bcf0fbf82bfc11fe169d30be8863c4aa2162f16138cb54654d61778b4b8565c2f2e617d0fb35b9de180209490b208790410e21e7104b887e9c136e0bb70bab8235c1aae0a15383b857a42f1216bb0add87b6c3fb616c7067d8b09c6a52085917255c1de18ae5077bebe90b9ac0ef16c32fdb501de142a0aed2f7e57edee4fa15aeb7dbc57a4b36d4fb7a49c95ce486aa5c5cb3dbc23a449d20c5704c58585416e6175b2e3288814b0f943b7860087f7418ea0a750eef87cbc14de17df06a29cc1af36f52832d9b566de2d3a7df2b4dbd3adc1136169b0439855cc191609eb044b85cdc7f794eb786b18258c112e7cb70fb49aadc2e6e727ab55bc5cdc49d20c8b043987dac15d64636be5bd1804b16e1deb0bf5821cc3ce60d2b05758356c6c7d58b78bee87d4c6f5a09d3110288da43e660d2320be8d4fc3bba0bbd0f39919e42b560bab3d5656cdeecfa41fd062b9fbf2e66f08010f248264cd0ae6bd70508878443d9209c9068082d24f46e0c530fcd8216c18b608730539879cc3bd61e5b047587bac15360d6304b1949748c6f165d0f6e5e8de2fba1f53301b8226c19360a9b0439829cc3ce61eab0ef58796c2b360bab062d8294cadce09d30f718de9c3fc61fbd3243580de2fba1f5306b18258c16660bfd0fa98274c413e1e5b17de85f0c6abd6bd78bee9155c18a60a532dab9575ccef63847069582cacbaae1f2aaaebc20043c9217dd0fa982da42ed21f690474833a43baa1fd53bab82b243d6e0b01356b8358c12c61dbd059982ff4413d6ad78bee8226c19360a9b0b4d821cc14e61e730ab987aac3bd61e5b04758566c175609eb2b7397c143fc61ee30f6e876f43f7a165d0f4688b5c3fe977578f2f893a4e4f60c8b18748d57ab6af1e490bee87d4c2b3a1edd057585bac13d65d578439829cc2ae61deb0acd85a6cb2f545578f2487d4c3f36085b062d8296c10e60a730f39855cc19161eab0ef58796c1556172b0f7582a6c2f560d6304b19e15c84ae159d0f6e5095e3cbe08010bee9497449d222050b009aa5c107a6be6bc2bce11c64c2677ab42bc3114148a16450f2282514146a15d50bea820d4b9ce4d972dcb92e5c3bae0ab72acb56e5e2fce1e972acb52e5e882e5d970627858fc3d5e49970be75765e3cbe52272ccb5365e3c2a0b5f2acbd089c10e61e5b3ff39665ec52e69d505295265e3cbe0897304b8342c2e16088b0439879cc16e61e5b0f758596c64c20c53314b8294ad52f17dd059e85dd42ffa1e8cb14bc777415d616eb04f5821cc14e615730ef58566c2d3656e70bee87d4c13a61ee305998bf82c12f08010f2485f74c82e0c710538859c42d920cb70b0082c04146e1f57227385624182a15e93d0b9a75414a641170f2d8356c10e61e730fb9876ac2fd615e10ec682e3410061fbd059e5045e4f5a0c2b0ef595b9c19ae1799189887d643bb23c26bd0bc314c3f36085b0439829cc18561fcb0ed285b5c3bb23131048c9d05e2f320825066b5905ef02e0abea20bdd39c18a578178bbf9089c10e61fb30ae5877ac3cb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6d321766407ec020ce90476b0404157d89019d93992843f7622b1161364406431e2c27196a92c2b8203e60125ff82bfc2e6e8e013583833dc2d5e1f453f3e638062d1a4310fb00e98052c02d6018fb682afb2c030abf7300c5c7497fda6018662a680415fe0cf70af4985f42d5d9a01840087924ebfe176d0fe19624415fe5bff212ea400497fe88010f418ed9c151a17370ef585fac103608730f3982dcc14d6168b0435875cc3e9a17cd041682974172215c904c0856a43c424acf067b6200649f20cf70af485cdcba0d90018bbb828dc2bd225510b24829249ffe727b390f53ffe18021e830fdc821e417420821156a56ffe1a3a762125ffd8b3c76ce1deb0bf5821cc3ce60acb057585a2ce05d75ffa7bf82db4b5fe1e831874893e4b2a66eff057f8b09c138e0bdb0fdd8f264cdfd6eff851b9721c49d2566d3e8f59bfec59e0d1d302e833dab5ff40ff2e7f87ddc14fe15e90b4e8cb54ea52482eae7fd33fce1fe62cea67fced9c3bd617eb0439879cc15960aeb0b459c0bce1ff0d1d067b857a4a21540ff8bbb822fc2bd27621288553dfe9afe7d7f29bf87db4c59e0d1d057f833dc584e15e910c754dfe3b7e08bf2336832fafaff7e7f0fb6905fcc59d4d7f8f419f9fc3eda3b670ef585fac10e61e73056582bac2d16702f20bfc3474839d7e7f8edf85ddc117e6fb7065f5d9fe3e1a6d3f06b682db42eda747ead3fd21ecd57d6a7f8bee87d4cfe6a256105298274c3fc60b33059e876f42cc5747fa43f8ef84138e0bdb0fdd833147932487aa43fc33142f7e57bf0b3f581fe2ef608fb0f6d82f6c2db60bbb0b9d9d3baaf7f0c01365f87f728f7f08010f2d8356ce71208730f3982a641a1616731a665f6fe3fba0c0d050682af4cd7e29290b63596fe100209810fd9821cc3ee60d0b1eb35c6fe1a16088b043982dcc3bd61e5b0b2d89584822a56e7062959afe18021fdd047a87dd46a616abf860087f74857e4b3f365f832ba857f0aaf10a18e90c6af96cbfa49c90d54ae7258bf0fdc823d43eea3bf0ac5fc30043fba493921aa95ce410f24f3f0f2683034141a3794a79fc7a1cc9b20bdb04f485cecdf657b3f8bf58316c4ac24114a59fc850c748626dd37239f4fa867f0a9d067b5f4fe3f620d3115be5b4feda5e626f2acf82b34b6be0d1d201f984fcff8a1737333682ab4424d613f8fe182f0ca07e7fc504c9893cc2dfa16af2a778cb543e8a6c3f04a68783466625e95043c8e1c419f622553d855b0feb07e08792d0187e6410b216c736e985bd2b07f1fdd0bbd833ecc07e340aa81fc5cdca25d603f8fbe9a072807f088929ef9df7cdfbf0cc53e76859faefbf0aad0b9b8c61c15d61eeb0439879cc3bd6176b1de554f7eb0066c5d30979881c9bbe0aad17935377e2fba1f53336f91b7c2e6e7cdf05e189ba412c6089b0439877ac3cb61f5b3b8082cf413a60c0304aa822cacdbf7adf236fc5cdcf6bd7adf96ca9d11c764e0d6f0b578863c4f8e2d91358f5f37e1ac6089b064d87a6c10e60a7305b98762c3f561e5b0b358202c3e9a58fb040087924e802098106908248415621e910ae49b3cc3f517b5fbd1794c02b6bf759f0b9b9957c86bd735f8bee87af4137a17cca1afc777415d608730ef589584b00e76ef067b5957e11120cc52ecf8777410021e490fa982bac2dd61eeb26be821cc14e61e730fd987bcc19161d8b0fd5877ac3cb61f5b0505859ac2e162561202f8260413a642ed0400879242b920d5505f887ea4124209d10ae88dc7c11ca5480a02fc20043c9217dd0fa98274cba5a15c9317782cf43d7a09bd1b1387d3415fe082d266a82b04f8da0b88aecfd367cc86250a8a6cfd6dbc15d5759f8b9b917f2ab3f173722cf5967ec942581ea2cfdc7bca5064a1f05569380cd43e0d1d3e8f83314a93e1f77063b9ff1465aa529f0bbd833ec3db61fdb05538229c70e27b0aa94fc7f7410f21fb913e39680c10b227c306418e9caa93f789f1d93993542d5d789f84a48f844431e16af1d219ac7c2db609db0f6d8576c2d76177b049d829244f8e16090484822c455256b1f860082524b4060cfb0fed856ec691d7d1f84008792461d2721f26e994c0411360c9b0f4d821cc14e60b730fa5877ac2d96080b3d0f8324411820ab10f6885b4414f26b410ae45e87e56f2250513015a87e82a679b6a50fd7fbcb83d721f84a49dfeca3a61dc9059498feab83f79b7068e85abc2f7e167f0fa2833b4e6de701eac0fd9554431e1eb521455c07e169a0d4d0fba83034141a36f4aff7d57f4efde4e15067b5dfbe19ee4def36d682a1c130e1edb0fed85b6c177615bb1d9397ce49b820c9f38f985fba9bdf6dad06b782a1c2b0e1edb061d85b6c2d8e0afb19535c7bed5de6f6ea8f7c5aec2b761edb0fed85b6c2d8e0cfb19535dbbecdde6555057f59bbe2d6a1eb510c790a2c15fd6aefa70a833142f7e15e9210558bbe1aaa6f40a177c33143dda73c510108a7cce9df3c993cf9553be3fba08d305438261cf2de1edb0fed87ad42d8e0aa704539bf042ea55f6f8f8e99dbadedf5d6f068e833dca152676f8f7282e0c13064e54adb7c21cca1521deb12b05cdbe150e15870f6d830ec2db64602aeb7d15bc4ac21deb043982bacc8620cf6a2b7dc9bc15fd796f8fee82a1c130e15870f6d87f6c18760cbb04a385d1c2d8e0aa7045382bec2bda38710ba9821e43f726fa12b905c9be65aa4f030bdf589be3c920b690bb487da411d20ce90eea87f54186a68af2ad7857242d161e730bf5895849f5e0cf6a037c7d4c71ce17a338368ebb29f5f7daf3b1083314f9da25512d5c82dfc71ce17a30fe18a88c3b5e27c704775f6beec4275af053f83314caa975af86629082aab5f08010f24831c42ce208570662986bc3c6e0a9d2105586bee55e25610ef5821cc2f960a9d3e76895441a6e30b7043c87f0c1232741705ab5cabe18021db73b209097469ee25710524834dc616e1fb905e182e8449e616fd11785a2be2e6e1e490ae49c9ec567a0c8b04c58c3a410e60b7306628226c2eb622052e329d11cfa5e) (ReplayFast.packedGroup 6 0x1f890b5d856ec3db61fdb0ba38261de6c18b6184629332be6c31fdd04068bcfc2c3a541104be8240c54118361868e82c743e6e083f4ab085db4179e1e45062197054b0062339310365586f10eb46106b682db411da08ff055f85efc18021fdd067b82f3c2cfe15e9062185b94101ad661388e9ce2c9272435516c094f8c3eea0d41069d82af412121edb04819f513acc31fdd045a85d14118a218f06b785abd84c26dad0b2687dd4157a090351308327c67120d090b5d87b6cfa89a261bfc5922eb84c30a8704c387b6c3fb616db05dd856ecbe726a21064f9fe2c2fddb461a47d9afeba8c30b69051a893a56f420c8b0b458262c1a3a16dd0439879cc16e664ed044d85fac2eb63a6352a088da4833a2b3d049190edc3e6e6a9d3fe267e861a721f377dd06be86d0ae79b6e7d0c5db5c282685736c06de86186a0a357820893a3cf4317990eca87c94650e0878fdd0e5704188a0a450b22828d42faa08355250835b416da176d0fb6b2a842d5e0abf0fee8234d2342dea10f37825bd51425a7f05a8924e47b124f1b055a824d4166a0d3b059d879e43db615db055382e9c3bf615f90bfc821642c4676c3055e646863fba08d30b6187b0c13860c7f164c855fbbd43a8a13409969fc90f609355b5082cc42cfdb6a18bd8834ec3db616c70fee85efc2cfe080d0f26823d43eea527d0f5182af395430c010fee8234c10ea0a750f97829bc2fbe1ddf04ef82cc416a2dc810ed8834ec16761edb0aed82eec3f0e3c990456878ccbbeda4a1867f820fdcc42c8a106b785abcff8a08ff45906a286196a6e46e450e848415fd88a1c850877743dd64c0d1aec6428610021e490eee82bac2dd61eeb0439829cc3ce61fb306458762c2b16170b7d9085fc419120d210ae4996fc3b225886fd90c20043c9215890fa087dc413024dc30ae462c86182a15e947109d11d3a423be124ca829343b8e15b9061d8aa04fb4d9d21b32089f1c2ef61f7b0f6d8576c2db61e3b0bfd858ec96060c4d0fc6b64843f323160ec90c30041a820bd90b188218461a209b119498ea44181209851449684863fbeae210fc78c98415d608730ef589584d0adae21844b85cdd2c418e2192a88f8444f8e20911efd658863cbea7c0f310ff4058602d3015810830542fca15e56410adf05b04287c1511085ddc151e15ef38df953b4c82da221840085f743ea6d901042182fa42fd208190bdb8783dca0209d30f2d8256c2eb60873053982dcc2f960a2b04c59d6b3b043e8216280876fbd0430b1d0f8e85ddb9043173f0f6f82c759f81b021c810adc0415fd9021e7e0a00842ebe9bc17be060087bf8217ff4de0a1f03bf83afc10b27b6404137dafc1c9e0bdf039f831edf252aad403ef83e7c15be0c343c15bed9010bcf79f070f82a7c185c7953b4d0ad87c186a7876fc2beedbc1bb3698b3b378393c106a785cfc3b7e1daf047798b3c2bd2d5c0c9e0c20042fba9dc105da85ed43dbe4a552cea87a333b8315e966e082e3db201cdc18547859bc115e68576ae0c7a0ce3a995c1d84087c3419fe0aff0bbfabb052382b1c1044b820043cbe8ec10b40a8704ecfdb1c18b338295d1d8191c1860b87f5d1d81a1c18f32830542fca0857066b823a43e3a71bf22736bb062b2e1eb74760c797df2820b690bb487da411d20ce90eea87f54186a24e9064582a2c2d16098b0439829cc3ce60b73057982b2c15d6089b04f98272c1356096b046d85fac2eb694c10bb685b743fbe08ff7060bc10329839f417c6087f7c11fee0c132767e30711821db5049f82f7c3aee15df0b76a3903118308ff7060bc104107ed1413fe278306111e17b72ba085fdc3d1e0c1506629b21b3e8308010beeaf50516821fdf52a085fa43fd2088f0b2785c042f6e57410ac785fdc3fa20c15066282c14a34e080ec5a0c20042fba589116fd85e8c13061edd0f66992c42f6a09acdea0c7d4c1a3a083f6aa0962445bf617a30ec9822cc13a5d541f2a087f7d4a81e541e2a085edb4a83256137fe715062c9e61c337ef7e50782820b8f0fefaa504a506c940d4a0d7dbd9283083f047f833dc182a6d3ee8a0c305411fe6d3ef0a0d30044ac1a1418451926b382830d6d05b685db43fbe08ff6b20b3904182a0cf6e720c20fce8fd8e41a71c83054198a57beeb20c7c743dca0b8f0f24a12058b02f04159208352589029b816fc09ba2c10e608133c176c9063c9215c94120b7e042caaa5810b1a609063c9217dd0fa9b7e0413a61e5b04ad8356c10e60a730f398226c3f36171b0bf59ecfcfe6a2561060982cf43b7a09dd0b3182aa47e7e0aa2f820c322c2d16098b0439879cc16e6089b0fcd85fac2eb66a7eefc0c7925570225610ef582fac2fd608730539879cc1a161e0b0b45a6e042b9208010f24a7a0413b99b818f2483524ed15ab818f24ae6042c6acd8106a482774dd16768b2317879cc10e608eb0bf58316c3cb60a73064d9a9fb9b03d581043987dac8c5e09dceac0c7924191615c952c0c2aa413b9c581869585cadb1021f2adcc0c20043c921f530f6aa52051d02173304ee984543f360c5b0b2d821cc3ce60b730b059ba2c11169e81a2c887ca42b120d21040463a063c921f5304e98796c12b60d5b0bad821cc14e61e7305b98342c3f161f9b0bcd9ecfc13160c530ae4a0a0419c61f7123df9c39ce71182818bee93f1c107a0912ee40c30043fba0875053a8777c3e5e0b5130e9884e43e5994818f24835241aaac481a6678277309030aeb0f75827adb10308730f39855cc3bd61e5b062d85a6cd4fdb081867fbf4058602d3010f2fb3c041a9e173f0edf87cfc2ffe99017980b2c039e03b7016b808210c157db701858e82afbae030abf0fb682e3c100217dd6c8082ed42f6a09010f8096ab4e21659d4e580c76fc3edad500f980c5c74182a15f6e980c7e3c187e16bf6c80877fb860308010540ab403fa0308010440832043c2ed9010bcb6b40610021681051bb64043b6db501acea96ab3aa03173f25ff876fbca03165504098a1238a03171d0afb614063fba0b03068182183b203)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae57798a44c419cdef318fa9b9cc417d617eb0539879cc13960d5b762879cc63ea62ca9599887b5412aa8b310be18274c413e095b1ff8bac4316630af912c8b9543666317dd6f0882cf596220acb0b65821cc14e61e5b064da75433a63a2d10f2fa54c35a630d2b0b95821cc3ce61deb1654a84432a63f1314298794c6169a0d4d0fba9f6fb0a63d9314ec8955f4155dd931d498832bc118a748cd498c5abd926308c5249c983cbe263e1310b3f835bd226317453a46784c7bda2afd17218823a415ca1fdf6118879242f7e17372ca585fbd8c620995355d85724a15215a95f68718c62fba163514c4834ac1656172b0f958336410e60a730f39855cc3bd616cb05a585a6dfe21c2318f6a825543ea609d30f2d8356c10e61e7304a582b2c113617eb21dda60c5caa1e431c21887ddd88631e9d6c18610c7d7a208f73940b60c62bd2670acc18c7d4c13aa1e5504aa8274c413e1e5b04ad8336410e60a7304a5827cc139608b9055c875e481e6eb10d7e8c760c3f06d5d173e8834dc3c6ed651042b79f462f7e9bd1127485a2c3ce617eb0fef8b2a337a3abd175e8f594419edabd18bee82f7c11ee0b3d0f4e9fe842bd21deb0ff590b4c17de08730ab9859243eca1695068c9fe2c2f960bcb05b889ef3aba308e9057285efc2e6e1fdf0f2485f74167a1deb0bf5821cc3ce60d2b0b458356da2a2169504ca857242b5217ef3b45834757da373c5334577b46100217dd05f485fa43fd217010f478563d41a2d6510bdb82b94dc7245f5063187e8d65a208730f7987b2c2e0a1f050f2a87f4365a30af30565823e4132a6b54d168c20042fba1e83119085b1c138e1dc70f6d82f6c18760d3b0b5d87eec10769f5105f485fa43fd20d0f0f478563c92723c990ba28203d41a208b9371c835942f6e1e0f0f4e97ce341a31f5304a5821cc3d961e5b50a08274b3ea31e490fa9b3945bca2dd51048a83454162a09d70ba48217c14be0977249cb524411d20ae50ba2834bc708e29890fd7834ac2e560cd90439879cc42e21fb305a582c6444d5dd518b9bb35433aa317dd0fa9b78448975cd51eaa8823dc3eee728157287554611d20ae552a879546dd761662d2a8cf265a9229951068e859fd5ca217becca8e84443ce6172b06ad85abd42a2915168a8f85442c69915184ca9fa2bc2a347010fa968547fca20bbf3ce9879bbfca379f30ba2835bbbca315df05ef832755ca3080d29c5739463d3a63b8c728f824413ba2f2916547594618021e9d0af4a9c458e2273c521699f9ec1aa20a87052485bc42b621edb04d08d09b64a30d39050a8230c3efe9c5106628d98c193a32d53cb790bbb38a30cc556287b1464efa09d2d628fbe441adab851067f85dfc112e1e5f0fef82e3cda7dc451863382bdc12eeac90dc28c5914193a16af3caa9cdbc65aa6c3f04a6858343c1a3d3d19988a5cc10f217ed05f687fb42ef61edb1eaa7be463cbeb29144c8be64419fe9d91064ebae442b1e1e8f5dc8a8e454b228c90ddc8c29142c8a744756c87ae46193afd9152c8a32458722a3910aef8345c3c6e459ed1c8c7f0cb121c39185ef85c5cda7dfd91852285914e88e8d90cec8c2db42eda0bbed6c8c203dab2217f6c6c8c5abc1ade79554ac875646cc82959193e38b645a921a591b26a9e55465aad490fcc8c2da411d20a354e48b264463b209f6e4c8cc765592189918f2487d4c2b3a1d9d0fc7827fc3cfe1fbf05b683275dd2208e918ec82bdbdd2315dd057585bac13d608730539855cc3cd6166b0b4db4a443d5e736f05a6835343cea1ef50be6826b417860b2328aa6ca47b9228290e948c59143f8628212ed89cd7ca2a98291864e82034f2de0d4cee48c7a74cb3d9c91b0a08fb6418cdac918ebb85edcecfd8c918b9787d9c2fee767eea48cf2648ae59491860087f7455423fa106a085b6c3db6177b05439934c51821fb906a682a0ca775b0918fbfb42473f42177f40487824611d2a11119948277301231e5f5f887fc4687760b3cdf88fec4415fddf118ef585fac103608730f3982dcc3be6168b0eb9895fb2e236c152c0188ce34e2359636388c353440427dbefd88c33fc3fbe0b8f044bacc43d6231723066c87c13962317190be1833e3e6231fe526e06cc462e6ed461608887c743dca7887347da12042edaa511247db9444179ea1110f3982a6c1ab6585164888c2e3ca237e8b05e7694461a16170b0445821cc3ce60b730ef58796c1536e110e488c7ecc3ae6087305b987e6c10366a7ef088c596cd4fda1118b39996538223836167d0b3844867eae10ef08c33642e462529269d6b847b2020abee708fd844f10e68fafb08c35b416da1f6d0476ac0443d9e082f06ab8273c10ee15cf0ee7857a5e42208f50406afb83e4230c016170a70443cca176506728233c3e9e52d30f0487bc4438d9c11fa08b3044188ab5e0e608f1605e082b410fa08c22d56bc1b41186008d79c3c9216db21aa87b6c118a16bb0ba79530c67126a2105948233c3e9e5fcb0ae46c0463c8a0c430b72823fd5ec2083f0bdf87f75ebc216b50af4827a42dd23c990bbb823dcc9b20bbb0bdd924e486aa1edb0aed8898c1a7617870523b0f846e7e1f75047a82af4a64a1e030f18859b4125a1db0e1f0c30043fba0c0d05068a8241a8232290b3e8806410da1db0faf0e0784157db5e1860087f7411a62d8121aa9f7cc1a760d410ef287b6c161a1e3104848251c2e8e0d272bd6857b4dc4a0c1d064185acc3d2581e1867bbdb842cfdbee18b2694f8c130e08b50fed9578c2b767f82fb70c20341802fae1047ab0b8412120d416b3090d53f5c30c01179f9c474150e0987045a87b6c3fb6218f2ce985b6c2b7684e123128592385c30c010feebc3841a820a0d0f18ba3843db61e3b0b63a1384116a738b279fa14042c9a097d055e61386149215bb0fed8261dc1c20d4cf470c34ec2d762d81045a82923e1c316db21aa87b6c116a3c48f070c30043fba164d04be823d4157a0d410581878c45851af618600825243c821e7104b8875c418ae1637049b82cdc2bd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd70faf830a4159e0b2f04378dc8c18be33a31b4196e0456fa16310bbd88dcc3db61f991a13693277192c4c984178355c3f9ecc48dc64c3004129215e92207879c412e2092904db85a748d721788c864c300414821d970bb382b9c11ce2e532d5e77d261802f74905208245c2ece15e924e37dd275292a74944a482f5c173e8748d3a4ec2457b1216dec3a4c300412921fdd046982e8c1326161544a485c54192a1f5f05e987e7c159e0b2f043787a74118615e9265e89f1c6e4661ad28f7859242ef61f7b0b1887b6c2bb627730b6d8289c2e7a0d410f118efa3329309bf0f5fbb12352931e8378a4a25263efeea48f8a4c3004129208d30b8a8325417ae0b9f0faf87e7c159e0b2f0437830542bd251ef13e385dec3db6e1410b6d85b7c6e461e9d0b18859241a8217c1041088dcbd493b0910b0a820fc180209496e24879c412e209b706ab858dc2bd21e9d212e85e23b89308ff762467126148662cef624fa1243fbecc49da2498b3c14860bceda24de21cd1f6d0917224c2afd4893cb090f32822d4196a08150b0a82f957311e849869ca81256092d090c424c7c35b2024bfed824c264c142a83890fefa640340930c45052285914106ad09104c9828550712f38953c49d13c2b061e8304319d9b44b7a8788d3c4c22bda712166ec3c4eee242bd2440eddc4c31dc14ee1f773caa8da0cad5afd8917417ce262e5e0c6f69c4ce3dcad5a795551c4d27ddfb12f588c1c4c7c3564a1fd89a707825237b13cfa157d07762712029d89b73e85a74431e910116139bc53eb130ba3046e85ec413622e830b28827b45ae66af6fcc4ec944151db989cb4482bdc10ee167719e3879dc12ee08570ebb8319c3c8aae8950c4c32c492761e831654877ad8e12087374f8831db5d130d6d05b685db411ee1f773b10bcc232d131e490fa9b2a254512159d054b822dc187e09ff0be7879151ca1ca898ef38275c2b3e08df0667879155a623846d144c33fc112ea4890f22825142baa17d5293d85b3c12ae1f4f0467832753e12665d44508573b491308016f8485a0412ae0cd7227385b5c193a0d0b0b85821cc3ce61deb0f2d85cacb2762ca905ab999743c6e176d360377c27ee120bcecf84c35b416da176d0ee7bcc242b9df7098fefbcdc41ada0b6d0bb683275d611c7098ef585fac10e61e7306958356cb275eb098b3fbcc242f7dcb098bbfa4c24179df309a79f90d5492724dc4c984c791419fea309eb58a9dc4171eb1090474bb4255ce20976f684d601d1a12ce710633634270a1217d70b97875dd1ce224e930528b7ec17bd8509cc84b842449d2781d393d6642712126a9d05ab932f43c6d8909863b999743eedb109c378b87c42e6ea108f084f39c410ada109844b87f7c3c928a09044497db4a5da52830439879cc3d061d83069587dac15d6168b0f8d8356cba5a15c97504b6826d9e6776d0aee7a827b812fc091b3f9100b1413e5f13940b7025f812ce71063b823dc3eeec80976047f0272e22df1116547702673464e032f5d7b0263fba08d3067682035ca620a8704c387b6c3fb609470ba385b1c154e08a70af68e1c4b0f243073b627202611a61e8305a18790c46425c154b8885b1c3d8e09c70ae388ce43eee1edb0aed82f6c3fb61fb30b399380c150e15a7052387d1c3d4e0b470439879cc11ee15ed179f8e1c411360d5b06768203411ea66bf04b18358c833a430704918770c14ee0c3306a287cc43f2a22990b16824b4126615e315a7797c7a3e20c773c9d823143d062ca90ef5821cdd3e30aeb39409a8943eee79a53a46823dba3e31e9d47389e4ebc3e31de704eb8567c1a5e3847069587cac10e615730ef597db42d362ca904bb82a74c14a4cbd052f8c44410bd86f18572835943ecae1b17cd8bc6c5e5e2097773b882bbbe5e3ecf10f4188c842d8e09c70ee387b6c17b60c3b0b5d87eec107681b0f678f93c5e9e2c4313940b53c3e9e394f14b889f3f3a9e377fb4a78d30045951e4f1868e9422c2cee0c776fb8ba3c459523f3968787a3c6b82a9711119c87ddc9c06432d047b743c659521deb040d821cc16e61df30eb9895fc8821df71bbfd8b2a4118a6a253a46877ac3eee167f043982bac78d5e7718f4eafec34ee30b8f56d8b79c4111208e959b88779c13ae159f1c238aea4bed9f371a7c594a0b66e31737044b879243fbe29994ed8b71c4beda52ed2941821cc3ce61e830ec187e0c59520c0b06858252c3c560d2b0fb58226c2be6178b06ad8336c17d6081b2e96829cc16e615c90b2585e6c3ae6a271185caf9c4d9e61634df38d81442bb9de718f2fbd9c43aeeae718f4eb39c641be508ac738c7a0ca115f671ced8b8ec5b8e28671042b9d9057f62a070c338fc9c4e502ea710633afec42dcdea719274b26c449f2e07122e27c9c62d2a0d1961389ca05d8e20cf6d138c8ce442b1c271840087924182216110fbc771c61596c3b10b657b1c7af62d0710f418b2a43bd617eb0ff5821cc3ce6157306958356c1796593b0b629a02c589e0b7104718b71c2c9209b52b10741c649f27ac57038c8ce4e43da07184008792418e2167139036fec6ff424c79119085b1c138e1edb05ed85aec3f767410ebd8c20043c920b690fea893a418e2167134058335cba424c79119085b1c138e1edb05ed85aec3f768eb0f1d8c5f2c3f96c3b18439829cc3bd61e5b064d8ea633b63168b2c0e8c3a35b630c350572835943ecae1b178d8be6c5d3621e1f04bb939f415ddf9b1b0a08319c13ce5a790b737a6c61962793b64d8c7a0d88620cf6f8d8c215c19ae16d73b20969e3c3631d770f77939f41a3d81b186588f26589628eb13c9d875dc3dde1e9d798863ac610ae0cd73b20bcc43ad6308010f24835b416da176d0476a74c411020c810608828442c221ec9068b85c5dc1621e83119085b1c138e1dc7249c87b6c17b60c3b0b5a823142e8a16bb0fdd820ec3ece0ce75c5882b943ecac4b1b0a08319de62216e6dc58fbcc411d21fd530a08319de6225f390b738279c1a3208d91624782c7aca2c931063387d9c11d2) (ReplayFast.packedGroup 6 0x9599847fb4e25fa01a599d8488264d73320a1505e76e666107e08ff48cc832dc3f9edfe941c4b1fa41a3a1f6d45e46466611feee99474c8255c146e0b572b569e3dc3edaa568f74cc23fc3e1a8389658463a66179e08ff6ff4a9e241a3a1f6d73f469a663edad90173f483474192e9fe905e766a663c8ac299068eaca643f3e1f6d4e246ca67ac029569048b8785c146ec7c8e14cc225c107e17374e4c9ee2c157d9c9984af87dfd29320abf0fb699d552ad2168d3e256526611fe9f19055f87db4ceaa95690b468b57d2052e3690fd9859cc2bd208730f398325c11360d5b20ceb7c643cde0caf06a2947cbbe336ad93ef967c66157e1f6d33aaa55a42d1a7cf316af6dc6618020949069cb7fa410e21e710ab8878a412521fa70b2b8775c156e0b810fc0ac2441326a31941f48331527d1a3198fee823fc1ada0b6d0bb687db4166e09370b1b9b0e4198a8a19648c82a1c130e15870f6d87f6c187616c705538229c15f638713c5c961e392331fdd0469823fc1a9a2021060682af42d8e1ec704e387b6c2bb60bdb04bd85dec164e0b7b0ffd87bec3d4e1fb9043c859e470e217590ba982d4c2bc60c330f5985c4c156621e9049c628663fba08d3047f82d45cf4261fd6c0c8353440420c0d114182af516c216c704e3826d43e6a1edb05ed857ec3c4e0b270f7d85d4c3cf20be30b1985fe3b0331fdd047f82a1c130e15870f6d87f6c187616c705538229c15f638710fdca80a44be60b52eff4c257d3fd308ff58488264d0712c7e90fb6a6da4198a1f7f53f479fa717924bfed3f4c23fdbb11c7e9847f87afdf3121e170b5f85e7c3dbe0cc54c80829142c8aa788d9f4c28542c2a0876c9f4c252411fe092955348355b07d308895cf4834e43c8a095f0f24a6da43fbe52ed2941879cc3d06168b0f758356cba5a15c90658b682373d3a9e90fef82f3c142ac9e8d4f4c257d36d1c9e986628257d7dd2178f0f9b8325c11fe81e9041fb29a303d30a450b22b7ba37dd3178f567477ba79dd20c0106208290565d1cee9fb7487dfdb5d1f6e984a48234c11fe1715064a87c3c173e1f9f0597b672410dddae9860087f74107eb2e9060c828642c327e0ed974c7cdc11fefce9048b87afdb0420a1553c47f3a7b9d251255848773a611fe0993064ba0e2359d308976874834e43c8a083f5474b13a410ae0ae53707713a611fefbc979b88264c14ce0c570b7bb912351d308ff050b85f5c106e0a3f7624743a611fedf690eda8285c2fae0837051fba1242d9ddf69847fb9da517920871043387f5c12ae0a376bb4ec24413268388f3b4c20fc192ec4c9584887dfc11fe1f37582466da63e1ae368f5b4c23a4146a0c6705bb85edc12ee0af70fdbbf1a3c6d3c5697534a55a51ad2a569043b85b3c3bee095705b38333db7818d698ef48799c2e1e0c8f5334655a63fbe0b8f4e24695a61a72d968e2b4c7e3c187e4b11793482bdbb2d30cc575348797c100208ff4b3482204190208110fd38305c2d2efd013167a2124142a1e8305228591419ce1f671c7b95ab411fe664151c4659a6171e1fdf5334d8b3d109215830bc1820d517927341042b7a9a62e3a0cf6d534d09744455ca69d92887afd04d1f2698b8e98b3b64d30a15060a82d3c3e3a1fb6d134c79cca5d9c2698517a09a6ecfe9900fe34c2da42ed21f690474833a43baa0c350fefb51a3e8d30cc54ec46d1a726121edeea34c252411a6d2a9069cb5ea56b521f15064a8575c49d20c8b0b458262d3b6208730f3982dcc165e089b0bf585d6c118a2ca911029c9ec567a419d0b2f8317c1246086f059890993af530949046982e7410ba0cb712748322c2d16098b4ed8821cc3ce60b7304d78226c2fd6175b04628b2a4440a727b06b19067412fe087f0ee185dbc15da0b5106568ed7c8421b5a98600825242e6e24e9064585a2c13169db10439879cc16e6094b044d859cc2fd6175b165488814e4f62b3d06b19067412461dc3260e8b57c11feeaa904888344416220917057387c5c11ce0d451ac4834ec16761edb0aed85fec3bf63b44f554ec244cf6eb2a90bbb92a051211b2a9b9409aa73a553cca904388219c2bae0cb70f5b8255c10ae0c153b3fa9805b2020a36e654c252449d20c8b054585a2c131608730539879cc16e6089b046d85fac2eb6b3290ff382f5c3ebe1fc90567855dc182a0cc54b9485b7d6f4264ed12b0a95041a3a0b1d0b2f8c3a418be1f9f05978f84516c19729ed9487a0c76ce1f9f0f4e901bdcf92165eed94dc9ec440a30e9062f8597c165e795545b06cca71a5209970b5b87bfc2dee1fcf0662830556122099341c487afc76ce30e92207634a7d852a2296c94ac244122e1f970bb389584198a419d18749271bb2530c0104a48264c2c2afe290f38825c4136e0d570b1b85e2411860cc50f4e91ae3fc530c0104a4a58a412220d110ecb876042f9209170bb387a7580519629f91482b34e4f6406f0f41b28a43d3aaa2904179ca0c2afdaa29ce28b2c23945309bf4c808273be45308ff491487a74b7fd9229b54ea0e25a051a22985338315c3dee08770bbbb1144142ab090f614c7c351092d9011db383474e4f6096320ce8881461d20cf73550ba0a43f2e0bb70bffb40a3d05367b7441485d9cd539882986629c03cda1e9900e814e6404d539902985219600cd1a9a0298fa28abf380530cc50af4826c484ba0d3b059d85cec550216490f6d8576c17b608bb0f939e893cf9316ed4a4869f2612becbc8e3e4c58dc13be9948fde4da3ec3f2e0bb70bff82ffc3e7ecc48e5e4c325d61218bc9860087f74188a0a450b22879158b920c19050c858641ace1e570f878293c181e0bf70ffb9099c17721db90f41828557b120b4ee2e4f5b24107e0c9704afb0723b3930c0104c98230c6e4661ad13e3858c42ef61edb0b6d835043f323570e0e4ec2441326c4c94764b6f055d9216374ca46bb263e6e08ff592863b2618ae1ef70b7bba123ad93df4931678560db2021e8304319aa844b7a90c9041fb2b242dbeb090e564c3004129208d3526485c54192a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3261057bb56643dd6a2690be7774e6112ea7c904c9a78e56a7217d70acfb78e36a73993904eb825dc2f3ed599066797db415ca087306958e11b32731737047fa0fa42eee16f77eecbba650712b1d90f32822d4102a0be50b3ba86243cedde39c1f4875db3c7308710fd38775c156e83e9062b7d8e611121f3753e48264c2c2a0cb10af487dfd7471fa39851aab1637473ee99551c82f3c11fef468d51cc5f7411fe0d390f22b00e42ed21f690eea87f54186a7a11461c834f4102e159f061fad1a43edafc68c61cc20042fba177f6c1c82fa42fd21667052b8343c1172343f1274760e6112ee03906b682db42eda1f6d0bcf822fc197e83596eac780e63cbed468d01cc2bb5afb1c039c7ec82a5c3f1e0c3f0b5faf3643eda09d505ea9f13b1fb30b8f0fef8797d3531d7d9ceec87994186a177f43ec71f67ab3217cec3ecc797c3fbe0897067f82e3c11feddd971ec8222415caded96514bba6584d1e3d9d848af76532b292d9516c7f767bdb2a228deecfba653531ddd984c9ac2433bb3f8d958488264dddb2d1d90f8685f750bb2093d6accbba64116ad9d8c2ecc2e3dd3b2d59905e77676611fef1d979847a7661a72177f047fb7165e3b30d1d52246c766196aee98e8ecc33fdbdb216bf0bbb8785c2f3e0a8f051ba7b63bdb31f6d4db467b67ac0283e8f76cc22242c2a0cff044baf3650ab21e49456c834e4171ecad904eb8567c2e9208c90bcf9e8443eda4594e56cc7f7d35318ad985c78797d45b21fdf496cf28a43eda5bfed16cedc64139e16cf04aba9a6379b31e490fa985674116e1f8f061fbba642d7e1f6d0aee92c444abe62cf0be7834756e31f8d985b485da43ed208e90fea85dfc3cbe17dd0fa9823fdbab20d1d61ac878f4127a0b630bb187d8c172e15b704fb8b1841916168b0439879cc2f961f9b0b398214c3ffe33c70f4e856fc3eda7b5506178331492722c2721aa981fc10f25355048c83094143dc359d848a0d662d3aeb690fb692a03bab30cff58488264dcab2eb690bdb8319c3edaa2297cacb0563cab3089760acba5650ab31615774c7e5663c9208570ebb9fdb332b3b3e9774c7a56611fe7a1159f48225d22b21df77a3485edb22b3fc690fb687b7d9451c1598400b3964150208577e34858543edaee99051b739663c9215c90645821cc15e6094b056587f7d64b2b3e9752cbf1a43edaee9965147a96611fe57410efb85fdc198a657cd92cc20042fba0d39412c82fa42fd208b8c12cff1a43eda0abf6e2cc23fd461208b579846b16618021fdd0622829142c8a1e4557cc877a418320a190b0c8359c3cae170f052782fdc181e1ff72133a81642d1e1f6d71b483054f21da0598f86876e4196a0c155934afba416da176d34076be661802094951cc8790410e216290fd38595c3bae083706abbae6561220a15064eadc63d73316370fb6b6405c6d28bc905db82224182a0d1d49f468e663cbe0b8f0fef8325d4b320c170b4b82d9c19ce1f676accbf404142a9598eaccc23fdaed1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc97041f833fdec72e7390f22828d5f472ded9055bb1f642d7de739f59c82db42eda08ed0f9b87dfc2f7ea0390b3f7ace7d6d2ded905c7b74e4152e08b7055b830fc2d7e) (ReplayFast.packedGroup 0 0x257c2f1e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| pos 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b47 : f 47 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b121 : f 121 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 94, 97, 106, 113, 124, 128, 136, 145, 193, 212, 215, 242] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 94 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 242).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h94 : (2 ^ 94 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h94, h97, h106, h113, h124, h128, h136, h145, h193, h212, h215, h242]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 94/2=47 by decide, show 94%2=0 by decide] at ek; simp [b47] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b47 : CertH5.Sinz.extAssign p w 47 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (46, true, false) (by decide)).mp ⟨i, (coord (q i) 46 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b68 b72 b96 b106 b107 b121


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof (Packed34Bank.R1.main Packed34Bank.L1Proof Packed34Bank.L2Proof))
