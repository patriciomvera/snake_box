import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(62,true,true),(59,true,true),(26,false,false),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(62,true,false),(59,true,true),(26,false,false),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 118208171548823) (leaf 118207768879239))) (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))))) (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 33537051025429))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479)))))) (.fork (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 64324987412501) (leaf 64325524299797)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575609))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 44535120437257) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))) (.fork (leaf 128107132035271) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59929625501773))) (.fork (leaf 59929625468997) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 130306155323533) (leaf 130306960629957)) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 52232238784583))))) (.fork (.fork (.fork (leaf 52232238784527) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 114912724066449))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 64327135158293) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804250415255)) (.fork (leaf 122609976631447) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 123709622509769) (leaf 136904298930391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568856))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 1810525) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345490641))) (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642313)))))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 62129722466349))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 62129856913489)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 140204310323415)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8523833451) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 139105067245789)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337))) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4358455) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4473255)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4506031) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))))) (.fork (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 97) (leaf 20341837570051))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 40134925950983) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 24740957888517)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81604190059559036492267526) (leaf 114908697059465)))) (.fork (.fork (leaf 119309428007063) (.fork (leaf 2080612379) (leaf 3959660571))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 125905692565637) (leaf 30239724216359))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 91277957880799342247591950) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 67624193450011))) (.fork (leaf 67623924883483) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 96114251522628260181950494))) (.fork (leaf 12953575613) (.fork (leaf 124808194449539) (leaf 99135164195684672269221896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 61029271347279) (leaf 61028197556295)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 140848787191138354948751506))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 121510330785941))))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 65426781003799)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 7718396003) (leaf 6644326435))) (.fork (leaf 65428391780451) (.fork (leaf 131407143526567) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 1957999)) (.fork (leaf 62129856946281) (.fork (leaf 70926084202601) (leaf 70926084186217)))) (.fork (.fork (leaf 62129722499121) (.fork (leaf 68727597867109) (leaf 68727597867061))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 113039213249465437307715638) (leaf 66528440393833))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 4260103)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4227361) (leaf 4292897))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4292909) (leaf 4358453))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4292941))) (.fork (leaf 4309325) (.fork (leaf 4276565) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4227429) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4505997) (leaf 4456863))) (.fork (leaf 4489643) (.fork (leaf 4489647) (leaf 4522461)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4489711) (leaf 483347))) (.fork (leaf 876579) (.fork (leaf 876611) (leaf 942147))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x52e012e8717418b808ba085d801707e741f3a079c1b9dc1738073a1d9d06ce02cec3338133a019d0f4e074ef034e0d4e82a740538393a0c9d812702274013a1f1c0f1dc0e38363a0b1d018e0e8ec1a380a3a091d008e0f0ef838701874343a0a1c021d0e0ec1838083a081d000e0ff6e0fec07ed0df682fb00fb61dec0ded02f6867b027b7807b07bb41dda06ec1aed82bb00bb439da0cec04edc11d801da1f6d07b603b6c36d816da036d0eb606b6fc0ad832da096d00b60f36839b6066c1a6d0536809b071b706360236821b400d83f5b07d603d686eb41758075bc3b581b5a05ad0cd604d6c03583d5a0ead03560d56e0aac02ad0e56832b012b608ac00ad0f9683cb01cb7c3658165a032d0e960696814b6092c012d0f16838b018b70d160516808b43858185b02160416800b43f981f9bc0f98379a0bcd01e60ee6c1b980b9a19cd04e600e6e1ecc0ecd036686b302b3602cc1ccd0666813302337f00660fa683d340e98369a0b4d80d3075341a9a054c094dc02983c9a0e4d03260d26c1498049a1c4d06260226f0426002687e341f180f1a1b8d82e300e343b1a0d8c058dc3318131a018d0f460746c0d18351a0a8d01460e46f832301234111a008c1f0d0786c0e18361a0b0d01860e86e0d0c050d04868043078360e0c060d0d06828300837870303034081a080c000d87fd03fd40fea1bf40bf5c07e83bea0df502fa0cfac13e803ea1ef5077a037afc35e815ea02f50e7a067a813d608f400f50fba83dd01dd70dba05ba80dd43ae81aeb02ba0cba825d402e83cebc1ce80cea1a75053a013ac38e818ea0475043a003ae1fb40fb503da86ed02ed603b41db506da816d066d7c1368036a1eb5075a035a86ad60ab402b50e5a832d012d7045a005a87cd41e680e6b0d9a059a80cd43a681a6bc0a68126a01350f1a071ac0c68346a0a35011a0e1ae0c340435041a800d07f560fd407d50dea82f500f57f8775037540baa19d409d500eac3da81daa06d50d6a056ae02d41cd5066a81350235600d41f5507aa81d506d5782d500d543aaa0d54055504aac02a83caa0e55032a0d2ae0a5402550e2a831501156085400550fca83e501e57c3728172a03950eca06ca816561994099500ca87a503a57034a0d4a82a540528392b064a024a8225401283e2bc1e280e2a1b15058a018ac3a281a2a0515048a008ae1e140e15030a86850285602141c15060a810502057e00141fe507f281f906f9417cb01f20ef2837940bc833cb8279007943dca0ee406e586b902b9405ca1ce40ce5e04e408e5007287d903d9607641b6505b280d90759706b202b28259402c83ccb073203328699414c804cbe1c640c6502328219001943f4b07d203d286e941748074b8769036940b4a19a409a5806907a941d4a06a41aa5e0aa402a50e5283290129608a400a50f9283c901c970d92059280c943a481a4b02920492804943c481c4bf818906894144a02241c250612c0848104a00250fe207e2e07c41bc505e280f1077160dc405c50ce282710071787b103b140d8a1ac40ac580b107314198a04c408c5c01883e8a0f4503a20da2c1688068a1d4506a202a2f8251005143c8a0e4406450d22c1488048a1c4506220222e084400450fc283e101e161b840b8501c2876103617816106614130a01841e8583a101a14350a0a840285c3908190a048504420042c3e081e0a07050d820582fc06083a0a0d0502820482804161e040e05030286810281701020e02830140808100b00020ffc83fe40ff037f3c17f007f21df906fc02fcc33f013f201f90f7c077ce06f81af9057c80be073e60cf804f9047c803e07de7c1ef00ef21b7905bc01bc875e60d7805790cbc825e005e70f3c073c819e434f014f3013c0e3c831e408f010f3c00f03f720fb903dc0ddcc177007721db906dc02dce19b809b900dc87ae03ae606b81ab9055c80ae072e7fc1970097208b9005c0f9c83ce607381b39059c80ce074e7069c029c824e402703c73071c031c868e414700473c387018720439041c001c87f660fd807d90dec82f600f670eec06ec8176433b013b300ec0f6c83b640db035b3e0ad802d90e6c83360136411b3006c0fac83d640eb036b382d600d643ab20d5805598256005643cb20e580659e1a580a59012c87160316604580859002c87e603e6703cc0dcc82e6407303b3306cc02cc8666413300333f0f4c074c81a64353015320299872603264093208980099c3e301e3207190d8c058cc06303a320d19028c048cf008c0f0c838640c303433050c010c87064183008338206000643fd20fe807e986fa02fa407d21de80de9f02f40cf4827a403d03dd20ee981ba06ba415d202e81ce9c19d009d208e900740fb4c1ed00ed21b6905b401b4f0eb406b4815a432d012d300b40f34839a40cd034d3829a009a438d20c680469821a001a43f520fa807a9fc3750175203a90ed406d4816a619a809a900d487aa03aa703540d5482aa40550395306540254822a401503e53c1e500e521b2905940194c3a501a52052904940094e1e280e290314868a028a602281c290614810a020a7c00503f920fc903e40de482f2603c81dc906e481720672704e400e487b241d900d930d64056480b2439901993c0990119200c90fa407a4c0e9036920b4901a40ea4e0d48054904a48052079260e4806490d24829200927e1c480c4902248212001243f1307c403c486e24171007138762036240b1219880989806207a241d1206881a89e0a8802890e44832201226088800890f8483c201c270d84058480c243a101a1302840484804243c101c13e06081a090504808207024181302040404800243fe01fe381fc06fc417e203f01df1837c017c433e209f001f1e1ef00ef1037886bc02bc602f01cf10678813c023c700780fb883dc40ee036e305b801b8875c41ae00ae3fc32e012e201710f380738819c61a700a710138871c031c702380438801c43f601f6303d80dd882ec407603b63c1b600b6219b104d800d887ac60eb006b10d5882ac00ac70e580658812c4116001630f98079881cc436601663e03301d310698814c024c402630f180718818c434601463808c070c4186204300831800c07f441fa207d01bd1e0bd003d10ee883740174619d009d100e887b403b4703680d6882b4405a039a3066802688234401a03ea3f07a803a886d4416a006a21d5183540154412a201501e51c1ca00ca21a5105280128c38a018a2045104280028f0fc807c881e443720172301c80ec8836440b2033238264006443d220e90069186a402a4405221c900c91f02480448802443e201e22071186c402c4406221d100d11c0a20122201110f080708c0c2034220a1101080e08f060802088204400203fc307f003f086f8417c007c38778037840bc219e009e1807807b841dc206e01ae1fc15c005c21ce1067002708238600e01f6107b081d806d8705b001b0875841ac00ac304b000b0879841cc00cc3c34c014c202610e300630c08c010c200610fd007d0e07a01ba105d080e8076860da005a10cd0826800687c3d401d4206a10d50055080a861ca00ca102508228002870f90079081c843640164301900e90834840a401243c02403c420e2103100d10c144004421c2106100210e082000210fe083f001f061bc00bc101e0877003707e05c019c104e0807007b041d8303600d6082b0405803983833001304118200c01f4183d001d0436820b400341e1d400d4102a08250005061e400e41032086900290701200e20831040880108300200fc083e040f003703e0b8003810ec0836001604330304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bd0b018fbc27e9308010ba482e041522169115e84ad2613c60c1299a4c2004160209f11b444b52619b609db056d8576c2cce0c9717a04852613ca16c49f24c5e4c3cb23d889b24c812457121f330f718304c10b60a5b0bc58292c125609ab0f9582ee45ba120498400822cc7b12175b0ae08252c65112b8986ad8292c14b625d09ec4c22cc2e06095b042585e6a73131e95058a87b445ba121898fff87f5c3e5a0b369b44c5d2456a21ec89d44c7c3452c209129944c772c14912289842585faa791309e30b024b2263dc624511ce8492261356169b18e0878126113178b042d482263cb6175b0bc58252c17961dcb1f044ac26100217490f40834c41662160f05878d6c27213178b05e58e94262133c5117288f82674a20a489704c26f412061e0304598a82677c209129904c7ccc1a861e5b0bc587e6a68130c0116508576c13b61f410b28878c43e760abb056d82f6c3e2e0d67125048fc62db63df18f6d876ea5be30adb0f6d82f1c184e2be094f8c276c3e8131f19f10832ea43e316a10b024fbc63d2a17150f718304c10b6165b0bc58592c17960aeb1d2887d5249e30be50f644e3c63ffe0d1b054d883c63cba09ac9fb8c2bcc16ba178d066649dc61366167b05bd82b6c3fb61e970b4b8b00415e60b5d04f94a5c619a61f3318f08b8827ce33aa1045d4b9c61796178b042d8924274e30ca904d64a9c62be21ec89938c576c13b522719600830d278e3084b0f5585be268e30ae3122887a543cb6178b04d58fec62e2a1e0497d8cb144171537b184de87acc16260b0f04598d6443cb6178b05c54d6c662a2084892d8cf1445ca23a5106244c6c63ea60c0a90d8c25a43ea93eb186d88bac6170209f10f6449ac6556208e306094aac614b60a4b06ad8914279631e690f024b2c617021df10f5887b2271631eb305c585e2c726120b18f59894c42f160bcb1d288312413961dcb05258252c14b6175b1898494c63d663931842d8796c62630c131098c77cc3e653e31840085d24137a1f7d0b4d8266c1736178b05258252c2d961fcb0f258e9446b220c4905248bf461b621ec904f885ec417012bd18f4a85c543dc639d09ee8c298c18252dd193808334c2e7125d19148826f273a309bd0f02826ac1b56178b04258216c3cb61e9b0609822cc45a316030fbe4f3463e761e309668c2544125134d184698302a49a31e950b8a87b8c18261e05042d8bd462f1609aa9ba8c292c14b63b5184f18f94256a309bd05e587f2c2f160a4b042d8796c13362a9094a8c77041701315197288e14242a3085b1f28c78b43c252e518ee58252c2eb624509d28c5d243d2a1de90af487b2278a30bcb1628c5e2c3cb624518fa987cca70a309bd0b658bf84137a1dcb1e488252c2c06175b04594ae462e921e9504548f6462e2a1f5496c8c36c414913591840082d843ec20b8094c8c26f417161e4b0bc58252c10b61e5b05cd8aa4611661f7d1148c580c49213c9184e58292c14b624918f718304a712317490f4a826f42d961e5b0624822cc3bd20b930f6487df43f963d1185258266a5a231f5504e58292c19d5391185258296c7a8131118ade87a0c74213e118ae58592c3bd536118fbe89846172608b29d08c360c13e52a118bc582e2c170122118ade859e4118617b89a08c5a6c3ef924118fba85c32702315bd04ba85b642d9a1f030b3c4bf863efa37e18bc585a6a4fc30c131df0ce9841ab52be18bc682b3267c31f930fd885eb27bc3084b04754b786131e1ed30527497862c9608aa9cf0cfb8412b529e18bc58796a63c31e5b10f0c5e2c12d53ee184258346a5dc30cf106904db861ac609f29370c2aec67420bdb05ae88b861ace1ebc9e70c5e841a912ce18bb4820c269c317a10be8493862bb6087a9c70c56f42e860b43058548386174216309fb0c26cc2cf60b7b056d87f6c148e16670b4b830d43d7a16bd05ae8aa8272c3170d14b0c296c149615ea90b0c7df47cc30c6304894b986177209130f958e98614960a5a9530ca104125132618fa4826cc12f61e4704b38325c594209290b5e85ba43fba0c350f7982bca4f4315db1dd0c791c18692ba19350830d267431f4904d987cec15760adb05ed859ec3e2e0d67049482bcc3fba16bc9b50c576c197526a1864a82bca75431edb06134aa861a160af29950c576c3c8d22a18aed8259a79431fdd05794b28612ce0c971250cb0043d7938a18ade8239c1a2e0c03065985d0c2d653721856d8221a4e430ae904944ec86180215bd054c8355c18ee0bcf059782a3c108a0d1118c085ee47c4315db05034b8863d2a1e1506d282292744315e1060887d026443084b06d58581278430adb0b334b086180216671ca082b6c17c2161114e0480862b7a1f030b4185aca6f8317150b0249f0612123bc1854a87ba2578308011a0085d224783084d05c64f7063c2a0ba50b924d706171a17cc92e0c7b6c3ccd39c18f6d8361a53830cdb0fa04c706137a1eb305518ab025d8326c105c54db06179626c18bc58216c7a812ac1857187df26583174905af87b2279831f49040c85864125124c18bdd821ec15b615db0f8b8259c5e832c010b5e4dd062b7a0d230b118300a56831e9504458218c12253d418f4a87c2c3dc61e1292a0c35c43e8139418ade8599c12ce0adb0aed8336c2ece087b05038300c169216231fc0829e25883178b058d4d10610960c5a9220c598c142538418b6882e0250830adb0b3d4c1062f161e5b0f994fe06180215bd055c8230c3e822b818b10859e2670309a90f5e48e063c460a789ec0c2b6c2bb60cdb043d8e6063e820d0906a44c606192e2c011f40c32ec12f609671340c78c42c621f490b5e87af415d20ba904944d20615b60cda9240c7a5410ca0c2305dc4c20612e21f409040c7a543d0a0a049780c7a542e2a27018f718241276030c010fa4856f419b20ad9060185d9c11ce0ce7056d8576c3fb61f3b04bd85f6c2c623a018494827443e813201852282b1244031e9504c282be25803300104d94d00617021ec906258292c3f9530018b458262c15e5) (ReplayFast.packedGroup 6 0x167b0fbd8a094125217710fd4496562d36249514cac5e2c579131958ade836743d7a16bd1ed289a561446092306014aa5618920a490ef88ed92792b0a630fbe4b256137a0bc314f2492562e92169b04cd85e2c149616cb0fe58c4526e2b094b05cd87df2762b179905c04ac562f621eb517b248c56186a0a4704a382b6c17b63a25055d878c2622b1ec91d28877c418912e15845589d94189126158f2e85eb2742b1eb505c04a85618560b68990ac3004482a1f411ba0833642cf124158600856f4153216990bdc4805655ca22e49ff2cc22417952fe5862887ea26fcb0c3d065e49f9613660cdb04ed82b6c2bb61e97064b88ba26bcb0d5d0b1e8e796155a09ec94f2c7f0c3ef931e584f88312243cb15db064b4fb963e2e0af29772c5e741b3a084e9372c312c17013ae5855a82e0255cb1f0b0f4a4cb962f161f5a9172c24b42cc608b51d444d39614f20adb04034e39615b628e58f9d8201c4ac920e584f882e027ecb09850f4a4bd963e1a3e11052449d962c9615ca9db2c5fc42f622bc099b2c33d4170123658ef187c127acb15c3041185a3413bd25658b18829e419a2252498b2c24a43ba216309f32c36c43f112e65861e82af26ccb095105664999663020a8d1532c576c138d32658bb08358466d22fb105c04d196148e094706a382b6c17b61fdb0b3d82aec16ce268093d2c2f7415e53ba58b318244a574b1e2d0fba8c2943c253da584d985acc156616f3050582bca534b1e850ee8831bc3c5a1f7504f18ed4410b60a5b0bc58292c17d61feb0af585f341a1a08b505c64c29610b6178b05f587fac6b81372584d9858c43dd20abb0fee82f6c15e60947040a830d24a4b15d917804e4961496292586ad87cca624b1f7506864849616923e2592708c6025c4b0ad906014d8963fb60ce69312c5e2c2d553a25860087d2419b6167b1e12c7d0418a209289a12c5f14104a0ad906a94a096180216db06c387d04184208210be249f163ca61e6304f94af1617261f7c99e2c7d7415e523c58b31824b4116a091319e48296c2dea31c58525857ac1a193ec58ff2830d25d8b17030bcd8212c18b624909562c30043e9208b1065882524108a087b0aed832ec3c6130c58f328ec82418b080110f8878125e8b09bd0f598328c15460c1295a2c30b42c5a0b8c91a2c2e4c17593d45852c82ee25a8b0bb9052587caa4a8b221106014e5162eb6094b0ee54c51672c2091290a2c59e444222e4585918300a6c8b1e9d0b3a82a32748b2c410f2d4a91617b60d669922c5d744dc12245860087c5c192e0adb0aed87cec13b61e311022c59443e813f85840085d243d2a09bd197c827a42f2a31f9134285a04152216910f9b886143b7a2bd090c2c92242f161e5b16444da163c460c029342ce944179617cb0fe585e2c10960a4b04f58216c3cb6081b04cd87ccc116625d10400826f43d661fff15a48328c2be61f530f718f50417e608d30fbe828b417be16350f1a824d4133e1fdf061f858fc1a7e0b0d0f6f82274136616630aef830b419a208450b88858c43e760abb056d82f6c3e2e0d67160082bcc16ba1ebc94fcc2b6c3e2d31f98400826f43e3208990b2b8e94413c632210be54cbe6100209bd1c7c824043e021e7d172c4e3e6137a1eb317dc8c9e47cf233b9055187a8c177a0c7d06098976410b60a5b0bc58292c13960c49052487ac445b13e7984008580416022e59057189f8448a13279840085d24137a1eb306518cee4152216910b0082c0468e22e5897dcc2004137a0d010440859f461d133b984008c54418920a491d5c87ac47b9225d905718bec417021ea104d087d4c64113ab99fec8a4e469723ef0915cc57e4182634410f554d2e6100217490f4a826f4132a2e7113588e2c43d9233490f3482e042ef21dc11b2487b8c3efa0c13184485a6a52730a63047c85d243d2a09bd17ec85e2c179609ab0b4d87d6c3d921f7d18e082c543cd20d6904828790c18153fd993ec89b625fb31e950fb58f6424fb309bd1cec85e2c3cb608b30b0185ec448a225d997ac8cda273b3174904de82f2c45b21ec90ede879a457a126d98ba48b9c43d921e69126848b662e921e9505e5826ac2d361ec918e082c54796120d984008260456112f59840087acc3e0208810bd982004137a1f7d18a887a6c1892084b0f5082a841b562f009f2cc9e6412252e59840087a54137a1fff187487c641132165704ab821dc2b9e0d2f0b97822bc3d5e2299174c85c54733127999e388316a7733098706c382b6c3db6167b0f8b8591c798222709cccc7a543eaa1f6b0bc5826ac79112e998ba487a54132a08a90524888642d9522998ba487a54663208b30f2d85d6c2f16094b05e5826ac3b961ec9062482c543cd20a04998cc5d243d2a0993170c829242d96178b05e5826ac3d920b15160c4b8663d2a16b11e7487b94132a3419110cc5e2c13562c198f71858126833085b0ba487d24136615f30f718304c2c0a1fa30b31836ac145e084b13b885f2c79821ec90434824a42eba09510fd485dec15f60adb0fed87c5c1b2e2c011174c27cc15e53ce98f4a85c543dc61f550b028bd443ed530e9840085d2456d21681054885a443e6e2bd095b4cf9a466d3080104de87acc17020b8b14c885e2c19460aa3042d8304a7cd308010f4a826f43c6a09351c3485c5458d20be50faa4b1a619d60a4b04e58b64270d31e950b8a87b8c2e921e950f598dca42f1616cb0b9587dac10b61e5b062487d5418261f3305f98334c11a60cf9047c82ee479520a4b0fe582eac6f921ec89e54c5d2415960b2b0b0485ce43cd216050bd58252c14360c2c9b94c5d241796092b04d587b244c523ef10609882c414b61e690af88292c5e021e050b9c87cac779126298ba487a546f921f5506758292c13961f2b06ad831243e661e6916e8878143ef20bb89be4c23e43da21e049de4c5de417712bc98b658b64267930801176082e027b9309bd0ede82ef42f7a1fbd043e8ac2470a229910624829247e9208010ba482c04669208a91864822cc1ab60a4b06758ae426193)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e95066787e944206304399308576c10f62f83988182d226f071f49160087c5c2d2e0adb0fed85eec16f6092904348bf74103a223c98c1c3424450521838f4a8c9842bb6087b06a48ea0e2d9e0d0905d288a0e3c5e3c838f788eb7259070c35040a82bca49070c010ade8207464c215db04ed821ec138e08e706a482d2452061f410f1083474105e0d8d15068b91252070d09161e4c40e2d6221fc9081c7acc153a1e2f0fc98d97411661e130f2d85e2c12d6080b0ef987c942d9d38038f178a00e12d629e112f64800e3eea0d0d0af58dff614960a5b1dfec5b8c3c252bfd96008cff63e2e0c970b4b82b6c2bb61fdb0f9d8276c16f6277c90fec7e4c7dfb08b304e28dbf612b6084b0f354ebf618020c610bd082a1245fb0c0117be87ea43c9217510fa887d0412f20c610bd085c125efb1f490b548d5324efb0c010fa4858c43c6215d10ee88f0925afb1f4f1a1e828b450fa2c010f8b8325c15b615db0f9d85eec13b638bd06a482d2478fb0c010b18878c42f4208210fa04a1f63e921e95125e821a4162a38bd151e85e2c2cd63abd04948c9842cf61e7b0aed82b6c3db6087b0f9d82cec1a9236bd86008d3842c613abd8f4a884942d621671066787e943f2609c4925ecc2f4717b0b9d0f16820ba617b1749149e87b241a5232610aed821ec1a921ef11f1e82eac14960b6b0b678f7043d29293d8be58212c1b563e3d8f4a87b8c6f81363d86a8878c24c7b0abb152287af2547b09ab0f6888202447b0d4904848b0f6143a1e2e9a1ec7a5413c61e13042d85e2c135617151e444bf7658021f17064b82b6c2bb617bb04ed8d77463ba321c9aeec2a74173a099d0b9e8927263bb0c0106a482d243c1230809b6ec24243c5e3add8b67897b43da631e106524f3764bda1ed31e6a8796a49bb275d18ae8d97251bb17bb04038291c3c9217b90ee2830d24ebb1e1318ae8ad7646ba25ed0b6748d763d661e5b0bc5825ac2d9e1ed3040587c9262bb1e9510aec2e942d9d3e5d8fc98b97613ca1ec49b2ec296c149608d314924a976180215bd04ed828ec140e08e70fa08782417a22b9d045c8798414f217b906618ee7615060c0295cec782411720bd10f7482a1413f60bdb05434e676180215bd04ed8281c11ce1f410b3c829e415722e25158e4ca7613661e4704b3830d43de60abc924ec5c2c13160ad504ea82f543faa168b059e824f463d93b1d8fba89832563b1e9504de8208c2f8609bf0b5f820bc3dbe1eef045f8787c3efa1fa50fc987b4c2d3629e105994c876100217490f4a826f42e320c990bdb8273c199e1fa50fc9822cc3cb6095b0bc58212c17961e6b0f64821c4138935ed9c888356a4bdb1e9505d287b4c3e6531ed860087d241366212d11368230451da0af30f8b82b6c3e7617bb0b18878c42ed228f49476c7a542b7a09b304d18368c174617a3045b8783c115e163f06bf87afc104609851d36821fc478a0b6f0ee8858c4190a37210f9d4e9b62ca21ecd1f38878c244db1e950ade8ceb417fa17fd0451822dc2c7e0d7f0f5f8873410460cd10ee888f3416dd33ad860087d242b7a09b305798ee643e2e0c97056d8576c3e7616bb0bdd85b1c2fce09db0b188334413a217690ee8879242de2272d0fa082a64133216fd06a987f124e5b0c010f4a856f4146a0b350b9a8775c3c7e0c6f04ef85f7c7aca29a49096c7a542b7a09b30ffe8200c19261e930bb987adc2e1e1eaf066f834fc17fe0afd04fe85dfc2b7e082311668873419a21dd10fb788f3613c61f750f1687a14574a1e13045a8c71414b521cd8600858c43e760adb066d85bec3e821e090f7448b363d2a08c104c282f8c549a254d0fb788f1414fe16510f1887cec11760adb0f6d82f1c184e09e70bb18d5362f1a1ecc92a6c2f8c3ba216310f9d82b6c120e08870ef3825e43bc60c849526c5d243d2a0be311fa829443e7608bb065d82b6c3db615db0b7d8241c2e0e0d87050385b9c3e46250d0ee887ba42c920a9f041282e943da61fef0f9987e4c3cb6095b0bc58212c17961e6b0f648579410e215c506cc859e2511b17531c504c2363e9232610aed821ec1a9208e90fb485af4186a0b670fed8351a5a1b094705ed82aea4a1b0d790fac82fe2521b1ed30fb64c4362b7a0d8d150687c0c1805360d847485af24c1b0d0d1ba8857aa541b15bd054687d0c1b193c0d850e822fa581b2fb114c84d0363e920cdb04ed82b6c2bb617bb0b33825ec169222d50f5e4efd617f21fa90bac82bc247eb0a510f184f7d6169224e116504d7d618020b9d05a4835242d7a1e21054485bb4151936f584d9859ec3cf60adb0f6d8291c2cce0c47061a85af41a161694947ac20843c9130f58fa48336c13b60adb0aed87cec12f61e310f28824a246eb1f4904d98276c5a9215db05ee825ec192e2ca119e2824a25ceb326504004d9d618021f4918ea87d0412e2385505a485eec3f760adb0f6d859ec2d0e0d870ff3824a42c8a082506ae87d742f8a1ed906a94f6d61296175a96dac5b1c138e15c7056d8576c17b617670f8b8259c162e3194935ac7a542be209150b924cad617961fcb0bc58292c2e56099b164a82ee2516b080105c582e0418720bf11aaa4dcd6100e0a070b0382b6c2bb60bdb0f8b8259c59420b17166a4e4d6137a0843059c4c4d62f160a631a084f8d63f16084b06954d8d617161e4b0bc58252c10b60b9b157288582586b25e105dc4d0d62b7a17db1a6a87f6c12460a2306738300a5fab0ce30fbe4df563e420b8093eac200417020ae105c585e2c1a953dd585e587b225bab09bd0f5985c4c11261f2494eac20243d9131d58fa48336c13b60adb0aed85eec12f62ca105a488b56135209289e6ac87843e492cd59ed285af269ab0cdb04ed8b52415b615db0f0b8325c7b4a2ca09baac20043d2a0bf10af882e0457820b8b0ef48a6526aab1fab04b5831142e492955861c82e0262ab0bf504c64855610021e9b06cd82e6c1096164b04a5835ac14d61e4b05c08311417e217249c2ac7d2459421ebd0aed8599c3cce1e87056d87b6c2c8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb011d284fe6e1002174905e5824ac74a20a910b4882c044912093896cdc20045136174892cdc20042e921e95068a8334c3e661e5b04ad8356c2f16084b052582f2c3d560ceb168587d544136289b869885cc41589209b840085d245e373a51064885a4415f13b1b8f4a87cdc2c1e2f45042d8296c2cb61f1f0bc58292c2c960bcb04e58356c15d63a510f9982494164a1f55066287e22583708010f2d85d6c2f16094b04958772c5dd60b3897f5c299411dd37eb840085d2417020ae1054887a443c5a17cc96f5c20043cb6175b0bc58252c12561dcb049c8bbae11421ea1062449bae2cd61e6b0bc58212c2d36095b18254b3ae1002174917b585cc44d1609769875cfbf47ed520eb8bc98fbf27ed70a650b3b4bdae1002332b0b4087cdc2c020b01066b8d5ac5ad70a650fab4d5ae7e5630ab0f4a826f419a6268b068a87ccc3cb6095b06ad82d6c2eb6178b04258292c2c96094b04b585a6c3eb61e6b06758296c3e961dcb05528faac14aa0d550f44857142f261f7d04718c824181615cd0f094faae3d2a2aab1b4587a5418aa39ca9555c26f42f2608c50fbe8292411c63209047a82b8251573c210b3d4c2ae3d2a0d850adc4fcae1156164b05ad8b82a4e571df30fa988b441825332b85328ad2c6196292b04778311442161faa9495c5d243d2a32cb1d28880ac168a0d450af2822cc3d921e5b0bad85e2c12961fab0ee582914605715f10fc4480ae3d2a3bcb06698345441961f329de5c287c148a33cb8fd5829ac2f16164b0f2d8366c609539cb8fd885712539709b30f8b82e5c61e53ecb8b658796c11661f330462858943f1132cb85e587f2c2f160a4b0f2d831ac3e660cd305224c32e2f661eb29065c356c14960ceb04c287d524e9723750bee8b52256971e9504c285d243d2a228b13458287c11de278b0bc582f2c2d363a5118258256c1ab6084b0525879ac19d62d0b056287d5413621f150f644c12e137a08b30f9985e4c6f171f530fbe49e2e3d2a09bd0f5987dac3cb608b30f9985e4c2fe61f530fbe8266c14961fcb1d288da2e5a161f549345c7a541a2a0cd318208c54a45171e9517a287c7c3bde085b062d85e2c1096260b0f358579413620ac49385c26f43f9e0acf0f6785e4c2da61f7c9685c27943d29350b8400826f43e320c991a054c42e3eba09f29085c5e2c3cb62e0b866987cca6c171fa306094982e2e920bcb04b589ad43d91220b85238d20458173a2106004d02e3d2a37f30bc58afcc1a2a16ce9005c57943d913ff385328333a5fe72a6105234dfce3cb61f33066985b3a57e731530b674cfce5be60c0091f9c77cc3c253df38b318f9625be716310f1885744408939f38f8b8f3ca53e730890f094c7ce11061fc490f9c5d243cb620890bc5826c47ba93af38ade8281c11ce21449179c205479e715f305794b3ce112a1dd1061a8b4342c6128f3907982f2a61e70b0b0579483ce2f161e5b17b9c234c3e653773842587b2a4ee7297306888de0c7eca35730516821147f65357384228b5f462262a5294b9c7d2413922fb30fea8b0043e2e0c97056d8576c2f7609db1c398b1ce1802161105f087d0270e71e951ff185cf4130a3fb391098b5f25f67084513d94dece10b6091293d9c7a546b661f4f0f42834445af93db3864b8b6ce678a2ca09ad9c7a547e660d111f598d8cc130a3ed29f59c7a54153a1e2f1f098d84c3c92087b0aed8791c186a1fe506678261442060a2d1109482ce6e661f489f99cdb8c1a222d329b99c336c13b60adb0aed8291c59423d338bd4830d25a673e3314998fd94622539338fbd87ea252671e9505168261444253e339be9898cc6c670a2d1a09498ce3d2a09850fa48f74c186a1ea905a485eec10f60adb0aed856ec3e2e09671f2982a226fa70a470f2382b6c2bb60cdb043d8ff8a7ba71eb30b0a85b3c62a6178b042d8796c42621e129f69c35242f761fbb043d82b6c3db615db0f8b8265c3c8e096710698f94c3c5e3f930b674834e13660c350b0a8325415e616cf0fae8c54c2f16085b0f2d8244c11661fa304c9827ca62a7096b066987c927ca71f4904d985ea4182a27a5065e4a94e3e92315d18c98333c47260d490bdd82b6c2cf6092904348c8727f271e950f69897b43cb6178b04b5834543e4923938fa487bc46dba09290b3d82b6c2f762f8298c9c30043e9238930f788db8c6dba09290b3d825ec15b615db0bdd8276c61020b489c49c7d2413660d490bdd821ec15b615db0b3d85bec3e2e1e47049482254186a0815057987f743ba21ee89889c2a7449ba1e2e9f09c585479ba16ce9b09c7a542d621671066787e9443f922139a7189b8c717a34139c098de0c57c538138fa48272463aa3e251ff1c30041a920b491b71829c43e812be3860087a5464c215db04ed821ec1a920b491b7187d0412e20ccf0fd28c10a6dc73a830f4a49b8e103a32e31bc18920a65c71f4904e48c7547c4a35629a71c7d2413663ec304e48858c103a31d51ab185eec10f60adb0aed87c5c3c8e2ca116008e98a6ac70c0106a482d2414e229030fa04858e57fa1e9516d18333c3f4a27a29d31c5ea43eba2ba09931c300413660a9d11ba87d0414e20b491efa85eec49821f5d056d82f747dc927a38f4a87e4c1166095b0425879ac42912da38b3887f9462ba30231c9187bc446460c3505238591c3c8e0adb0f6d8576c19b60907044382f1c3ef60c27043d82d24153a1e2f1b2e8244c3f461663051785d7445f923238b0a85b3c6cea1725054e8e00a724709b31aa1879242bb617bb0fdd823ec3c8e0c97056d87b6c186a1687064a82bcc2c8a1f5d141287ea2604709b318c1879242f76087b056d8576c3f4e1f170f238259c186a0c95057987d74157a1ebd054e830f27d871e951bc18920c688623430aed8276c10f628c310c182a743c5e215d10a14a30e18021e950fa0825c416920a9d0f17885746cba2b5d0f0948d0e3e920cbb04bd8c5926a870c0104ed821ec3e8209710f244850e3e923c830ae8858c43e760adb0b3d85bec3e2e0929044a8dc926887) (ReplayFast.packedGroup 6 0x1edb0b4c87a642bfa0c8705f388d92529f175306594c53e2bb60a07120a4f93e3e2e1697056d87f6c3e76166705bd89a02449f09bd0f2d8356c2f160a4b0b4d8296c609f09130f098318c5fa92f8f8ff882a926f1f358f04de49e3e19a615f1059987e24118a08a49ec7c26f46096358f8be18770c3ef9398f9723876da531f1f9305994c63e100e241490c7c7acc6f2e0db319474da3e3fe21f889347c5d8c3d993a8f86a8825441429328f84d98cf2c4dd63937175b85b8c79e6174915db858b43c5a38f70bc582f2c56ce095b06ad82d6c2eb6084b05258592c12960d1b054d833ac14b61f4b0ee58304c3f462ef712fb8795c3bae0cc9062b830dc44ce255705ae8576c13b633f30f9d822ec15b61edb05e38309c2f1a0ccd0f9a8cf824bef2bd71d2887a5413ca1f550fc98a0da5def08010ba4834c4166217310f0085c043b6e2e470424885dc6d7538f7840085d243d2a0d4b0b6585aac3ed61e5b0f99827947cee3877069882cc43c0217010edb8b66c1092217785cc82b827cef08010ba4832442d221e570eeb87f5c186e0af912ab836642bb63af29c3bcaf5c3d2a1eb3182585fcc13361f5513dbc292c3f963a5095dbca7cc7a6d33b7840088224189221f305d8883924b6f166706b382b6c17b6167b055d89df25d6f1f490f8b8325c2d2e0adb0aed87f6c3e7609db05bd858c43c621dd10494825446a6e162d1e9b85e2c10b61e1304898298c64ad3d3795b38b4de6ffa0d5a9a9bc58bc3bbe277c9c9bc5a3c16ae0a771b1b484de3f6a095d06664b8de2cce1ebc9b1bc7a543f2608b30f2d8356c2f160a4b05e5833ac74a2368b141bc5d243d2a0995068a87c544d2d37d784698334c1a3d3bd7860a8c42a57af1f8f054785a3c62ae084f0b718875c2f162b67140b8fb5a43af1e5b17f34fb5e137a15bd04d985a6c3efa1f83155889ac42be61e130fd1858b4189e25570aed8276c11ce33f3060187cec11760875056d87b6c178e1f1706138fdc24aaf0cbb11a18a55e12a21e3098abc26f470ae325710a885e2c2d361f7d15588f94264af09bd0f598238c3be61f7d10b387cca70af179304598c15e1ab60a4b052d85b8c7ca1379798a887ae410021749114b83204152216910b0082c0418ae3f851f4b85e2c6ecd3e978f4a826ac3dc63fb0934bc29143d9209b10f624ca5e11b20c02914bccf2c4dd635e704f18d05c5fce17490f4a826f43cb60d5b0bc58292c179609ab0b4d87d6c19d60a5b0fbe8784c182617150fa98302c3b9a1ddd04f289224120a1ec90faa87de414720b2919004d05e2f26281704594e05e19a60c0a940bc356c14960a5b1ee84ff9e6fce2fe78fc9822ca6fcf1e950f2d8356c2f160a4b05e5833ac74a2375a9af3c20042e921e9504de85cc43c0217010edb883645c8e0a551b5d8cd9c1a0637670bc585a6c56ce1f7d05ad8aac42c963b510fa582b826ecf0d4b042d8ed4415c12b678b4d8c12a66cf08010ba4834c42e621ec49ab3c22cc6dfa1ec49cb3c2aec2c61296784d4898f43c61216794f085a6a7ccf17490f5987d941489266786c982eb274cf17490f4a831a4436122678fff829343cb92c6784de8a19c2f16169b15e24a19e3ffe0d4b0b958246c1936085b0adc8784c15c2090d0496883c27b4f09bd0f5985b2c13961dcb0bc58292c1296169b052d85d6c4e561f329d53c26f459d62c270aeb823dc2cfa2f271d2882f2c2f161e5b0f998334c143d2f2793938287a6e4f0d670b5e49c9e544e1eb912934ac9e67e608bb137087b6c2eba09511c994949e3d2a0a650b778f09c3c2a0cd30f998356c14960ceb1b454a89e3d2a1e8506c28f09e58362e0a9613c7a54137a21fb04598796c12b60d5b05ad85d6c2f16084b05258592c12960b8b05e5824ac3f561feb0b0d85a6c3eb61eab0f358346c2f360ceb052d87d2c3b9620c70f9b8583c18fa2f451d2887a141b0a2c1a9063c891c548e2e4705228ad1c19ae3d4695a3c7a543d0a0d8516f54f51e10023e4717f58b7ac7dfa0bb119dc8228417013e479edd8e9ea5c8f08010ba4834c416621f889523c25dc19ae3a509123c20042e921e9504de897ec5a0e0a430fec8250c3c7236871dc3829545e353b87840085d243d2a218705c08821c15821f890f12857c449e21f5490c3c7a545ad62e87868a8da2a6d0f08010f4a8355418aa38870b008b5ac2d8a0a251bf583122710f080105c089c1c410f17491044831243d622a709383c200415821ec10fc487fc4195a0bac9683c7a54137a1f7d1f0387a141b0a0d55160d4f81e10021e950f5c8afec74a22c1b061c8cda43c2a33b90f6087d54158217030fc4823e4164a2bd10f718f5043b9a0c0a95fdc20042e920a910b4882c0457a20b3892fdc20042e920d310b988c3aa43f708010ba487a547eca243b13bd834c41662173104bb8fdec3f12179510858c3ea51f7162d0afb4c3ee12d60cd304524fdee3b96094b0bad8b82a4ef70801155d8d5ec5e8a3e3b052d822845a89357b84008335c7b763a7b1d2887f2c656a0a4b045085d844dc93a7b84008b1ec11421ea1170a82ee258f708011bdd85e2c2e5624810bb08b9d417023e350f9c4deee10020b8b049582e043e7217611c7c4f6ee100209bd0f218bec410721f3305c082d6c2ec22c34975dcda2c3d2936bb8f4a829541b120ac4955dc5f643fb23e3b040085d2446760c910b488b82c137a1e5b04ad85e2c1096169b0f5587df42c061ef8919dc200419a61f330f2d82d6c2f16164b05c5822ac58753e3b840087cdc5e8a085b052d85e2c14960b8b0f958b0ee170217611240490ee75b62d6b17f58fdac6fb63a51108582f2a6fb70cd30f4a87ccc3cb60d5b0bc58292c17961fab04b5833ac188a0d150ba487a543eaa08a50af8893c275b71e9504de85e4c763626eb12cd8e56c4eb61e430f998356c5bd60a4b06758dd6e2e2a368a93adc2004137a1f7d0f4d8212c1a560d390b9c822845eb1395b840087a54137a1795052a8b66c7f36178b0f2d87ccc3c861f7d0f4d8266c10960a4b069587f2c2e72)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a00af10c5d243d6617650fb2833bc3f263566a310cd5fc117e1f3f1b2e8f98294430a2d1b975c88619761f070f2387f4417f20d05061a5b0862e9216e30f098216c2f160bcb0fad91b043d91682185918da1290431e9505d299102a043236f11bf5808615120d48a010c26cc2f76087b126082b6c2bb60d0b0f8b8b6ca8f831f490f238351c2bb61fdb043d82d9c655d63c18bba82a3287831f4938e08576ce08209a906ae82d243f760a7b0f6d87f6c3fce171714a75c70610f60817068b82d24cc820cb2af60c7d24d8026d810aed82d2413527040a360c7a543e2a58c0ad60c7d243c2e0d170b8b82b6c2bb61fdb066d859ec3f4e0967053d82d241a9209a93c60dfa046fc958c18eee8302ad183206f0f4a5230618020b4906a49fa04cf026f410bd082212de830c01063082a22ee831e1306058cb9410b547418fa4835242f760adb0b3d8249c194e092905569f5062fba1decaea0c30043e920a470b238791c15b61edb0aed8336c2cf61fe7043d8345c16920d4906599de043e821e090494859c4cc831e710ba95190663ba16710494569063da21ec8b520c5d642fca1fc4b920c2bcc3e2e0adb18c750906137a1eb30fa987df42d36178b042d88fcac883357f0f0f511062fca17590be2561062db21f40b420c576c13b63c7cb820c26cc3c8e0967064b830d455420cbcb7c0c2d24fd020d48bbc0c35c412e21752b3c0c30043e9209290544829c43b7622cf0fa054e066e820ab2b1c0c5e843c1209290b5487f42db0315bd0bdd829ec15b61fdb0bb385c5ca80159818ade8336c2fb60adb0fed8785c19ce5400bf40c30043e920d09358053a061a160c3cbb40c7d2413660b4906a4835c414e209290fb4823a4186a0cbd2140c7bcc2db97c818ade8336c2fb60adb0fed8785c19ce269505595e2063e5a3180ac40c2cb46c796881868b9b00414460ab2a840c30043e921f17064b85a5c15b615db0fed85eec13b60b7b05a483524d6031f410484829c41251530186008785c162e1717056d82f6c3fb60cdb0bb38581c14f61f41155785884169149018fa48336c13b60adb0aed85eec12f60b4906a4879c412120928b300c26e477fd4601a50088dfce4026a01969b87cca94037c010f4a5c8062da60976a900c576c7d016201b40087a52840309f50fb65f006174a0976ae00c34243e816c018ade8239c1a2e5401860182acc11060cb2bc00c2b6c2ecd5801853087d02d00316a506ca83292e00317ed06a48329c80030adb0bdd4fffe2b7a2aaf1ba082e0c2d653bff8f4a836942e4933ff8f4a836542f2a398e96ffccbfc46de1e9506328219411c638ef0f098296c1496174b047a823842e1932ff84de87df42d362cff8bc58216c77f924ff8b5a8298c12263a89052d823841496174a9bbfcadfc46fe3b7f969b8984256ff09bd0ede88dba46ff3d6f04de4f5fe3d2a0ba5060f4d5fe100217490f4a826f4747e0c91054885a443d221f370b0082c04191633bf0ede8aefc46de1e95042a8319410ca1fa5047082d2c10961e2b0f558aafa577f08e31a774cefe3d2a09bd1e5f8cafc3efa169b0bc5858ac2d56085b0f098c95c10aa08650fd28aafe16b20af8995fc9bbc2d6a3a889e5fc7a54467e0913042d8296c2f160a4b0ff585d2c1ab62e3f0f5987ccc3be60bf30fe648cfe14c61e9504de87df42d36178b06a58216c3c263257171fc319410ca08e0931fc2e942c3d3a3f8f4a826f43d663adf065182a8c2d461ea305098322c10b60c5b052d85e2c10960a4b05c587aac2bd625df0f8685c34433e080092efc20045dbe0ca105c0833042d821ef8976fc20041a1a1ec11b374eb7e3d2a0c8b1f4f8a97c51be3d5e966fc7a543f4a236e926fc7c843d820b80946fc200411ea0ce31c778784c1a1a085b0f6085e2c6cde0beb11e04f57e137a16e30f098c4d410b5395f86008a72c16160adb0bcb87cec3db61e310b6d8811254bf26ef04de8a17c2e1a09eb1c7785e2c2d36246e942fc2004137a2b9f0f7a8310c71de261f1d0a87c32573f080104de87df42d360b9b0bc58252c13d61e4b0f868867e3d6a33649f4fcc47c1226085b062d8296c2f16084b052582fac2d36179b0af58a87c137a331f0686822d43d6a16b505c687df411c6366e998fc2004137a1e0d065082e042d823a1f148fc2e4c2e05311f85c585e2c10b62ae504894d87e2dc638ee930fcf3bc17153a1f847a87df2543f08010f4a826f41916091318a28ea2410b60c5b052d85e2c10960a4b05c585a6c3d560d5b16f787df4136a336496f7c20043d2a09bd0f7a8590c17021f3304e082f0410aa15f89377c26f43c0616030f868a5bc71dd3cef8bc58216c41dd34ef9c77823d42e1938ef8af58292c14b620ef95728784a7edf17490f4a824543c2a1ec90f3c8cdbe10a209f891b7caac4579d3d6f8fbe8c95c53e6169a92b7cfa0449c20d4894b7c7acc3bd6164b05ad877cc1265366f84008784c10b6178b05c587fac170217210be64d1be16d21ec89237c238c3ef9386f8f4a83194174a098e9037c2e943e653faf8ade826cc1926169305364eebe2b7a0c0319d7c2764442123af8fbe8238c3c252daf860085aec100e2b810b784a6be3fb21f7c98d7c300413b6087b06a482d243c1225409d57ca2bc2bbd2aaf9ba0859e2655f338105a448abe3e9216a905d482d243d7a22a1043d4a2be116a232e9857c26cc18e61f5d17324bcbe2ed209289b97c7d242d5229669d97c26cc67fa26a114e748cbe55ca20029e97c2b6c3e763c7c9a97c7d24424a0d490f548f1f4425f09b3055d8ce8417b61ef311704e8be100209e31d8e8ae943d6a38409617c336c2cf63a009217c300c15721f409417c5be413f20d990bc88bf3e2cf231f10f1849f3e2c6a1e3506864af3e64ae1e1299e7c7a54137a1eb3058985c4c2e660c8b15044a73e59e60c35118a8251c2ba20bdb1cb349b3e2cce348112db4ab3e10ce2ccf1167c7b6c2db53ccf9d2887e22599f1fa7043382b6c3db61f3b0f3d89df2419f0c010ade82f8c15aa168b16008225c67fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3506a48318414c2160b048583074157e55d106018248c14f17489a484830042b7a09b30fff9942416920d490b38879c4183a0abf39848248c156616b30b058360c186a73710f23829842bb609c70f465cc262b7a09b3060185d9c15b60a470bf3830d42ea6160b0659594261366087b36c08576c2c163ba0a484c7ffc3ba60ab3051183074157d7e098fa4826a4baa16e0984de825ac3eb60aa505218302a8c13363504de5e82618021f412980912c2941340f12c785c826f9624e50a904c29c416920a7b0fed85c5c98116c0985ed9b1c298130a7105a485eec18f60adb05ed85d9c2c0e4950a404c3004f3e21781053882d242f761fbb043d82b6c3db615db069d87c5c3ef60cbb0f23830d4ebe21f4904d9831cc192a704105d4937c62fa21fd0baf8c26cc15e61f5d1d1287ea2f3e309b335d89fbc418e661b10ee990f042ce25d50bf78d11c48ae240f12c7887d74b5e156f184ee9dd02cde31f41065e8f08419b55af1ae7883424584216233638832f417b60a67061e573c618021f412678c336c2fb60adb0fed8201c3c2e70b0ac78c26ccd3a20af30f3887c5c80020b48a078c26cc2ce20b490bdd87eec15b61edb0b4387c5c1b0e164505798294c10497371860087d0447e20a88a1b8c5d243d2a0bcb0fad87b24122a15dd0b718302a8ae30c0104d9835242f76087b053d82b6c2bb61fdb066d8249c194e1fa70f8b8259c2e2e1f41057987d74197a0c3d0be99f1c419660c5305565f1c62fa6080d05f65b1c618021ddb0b0387d0415720a78a238c56f418066f510bb387d9c11ce0ce70fae82b6c3db615db0fed85eec2cce086704bd85f6c169278c106a45aec62b7a08fd30d89bd4410a61f5d36d896b0419656db1b9e88808413e627e50f4b8265c15b61edb0b3d8305c3f766bd105a4586c63e9209b3063997b042c160a0b061a8791c1a8e15db0fed821ec16ce0b4904d4832f2a56315db3158c281c11ce5830be58d42c4b9630c353658c291c3c8e0adb0aed85d9cf06144b1866d85f6c15b61fdb04039c2c619ce4950a858c30043e925d510538859c413521e710b5494cc42ece0ce7056d87f6c3e7617bb0bed9b4c2a66309b33ae8831cc906276313a985b4c63e823ce10fe85d4c66e820ab30f0b82c5c2e2e0adb05ed87f6c19b615bb0b3d8581c14f60d493f409bd0414f17631860085f4cc4621f41066d85b6c15b61edb0bdd876ecc0416231bc188576c1976443106a4831ec14f60bdb0fed9654288635f5106005e0c6140e5831868b92542d06316e3130f520c62b7a0c03042996344e7a2202104f989f943d2e0997056d87b6c2cf60c170fdd9af461a927e8106195cf4618021e170b8b82b6c3fb60cdb060b829ec86a175d1bb689a742aba30a2305598270c3c2e0adb05735a7462b7a09b305799bd443e2e0c97047e82b6c2bb617e714465db46180215bd04d98582cb1a208fd38e08576c19761fd13268835242f421f41066d82b6c2fce1e1714a75934614f65e510fed85c5ab1a30c0136009b604b30215db06a487d0419765f518bd087f42dea30c0104d982bcc3e2e0897064b82b6c3db615db0bdd8285c13b66c0121a8c3524b8020c32aea8c2d24daa317bb063d829ec15b60bdb0fed85d9cb2a316070b8b925462b7a37411fff82acc14f216c30601579461366160b29c0539463d2a1fff22b082d242f761fbb043d831ec15b61edb0aed82f6c19b6167b0b4385d9c3e2e083b0fbd8361c2e8e1fe704cb832ec3c8e15c7061a9da442caa0ba50b8f90084145a1e9504de87acc174a1fa530c887ea42f225591058985c4c12660d5b0b968292c18fe0a5b1dd25564662ba080104de9ba442c6a1e35049a97844a22215deb0c8c7d741aba16451a12823badd2309770f9699102ed23080104de87ffcf92217190f8c82264193216570bdb8273c4ee6172ebe48c7ffcee221eff0aff830fc7eca377f3608858b42bde17bf2848825443f5150918ade82b7411ba1645041285f1417060d52bb88c7a5480420a2d04c282004137a63110b1a878d4126a6510b188db444679e16630b96831fada23377f0b078d5fcf10216beb288c26ccbc2215df248887d7479e549118fd485e44a223166304898793445120c5aaf08c34b42eba1edf0fd49c1041a1a0d4d1deb8e3bc1326296ea508c26f42d361f5b18d887df2842308b30f9985e4c84816c118fff828b480421eff0aff82cdc181e1e5f061f9d584157e49e130f0858b42f7e08010600856f43f260c7104598796c2f160b8b3ef082e0418060b21150690f8618ea1f40bef0c2004180215bd043a8363415060c7105c082c843e8217510690527863d2a1fff0f4290782c3c31f933f70507864efa096ebf70c30042e921e950ade87ffc11661e5b04ad8356c2f16084b052582e2c17961fab04b582fac3fd6169b0f358346c15360ceb0f649758414060c03150687cd4cec217ad0b2e87ea414427da10bba877943f1a1e5cb3b0c200418021fff0b3a87ed43e8217bf05908318c17020d591ec4575863d2a09bd203087df2eac31fff04968a55c2f7d45618ba487a54137a1fff0b58859c4e3421eff0aff82cdc181e172f0f2f830fc2bde1fa50fc9822cc3cb6095b06ad85e2c10960a4b05e587eac12d60beb0ff585a6c3cd60d1b054d833ac14b61ec92ed098e843efa3f652030c27942e921e9504de87b1474ce0a45048a85b4c3eaa0aa50534859a412860a4315a258e863d2a09e53ed0c79642b895da18fff9e6847eca091317048ad0418c62614bcd0c7a54137a1f7d04c28b37ae34308010f4a826f4864273210fd29bc84d5424d210b1a834d48d431f9304598e78417596aa18f4a826f43d661fff058987c4c11260bb304598256c1ab6084b0525879ac1a360a9b052d87b14175a0dad062a87974189a164d04895bc86137a1eb3065182a8c3f2608b306ad8292c14b64a2104095cc862fde1def0b77934828643080104de85c6419323612a690c7a549442372f0f969c4842caa1fa50b3b8d5fc3ddd7121a09087a54130a3b7ea090cfd948482) (ReplayFast.packedGroup 6 0x1e1d1e06509e6143a1e2f05ef82dfc7eca47b90fa4901e413520b490bdd821ec15b615db0f8b8791ce77140798f9691f043d7a0c350b338585415b61f1731dc51ee6145a47c1061a900846e5e0b48b9dcc30d42c2a63b9860087d2489d20b4906a4829c42ce209a90f389c8e49472737105908298483720a1d0b1b586e62ba66c20a0dcc26ccea720c950579828748d7176b984c682a3419061774a35cc7a54137a15bd068f827bc3f260ba527d4876f414066b390edf834b463aa2ca11fb087af42bb616670f3382eec138e08e7040b82b6c3db6098d060182d4c120e088704cb82d0c6dc2097924605ace610020db506319182412260b81062d835641096179b148f5d4e63d2a0a1d068f859bc13de1f9305d28cf24dc721dbf05da93ea418c60d5917625b8e62b7a0d2d16508576c138e08e704c682a3419063684a51cc287412fd7239850e82fdaa4731fff050e879fa84731fff3ba49b864fb320d092c6c830d42c2a45d9059b8303c3cbe171f301c98364bb9160398ade87ffc14e20b490fdd821ec18f61edb0aed82f6c10760cbb0ae38fd94f1b20a2d0b169d5842f7e0abf063a85d44541a0d8d1dce834828bb309b3266c829c416921fbb043d87b6c2bb61f7b0f938259c85b27ad90fae8357415e6160b27ac5eb6618021fa9065e828843dda0aed063693d6285b309b3342c90e642c160af2a66cc26cc825271e9057987d74abd178d986699b082b1b31e472f148576c14e2087b05a4583661366412931f482bcc8c3271e8a7accc98c1a5a565904d982f8c15e671e90fae829c4169217bb0fdd821ec18f60adb0f6d8576c17b616870fbd8279c3fce099704b38571c2c8a1fa9065e82d44504a16ed3b5487d8c16a609f2ab2cc26cc18e60c952094829c4169217bb043d831ec15b615db05ed85fec124e0ca738208581c6bca0bf5064685ae414f16859abcc8325482520a7105a485eec10f60adb0aed834ec19764898abccc26cc3ffe0af338f4829c416921fbb0f6d87decbb9243998fae8bf92fb3309b306a485eec3f76087b063d82b6c3db615db05ed8249c194e1fa7060b87dec3e4e09970f238581c2b8e0c350b0a96264d932729905799c7a43eba7498b94cc26cc18e60d0b3820877b41aba0aacb64cc26cc2c165498ba4cc29c45fc954998ade967a42b7a08fd0419562663ffe70992ee45226618a24df0b84cdb4648132412938f45026613660a713b8c85fb41a16083cbb8cc56f413660bf506019cc641a161ded0b5682ab2e63309b30579820f43bda0aad066e955a2da3309b30b0582bcc8c320a71388c82ab492320bf5041952466107a15ecb88cc56f419ba55690b3a8300c17ea79e8b70cc7c5ca1020adb0684998662f760d48a30cc30042b7a6fe906a485eec3f760adb0f6d8336c1876084704938329c3f4e1f270fa085fd4107a15ed0556879c419ba5569060185b0c2d2a15d10f305bfa618020d090fa08336c2db60adb0f6d8201c188e0a170b4a9bea4106563e9860087a5c132e0adb0f6d8336c3f763980aaf4c30041a121eed33785e7a62e861e8cacf4c300c2e8616c3053c5c7a6180209b32cb4835242f761fbb043d831ec15b61edb0aed82f6c19b6090704438211c3bce1f170fbd877ec2e8e1f2704cb832ec2c0e1f413c7482bca89d31f2d20105e3a63ffe45692ee4830043eba6f690fd4879c4b19208610fe85bda618021f4905f185aa43ca2097921b496324101a08610b308778c110a1694a1b4d55a4775e09530f36827cc3e9a0d74aab4cc4442ca61e6ca2b4c5fd42d5a58c8acb4c30043e9215bd04d987ffc1a121f4128408336c2db609db248082bcc15b61edb0aed87cec2f7615fb040382d1c2d8e16670f7385f9c3d2e0c4705a485a542ce209a90b5498ea41a3a0abf37d48300c1646167904c182e0c13e56fa9865c88e029f531eb30669834cc3cb60d5b0bc58292c92520a5b0ff98784aa7530bf5060158ea6197a2ca10f6e85bb4145a7ca9069696aa2ab5309bd0f5982c4c2e260d32acd4c5d243d6617650fb2833bc3f261ec4a0d4c2004137a1e35049a85b8c179976a98ade8c4443d1a08830f818ef5ab55372a9188882c8c3d1972a98ade8300c2eea1e230f465f2a6da5278a93a54834743dbd74a98f4a912a4130a58a8a254c3474105d78a9868e826fab15315bd21948300c16a63bd70fd18244c10b60c5b0bc58212c9252179b3d948db84675d7b2985f187d8ce4420d99068e8a47c1b6a1f3ea194c280c9a520b050fe85b4a61a3a16bea694c56f49252178b042d8244c3f463bd705c185ee2925309bd0b4d87df411c64a10a094c26cc2c167628af14c3004148e3d810f235d8a6180209b32fe4835242f76087b056d8576c19b609270653832ec3c8e1e2704b387d04186a0d0b0ef685fb4155a08610bfa940a41aba0cbca814c2f8c3fa2163104a8822b2bf930c010fa4834243e820cdb0b6d82b6c3db61f3b0bdd8291c16760b49061a85aa4192a4df0aee4c3474157d6dc98600856f41366480929049f824a692774936649f32418e60bd30559832cc11060c032ea087d0c186a0d0b2d6487d041a127000ad64c5b6c3bb649010f6d82f6c154e0b271cf25f32694127f4929c05b32618021e170b8b82b6c3fb60cdb053d8e602b1930c01066d8249c194e1f4105568342417d97f498ade85f4ce7a2684906015dd262ece08e7067382b6c2bb61fdb0bdd825ec2fb66f80a9a4c7ffc3cfe5589250498924f2920b1705ed83074157e0a2336385e5262b7a1fff060e82afc14460ab30b6197924d8120c7aaf24c30043e920b4906a485aa4e6e217a1292492544140e15db065d87f42a49334e50bb3589262b7a1fff38249a12418061f670f6d8285c18660c1d055985c8c157d684984299b6c4196570498600856f43ffe1e17048b82c5ce7a20adb0f6d82f6cdb0259810bb38265c2b8e0d490fa08300c62220a610429827cc183a1f030f4682afaab130c010ade826cc3ffe0c733a448785c1a2e0b170b8b82b6c2bb60bdb0fed8336c2ece1e470b03829ec3e82))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a11c9a51e563e5a09debdcac5d243d2a1eb30f428f5046d826c21042d87b2417e6178b0af887b44542955958f4a8355474a23fe50f09566563f6209c4b4cac598c2c254995845c832e49989519585d6829246ee60d1abf4acf6cc13655e9586a283112dd2b372f109253a563bba58c10af88274c16d20ad133b256a562e921e950af287b243bba58c10af896b9413a64114b64adb86458014c958bed8d894180554958ba487a54962a6894bc4ac5d243d2a689586699a3041a667741236098794cbca1ec90fa282d143eaa1729110059c562b7a0a0704738ca5c2f716b15aebc94052962b17490f4a8e944d82a1f55228a87b243bba58c10af896b9413a64914a28ac2f943d297915866985c74d181691585f882ce2922b411505b48d55415a20b38a08ac20043d2a3a510af887d5416d20ad105c099d941ab20bb105a282e243ec21ec10efa85c0c179a0c6305c65b056137a51c50edc8a6bc10021db91ea290092b02b0bcb347285e2c18c637b2a80ac30043e92084522628b0043e2e0c970b4b82b6c2bb61fdb0f9d85aec2f7609db05bd82d241a9209293e729b3942ed216f1041087f42abcb16e32b7859796100217492fb287c943d420d6906b682822a3cb46c130f2c2004188a5f650f9287a8414114ee5a98082acaedcb167b04bd82b6c2bb652e4bd72df39416915ae584de85a6c3efa09d3370454b96100e1e17047392542f9cb46410fa457396e4724600b672c7d24635e1e71049455396137a1ddd2c6087b442c86082cb472c26f417961fcb0bc58292c10b6099b11d757d963d2a0d15045253d963f260d32bbb2c7a54130a4364b3b2c24ac12d60b390b9256d96137a1eb30f99822cc2c061df3040950d963d2a09bd0ade87acc8f4a1db7157299e9415aa1fd51600918043e2e0897064b82a5c3b7a0a03063282b6c3db615db05ed8b8241b66080706438239c1a0e0c030f5c856f444220d991075859dc2eb274c504bc82d0c3c4608c3053187c143dee09131d448f62414ee085b14b887b8c2f16092b0b9c8b19acf4b7da5230051e96a74a170b16009b86417ee4a0126c254e963d2a7da5064591802fb4b0a033d5287a5419164a011bbf55696180215bd04ed8281c138e08e706018a8343c46098d0ffa87b0c3e820921063c53a963d2a17890f2a82122cd4b1e95063292492f54b0a2d2452876dcc54a17110f1687bdac54b1e950f1687bdc19160c650ade95c942bb609c704738300c541a1f353b12522963d2a1e2d0f7b87c44191657250aed8271c94025a253b1255c96108a7880b392c7d24d04a09b2bd92c2114baf27584b592c24a43c121f40b992c7fd43e81532584de876dc754e0d0304598796c2eb6178b04a5825dc12d61dcb19ff9980410914925970489bbc7511512585fa85fd418061e750fa057896180217e10f0887d02ec4b0b933012822cacc4b15db2312c239c1a2e43c4ad12c56f43e6a0db51506857dcc44b0c032112c7d2413661767047382b6c2bb6166704bd8325c594216bd3412c5d7416ba3ca104945409619161e94b012ce784468940258bec82e02ff8b1eb3043987cdc2c1e2f451ff28e942cf8b0c011a1a9ef163bc20a110fa05af165b222a94a5e2c216418b20b81041c87df2878b15bd22e29a2042d66098d06c682b0c1b060c02a2e2c9a542b7979c58fd887e22b38b09bd0f99822cc15a62bc4a8e2c20041ac2176105c05fb161806085305795bb163f62368ea762cc784c40176c58fc987ec43fe21ed305998e5143f116ac5850e85c74149d72c58b1b87d5c19ae42c58fc987b4c16655cc596f08a63c3d1d4cc5ac208300ae98b15bd066c82b64faf144c5a5fc96d14145a32610aed8276c10f60b4906a495d143e92352f061a8c2345fe557458fa487da4e30a0928bda2c278c48815b458f4a8322c2d5a4544b9a2c2004137a1eb30b1a878d43dbe0d0d1c77877ac2c960b5b109851516100209bd0f599c814c88a0b7d0bbe82c4c2e261f130b5b826fcf15209330f2d8256c16b6178b04258592c17160d1b0ef59d61418fe08b505d6834343e1a0ca1056082e02c88b080104de9bc14bf0a17190f8c822641932165704e7912a44ee55f858f4a82614af094f858f9082284154957858400826f4a30a727936c2858d43c6a1edf05ef834343bd6164b05ad8bdcadb0b75852cc25361611a66a00bac2c5cb464c2256f109289b84d08159859abf85afc8c425020b8c2cf4bc2cf551858400830043e9209bd304282b6c2f760b4906a485ac412120d090494825ec2bb609db0fa0825c4a90a1635069a87b7c2dde0d1d235055216910a0d1d0f778787c3f262d37287c522166afe1eef0b5f979e2c10b1f490b3d85becfa0a0928b782c7a542caa1fa505d28c574143e1f4937028576c12f61efb04949f414e4f26440be82c30042b7a09090bee835248e8217bb056d8231c124e0ca7060b82ab42bda0ac32f028218418195e0593e0820cadc0b0c0104ed821ec16920d4924109c9e41a121f4104b8823bae40b08010f4a87a041302160f0587878042e021ef7068e9c4842caa0865127f8b7fad00b1f490f969e204424a256f0aed8276c10f63c7d1a9787cec611a2a60b3fcc56f4140e08e71d799bea4652d4bf98f968c9842bb609db04dd82eec10f61f4705638271c16920d4934fc95be2f3f30d1f2cfcc28746cb969f9860087d241ae231af0fa0824a414c2167b054682b6c3f5a2e36ab7cc30043e9242f93a7c87d042de21e0904948fd843b8a3af2a17cdd3e4180215bd0fa082984ed7174f9860085e043c422a0d05468283412127e8114558d7d2a1f30cd30699583e612fe2f450f8f928e414b61ed31c925dde6100209bd0f1a834d417be0a1f050e87b4c4bda3a450fb658de69d0209b2a1bcd0a0413657d79b6388300abaf31f490f4a827241a520c8b2cbc595e62b7a1f0304c1859e2b2f31f4904d9919e43d520c1505a485eec15b639f2af3ccb4dc84216e798596878c29cf31e2f045f82dfc17ee357ea33cdc824db924239291c909e4e4f36279068e822fac4f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9326265bcb63e9216bd04748d032ae5b0d49261682d228e5b1f492d1685eec3f76087b056d87b6c2bb6167b044385a1c184e0967249687af42d7a175d049485ba4d25b0ae90642524b618020ad504ea832143e0a1fa10fa085914113e0c750b668a09417de1f932416568b61a920b492616835fca45b0a1d046987ccc3cb6178b0b4d91d32985b0c0106849fa043e82167b063a82084aca9682da2a69e552905b1eb30f098244c14c6080b27d45ff36f11a0966afe6c271cce996fcd864b93b329f9b0c010ade85b1c2b8e1dc7056d82f6c3fb60cdb0bb3831ec3c0e1f4106a483184d0420a78a6e6d32543e8175cdaf269493458021f17064b82b6c2bb616c7047392132a39b0a8d0b638271c15b615db0f8b93b365802778cbb66c59ec929a097ab366d4934819946cd8fe59dd346d815acd8b30829e2d59b09b305e782cbc1b5e7240b166c7d2413660c5d052e82cbc19fe16ff05df832f41a5a166704b382b6c2bb60cdb0bb393d32c19b0a0d0546503368a9a778d21128576c9e9b09c722265dd367a22378eaba6c31ecc899674d8473911328e9b09bd0f098244c11c63c94a5a6d7894c299734d8b4d8266c1736178b05258252c2d961fcb0f259eed2aa9b178f04119bc328a9b1fd5160087c5c192e494d856d8576c2d8e488cb0a6c271c8c49414d85ee85f74e0a95e4d869690894ef1a524d0aed8271c9099464d84ae87ed410d95a4d84d987a2c15160af2b926d3e34a49b09db16a48576c12f60c9733928b282989b0a5b05258356ca1f1644d8b329eb92889b15bd27c69a0849099684d9ef087d52909b0c010ade83634131a0875063a97e36e64a0c02b7c6c7fc4eef14f8da78683002ef1b097b04b38325cecaa2ca0bdc6c2114b51a178f068893634103a0b9d054e87b7c17be08231d575363618021f492b4687b7ced1a4f953b9a9b2c4edca15db06a482d24197617a704b39da04c7027a08bb46c208c8d19568d8f969ba54d009468dbcaa99752f51b2cff0ff556a36f91a1edf157282c74a51b1e9506328208ce6897c8d8f9685c74e11a0bdf044e89d2cd11a448d98c09e2362bb6588d84e392232d11b7bc5060052236c3aa3af2b846c234c13ba41a905b68306c14961f1ab786c2e743dbd4f0d8ff0824443e81570dbf4a8c982ce1b0adb0aed859ec10f65a74b586d47143b720bb904008312414921ea10ae082e02da1b0c010ade9abd4c3ea1f40b286c7a54130a2014bc86c7ae4d219590d90f28b002d21b08010ba487a54cbea0931069882cc42e621f31042b87edc16ee0cf70ffb8783c2e1e1e010b8082324ffea2ae5068c826143d2a473523008318c196a0913042d8296c2f160a4b0b4d8356c18ca3d8f1fb5922d2ffeb1db7048c879943d2a09bd06889dd94153a0c8b307a82fdc116a1f0d06868238415ea0d4b05a585e2c1096169b068d943d2cbeb7a7515729edd2f3eb1f3b065d82b6c2bb6167b043d91552c3eb08b90ae899c5414f20b43054253bd62e9216e304098216c2f160bcb06158d1bad5eb1f59052882012e5eb0c010fa4878c42c6209d10bd0824a42d521e48ba7ac26f410b60c5b0bc58212c2c36169b068d832b4a1eb23450fbe583d63d2a47350b2a932d2beeb0d8b0bce93e54d96276e526789e1d4f9697b758f4a822d4130a16632b9a91cd412260d0d042d8316c2f16084b0b4d85e6c663d65758600926542b7979758ade82f8c2eb217f905b19b9d42d060c071ce09a902bceb08b90fa05b9d617c6657905b15d9d617c617050642832e43bc57a759fb2906d2b4eb099d22aa5a9d653f21f3aa53ac22d43e1a09eb0ef585e2c2c960b8b05e58572ceb6974758fa4826cc11ca0ce5061a5e1d63e9209b3062e829741a6e0b2f041f833fc2dfe0cbd0b338259c15b615db066d8b02cc5617bb5862494ed414916bb58fe88da84c56173b586889ac52a76b08010ba4826c417622eb0aedad3e5499e276e5215a5d6d6d36a0c48aadac7b242dc658c0a2dac20042e9217f116585a6d6100217490524836c4562a2eb0a0dad5cd455ca080104de91cd43e1a170d065a82ad417021ef50fbe85a6c2f16085b1dd258ad6116a1f0ca15adb2c4f96b15db0bd38259ce9694cb5ae9a826f2e96b0c010fa48b1ccee6a5d7906a49da04d64948b58f4a902d43b6e0c653b12502d61a227765054e944d417ed4f359fb28e8faee6b179d36a855cd68c1208e3130f51cd6137a09eb0af58e3bc2f160a4b0b4d8296c866b09130631891baba6b09eb0af5877ac2f160a4b0b2585a6c14b60b5b0f9987d4cb6ca1f7ca89ac22d462496135840085d243d2a1fff064082a042d0208910b6487e5c3cae1ed70eeb824dc166e08b70f5b8261490697c35857082922b86b15bd04d987b342d9a0b5d33928320c15e60c03064a8e382906b1e95068c97d5419161e952dea820746afe1fd705ce8227418ae1637063293612b7ab51d50b0690f543cca0c570f8e9235287ab71d536ea8315abbab2cff04b55b756108a0a3322ea8b004cbab5d792da251756dc3216370f0e8b4dc4bda0cd6b8eac7c746afd51d5a0ea87f5ac3ab4ad50ade507562b7a62d505ea87f5458021f17064b82b6c2bb616c71d798862495ab55a5059185e0c1b1962d58f4a82114431278810aed9435491aa65551d79956942d120c65056c9555291ab1ea52f3c8b5aaa1ab7f550f3285c7418ad7f558b8e99552beab0961281294d548eaa1f1d06888315a8eab1e9506888315c18ca4b55b35298d5446fd53558b8887f5ac6ab09bd04718e3bc3c26170d052d8590c7249555590c787d5acaab7955062b51556d9ca0b48bcaad75e497f159558aed8276c8ca94955b3e28b6d4cc4a3e80b0aac3004192e33fd0aed828443bc229f0bb2ad9c942d795655856d8209c2d99465586008278410221f40b52ac26f410b62fe104008216c14b6178b052582e2c3e561db905dc820e476294455853187e645cc1585584898784c14c631c0b82adfa5412515055855985acc2b7a09b305e985f4cfd894f9584ed8b1ccc5615795a9588c602cf2b) (ReplayFast.packedGroup 6 0x66038b338b7c43ccd7a0384d99d00c15b60bc70f8b85e3415e60acd060a8589c3f520bdb067d5d00e1366177b041394cf43f521fc7060a82f6c152e0af2a801c59ec1af60adb05ed8209c3f8e2be0a7fec2d74aff977fd850187df2affb09b316058276c2bb60c971e795aff63d2a55fd05b087d84dbfa49fd0400933f417016dfd840082604ebfb2ae5281e557f6100259fd04c08ab94e7b959fd8f4a947f493fb0c8b0f1694a32a3fb2ae53b1e587f61002174904de826041a620b31157293a942d961dcb172885e2c1296169b0bad8d842a5fb1e430b9c58bf63d2a17551d288ff94d6f96cfd84969e43299fb1e2d34185d3f615b608c6aa7ec5e2c109616cb0be599a72b1fb1f4904d985b6c13b61edb0aed82cec2fa20ae906748ca7479e5777d8b91825941565677d8fea8b004d4ea0a30adbec598413196b7d8b168eff296fb162d26c25cdf6b4fa2136a9bec2594b961637da4be8336c13b617db056d8576c3fb616c7041385f1c19ce310d0bc6884da92fb0c0105f187d0467e615d10f9d832ec15b615db04438779c138e0c8515068778ab4fb0c2712e087af294fb0c010ade826cc2e2273bd12ab82bcc2bb60b5d04ed8281c11ce1f4119f98574411721f3b045d82b6c3db60907044382f1c184e6bbd04bc85c1411aa0a7937d48b912b77b17b12d5e5aef61aa20d631aa65cef6192a0c010ade85c444aae15db04ed8239c3e8233f30ae8822e43e7608bb056d87b6c120e08870b8385c14150a09790af199fe41aa20c030b6a8258c11b20804ad5ec8224857a09bd045982e4c62121f7ca15ec5a6c1336178b052585b2c3f963e08aa5ecfe1414dd64bda9268b02cf17b1f490f5e8d0242cce0d67056d82f6c2cf60abb2f9ec58c43c6209d116685dcf63e920cdb04ed82b6c2bb6082704bd85f1c1252533d8bae85e346cc9433d8fa08d2043e755d3d84ed8281c11ce2aaf1ba0995d414f1453d8ade8594419b2381112a2524f63c5a0cf50b86544f6a49a2c0ab09ec2e2c1896178b052585b2c3f96669cbb1ec20042e92543d04599e8f63cb6175b104485e2c129617b106d882e2c17961dcb05c087b2474a231e4aa1ec20042e920b931f188bec462123c5117e8896c2a07b305735ee580f63e9209b3055e85f7417ba178d049482bcc6cca0c15188882dd2b7bb0b5d1e795af763c5a79aca5eed16d4189173dd8f1692d52a7bb1e2d309a58f76fbba734d18255f776dbba1e94aeeec5c442f3d6ddd8f2d85d6c43e6178b04a5857a417161dcb19db5a7762e220c2ea4eecb82c2e921e950f2d8356c2eb6178b05258252c17961fab04b5833ac3b963a51068a8334c3eaa15e50f64857c43f125e9504525b3761802545d0ade5d3762c5a0c36aa6ec2004137a1fff0fc9822cc3cb6095b06ad85d6c2f16084b05258252c17160bcb068d8296c3b96715d051a858d41a6a0bd7057b87f3c133e1fdf061f858fc1a7e15df05d683464125a08450fd887b7c2f1e1711222e5c5763ffe08453c2e857dc3bee162f051b85efc3bbe0a7f061b82efc10be087f068c9f17412c20d11062787ec441117c5da62e911743c5a1f3ea62ec863cc8ba0c4eaa2ec5a646189645db82e8200288bb0b9d388e5e1762cc60c13192b836d47c91705d9d2887ec4754e33b70fc485b046fa96f9d8604857d411d9779d8f4a85c549421679d8fff9c9e4143a6ac5049785f7c2fee1e370f3f835fc2cfe177f052f82464cb3a5e25244e59676a49a799ca2cedc274ad19799d8b16876fab33b1fff20ce8ddfce4f20a1d0f96879fa833b1fff374e9e2b43cfd6e9da34e9aa729d3b08bf334e8213aad3b524d344659a7674a26bc4a34ecddfce4f21f1135625aa76a53a629d3c5685fdaa53b78ad0f1b58a76be3a35ed3cd69c9e4143a6ac5049785f7c1afe167f0bbf8297c1232489d84229c472e13b0bd51600884941a923d2f0f8b57c769e3a78ad0bef53c76ae3a78ad049755c76fa3a5b1d050e82e142cdd5b1dbcd68796c1ab6178b052585a6c14b6474cbe8ec3464f2395d1d8fa4826cc12f609671e608317414ba1f3cbc8eda474f15a0a5eb48ed5874f15a177eb88ec7994d059511d84de8796c1ab6178b052585a6c14b643350f0955876f43a5a1d3c56835faf43b58ad0b3f56876630215db04e39b074e4f2377eb10ed07b44b6e33f33456884bad83b781d220e8b0049bda78ad0edf51076c2aa47ecbc0ed20745802615531f652076bfda09130631940842e3a7bed356257fb614b659f905258356ce0da7bed052751fb6b15a166ebdf6d1a342cca3bfd2cfc9e7e4be5a09eeb1f6de2b42cdd43ed8600856f41b1a512504c6537b63f1a48ed32f6557b62e9a1ebcb2f6dbbb4108a1f4904d98239419ca0b8f0f3289e84911941ed99f98ac9c6e5e26e0b776cfd94108a69ad0bff96bb48ddb1e953d76c2e94113d5aed8422856f4136669ad04518268c1b460ba30bd1823cc115e163f068c87a54e1da1e6506a78322c91db2d3738365c3b63d2a0c8b0fa4931b41a9e4e6d05b78d7b49ada0cdb0b6d8276c15b61edb0aed87cec2f760b3b04bd858c4e5ea42ad0bb485f429adb456d2b96835fc143a79aca2b6c30043e9217bb043d82b6c2bb6167b065d878c42c625e6d84a88594474014e6d92ab8576c13b6087b239695cb4b3f20d7eb536d480494db0c0104ed8281c138e0a7904c6836342cc243e0a636d61b413b615db38368d7b44aae0b6eac36d41b4d0db35ed3836521b610c21f40b836c5c74f359506d8fa482dbc4aae33f312db8576c3e7608bb0f4382b6c3db6167b04438309c2e3a6dad0b5e87af42eba0929044a9a4b2db5b492d052d8292c113e0d5b22d6c334cd18179ad845982e4ca04169ad8fa4826cccd5a0c5d052e93ab4c59a08bd05ea9ff329d5b08350eea9ff343e7966adad5687754ed9a3cc0ad56c56f4cd9a75cd05ea8788c16466224a156c24643cca0d48ae56c5eec18f60adb05ed8336c2ece15c722265e2b6143a4d84ac56d67e4a45968ad8bae87af2915b1f490f3d8309c1252175d0b5487b32be5b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb30fff85834ff260d13058985c4c3e261fb30b5b826dc161e1f0f04d782b7c167e0aff0bff829f42bfe0d19042292ccad667172d37e652ccec6661e9505d28327ac66708011fb2960cc2e160bd5160087c5c192e0adb0aed822cc2f7609db0f2d82d6c2f16164b05c582c6c3bd64c3329199e8cc169e20890f169694af4674655384e9b864145a241105bf548ce2e7a56a305a791954a9c659d3063f530ce12c237b105a79a74c16fe0a9d370c560ce3d2a7cd30645822cc3cb60d5b05ad85e2c1496164b05c582c6c14b61deb26e99074c97a637b136e952f4e10021e2d249e87c3417021dc110449b74e3cca0b4ea6e9d5a8c169e0a9d05bf9a74c3c5a2410ace9c24b4c56969d38400878b43eea0d0d126f87db283a74ed304b08dec4d62a0b4ea769c20043c5a3b51249e87c342ede0b81055a831fc2e5a513d3169c5cb4a49a621cbe69c7a543d72096533c982d3ce6a609611ac882d84c2a60b8b0fc5828b42e5a178b0425831fc10b60d2b06b592d4c180a0b390b318244c3f2a2dd5064f52d4ef68a176eb9a9db14c82a6176f30a9828b42e5a0c7f04f1891041002085b052d85e2c14960b8b0af587c34927a3ae4b0a9d6e8caf294153ae9e8576caca60c7f04968598ccca556538b968955acca71e95252985d5494e95a538f86924f452a14a5384008244c75123145042d82ad419ea2a10b629cb02c19b609db0bed82b6c2bb61fdb22d18785c192e0ce705bf8dd04193a5054bfc9c7a54b7261f370b0782614bec55793842299e4e2f3a0d1126c997dd2b72774931fb290e4a97270c010ade82b6419b24dcca1c9c7a543ffe75fd36c9c2e942e3d4d93860087d2499e276e536a8975e41a9209290f0485da43e82165135da5064e2bb67e9384ed97a4e140e08e7364953a4e99e262b136a882d241a9215db065d8f1f2d5271f49050a8ea3c2f5209ccb149d6934186942938fa4828643fd20928b649c29e4caea1678ba49c3464e1260a2d0b96984d4f21a15f7279a5224edcea6d0cb849d7c4cc6c66cfd0afb8fd94c0c55f138f4a87e34edc61ea50b2a82554a7ba6b1305d2835dad6273d7f398952c4ec1c615bcb989d1bb48626170f303150c4e3d2a7a130fea85a2c1316263f060087d241366661305798325c2bb609db3f09826441b22677cbf09d584c1a222c0b2709c7a5418ca0a8eab09d438ca5c566138f4a82e94163d7a138fa487a54136673e3062e829741a6e1ff70597820fc3f920abd0b338259c1ace0adb0aed82f6c19b60d3b043d82aecffc60c650b275ff8e8caa08450b188cfcc3c5a17d10f378bb04ddc63a2f215682a742cfd73e38f4a9078cfbc60ba5056b5f78e3d2a0ba50b0f83444cbc61fb72fb15978ef64a0a9d0f16939e43eea3a3f1b0f973942d6a0d0ca0f1d7b8c3b6e5f62af71c31943d296ee3860085e8441c176e38f4a82614ebf966e385c58792c2f16094b0f2d82e6c7b1d72e3960094b8e3e921f170b4b8891415b61fdb0f9d82decbe7954e38f8b85a5c448a0adb0fed87cec2f760b7b397a5438e155e6accb071c2b6463e61678bfb1c31842d715f638f168e8fadec7465537c053d8e108a0965061a8882ca6f947638f188c914f1795b638b338359c15b60bdb055d97b0ac6c761350496830dafac70c010fa4826cce4c66943056d87cec2f0e0a470b33878c4157a0ae90494879ec12f61edb0aed8219c13b60c3d31bc87d0418e60c350fd085e8451ba3a8eb931c30043e921631305187cec11760cbb056d87b6c2bb60cdb0b3d87aec10f61f41049485bc43c121e48b031c78b46afd4063a7d1826f43c962fb11b8a53e8e137a0b8b0bc58796c116616031c5856e8ee7461e9506458d42ae7471eb30bd99b68c2d6e61350f1687f5adb4709bd255182df4161e56a304df5168e1002613d3f5182e042fe216f50fb682c6ca9fa171abf51c5ec43d6a0bad28ca8e424123556a3840085d243d2a0c8b2ad48dec4f4794aa38f4a828ccd7fa1edf0f7b85e7c197e1ebf0adf830bc13ee09df064582114a14668a38f9f9228e2c5a224f3cd65428e2d5a5d22b051c7d242c621f3b055d82b6c17b6167b0b7d87e9c3e2e094706b382af4c646092931bc8fb12c6471f490b74823a46e495d23a5c182584e386085d0600826ccad860a3d05ae85d74c246178111228f3cac2470801060087d2413667dc3056d87cec100e16310f1885d348f8609293b9e879ec12f60b7b0fa08cfcc3db615db0fed82c842f421fa10430829bc154e0d270b4b8b034155a0af305c08ff9c3fda16c10f7787f4c754e3b010bdc51f0e180209d10ee887d04448a0a6f1ff3963f414ca1eeebee1c30043e9209b3066d859ec2df61f1734a187d0412520af305848ef02e3871ea704d382b6c2bb60cbb2f61c58c43c624ec38b2882544d28556c38400830043e9209b304b69090c14de2c0d04f18ff9c3dde0a6538a1858c43c62165104a89a50c15b6080705a38209c2cce1e97055e85f7417ba09290f3d835ec16f61edb05ed87f6c16761fc70b4b85f442f1a0af3059087e84102a0b810bdc89f142f621ec11d8082dd43f060ccd3a7a8d82ad2870c01161787d22e2871f3b045d832ec15760adb0f6d8576c17b6167b05e385d9c3e2e174706138265c140e0d670bc6914f4c0794243860087d24136626cf19fe8955c157a15db0bee82f7413b61f4705798cfcc3e7608bb056d87b6c2cf60bc70fbd8309c132e09290bc6980f412a252831b3252e0e18021f4904d9952f4ce06530313678cff44aae15db04ed87d1c11ce33f30f9d822ec15b61edb0b3d85bec178e1f7b06138265c2f1a4283301e82af42ca217dd05ee82b3412520af32941c7884182a1fa8a141c7d24137a15bd04d9828f416ba175d0579824a4192a08690ee887ba43de20b090676896c472be38910af185e2c1806169b3bfe59c0e117e28f31d2893a744b2a1dcb1eda96712a6074ffd24818b02c19b609db056d8576c168e08270b3387a5c12f617c7064b980f292070c010fa4859443f8217c128019980c157a17dd05ee9e80c1251) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b056d8576c197616310f189bb8c2ed23a24ae0dc7a541a9217bb0fdd821ec18f60adb0f6d8576c17b60cdb0b3d878ec1b0e0cbb0ae3915b44efa16310f18829fc153e1f6f05d287a149bd615c3329587fbc3f8a08253520833642ce208d0a6f5c30041b1a098d0510921b28bd759eb0422895bab3d752eb337582d24b5d60b49042287d2478fa372f055d824a417b608e91b9359bae10f646eb8aed821147d015aeb8b3d82b6c3e7608451e3e54bae19b63c21379650bae2b7a0cdb0bed9f20415b61fdb0b638339c8b8a0d8d04c6821d415860c02b875c30043e920cdb0b3d9ac92fed71f3b065d82b6c2bb60cdb0b3d821ecdf02599cbdb5dadf42c5a224f36e58216c18b60a5b0b2d96054bbaa7a8d0bc58212c1496164b0465830ac12560cab0fd587bac17d6169b0fad87aac2f3609cb0f9582bac3cf208453435929acf0d55a6b8fff879943c9d4a6b8f4a87994131e0a650f4785b8c989a0cd306059b084cbca15e50fa28f7caf0d74f733579561ae170a1e6eb435c7ffc975643ab3fd5878641a321e4ebfd5d3eac2dc65495058f53eae3ffe7bab39d585c7c2dc67894bdd5c7ffc3c9e46ab24e552eae11a655e4b9d5d272caa5654ab234650eae103a79acbed5c201c140e1607056d8576c17b60cdb0b3d8259c18f60d4905a48347483567e812cce506ae3e9209b30fff8317414ba1f7f065f87cb4117946abaa9583474109d5aab8ade82f8cd2954aab85169f2ac3faa2c010f169532af9571e2d0422858b43e7e64ab393c552aef3967278b255c26cc7c9e5b633c5e9a2ae2d7a0b5d13d25c2ae3e3a091d045f582ae2e5a20cea055c598ca4e60912af95c26f42e561f2b0bc58292c2d360a5b17a287df2b6570c010ade85e043c421e8d05618283286570bb92de5876e2ba570bd5160088794cff1752b8b718e05aaa571f2d2295594aebe5a6b7ca295d64ac3cca5cb2ac95c7d24dc5615db04bd8259c192e2c010b5e90534d5896e2b84ed8271c11ce7d7321f69ab128c5717490f4a9992cf856582b0f0a87d543c0a0be52d205f0ae3d2a782b0699940ac3eaa17793dd9836d45d89782ba41587a52b0571e953fe5920ae2c66602b1ec8540ae2e2a1e94b015c7a5417ca6c20bfe5c7a541a66171504de88314a5fa1604b3e5c7f5489962c00bde5d4714a4e55bcb840092f1413794bcb84008c2ac2d820ce10b908bc02fb971fd521658b002db970b8b0f2585e2c1296085b05cd9862af3970bd5364a5672e13b6590d3ac55272e9a16170b05ea87f5458020d8b0b458262c3e2e0c970b4b82b6c2bb61fdb0bdd8276c16f658cb05169dd2cf99542cba9718a3eaf997534b36655732e2d522f2eb665cb02c8a9a74cba6599532ea5c6162d0f9f5132ea5c6162d063f5632ec19609af059f932cce76609beb065dbd2c195e1e3f2659929cade971e9504c299d2aee970c012da5856f2ce970c010ade9cd2cb6970b350b9a932ccfde5734ba1a594d2e9966634bb4ee9ab3286972c0b2aa585a249966714b0f9691672aa97794b26599252c109d794b8f4a831946efd694b85a18778a92971f2d22a65c52e3d2a0c2f04279b864c89a1e1f0f7782694b339764b98a794a2aac970d2d28e65992e100217490f4a826f42f2a0a55342582e042da209050b1c836843efa082d0b3487b243e52085104a682c0c4571684b840085d24137a1fff0fc888ae412b20bc10fbe825343e520be90b34829a4105a094304825ae2e3dc20a010b705ce2ebb6a6b14a9c5c598c3df1638b8fb582bac2f16164b0b4d8596cb0a9758b8fa48336c681a2d49056d823a4cc31698b84f185dba93171dcf05cf911343f3d618b9827826f283171e95068a87d52bd174f8504005ba2e3d2a1e150faa82f94f729668b8617834b42c5d7a8b8f4a83194ee161f88a545c576c13b6648aa945c791c12ce2ca10b5e87d241366570d19308342c7a65648ba7c69623289177d7321f65e22e3d2a0c8b288e9e6b291170c0104ed8281c138e08e730ea87d04fae65b7d063c5dc2e3b96094b0bad8f69c11657b0b9e2887df2b61716590ae25ac2e3d2a0be51ec85cc2e180215bd059a85cd4151a09deae85c2e1418dd6d0b9b9a87ee29a174cb33ff987edc3b9e0caf04d7830bc3e5a610b270985a24d9b9610b8f5c820043d2a69dd04228322cf10215db0503890543cca0a65054787b3c159e3aa724ee83554172a63dd23b9822843e4271732c05822cc4e161f32ac05c796c2eb6178b04a5825ac3b9649731dff5ffce2e9269f30564833dc161e1ef70f969afcc3b6e0b11244e5afce55ca53f30f52972caa7e708450b88972ccf10215db04ed8281c138e08e71d539f5cc1b3240f304c65a7ce180215bd3cd99dbcc166a17353f79d1e5413be08450b8889992ede776730f5285754bae61f2d3e7956bce3f625e20b579c247c2c5a511d21088263c2cca08eebe79c5c44b9e70c010ade9e2042bb609db05038271c11ce7d733479c3634131a40f3049085e0cbf1940f3860096dcc10f216610fa053dce2c5a224f22d655dce4bda1ed3276251dce100216c113ea56dce2b7a7d7306c68263410f21e7521b9c7b0c18057d73b410856f2bae71e9505cf8322c3d2a1e6505328213c3c3e1eef34b9c261493b949738ba287e22e2e7169b0f4d85e2c10963ecb06b58effadce71e950f428ff9aece71e9535d98261414667c72bd39c29bc3e7e17853169529cee76616beb939c58b43f7d5273a22a9a952c4e7166305f28cdbaf8e71e9539d982e7c2d7e0c8b042297eccfb6660731f27826cc91461f3f2dee992f2c0e7096116059becca9795fb38b969a28adf6709db0aed95c3464c20c95105951ece91460c4ebdd9c7acc17e6779cb5d9d76cca76673b38f96972caa7671e95063282114fb6773b50427576ceeb661f2d042292552eb671e952bc98213c1b4a1e1ebcd9c26f43d660b130b8987ecc167e09bf0f96972cc3d2a1ea50aea82614956609613356831fc2c5a166319e752ace3d2a0c8b04999b74cfbba0a650bf7572ce108a17112246532ce137a) (ReplayFast.packedGroup 6 0xb811d2887b243d621f88a833c30043e8265a7064482f8c13da088d0bc69ce9c8c9a16510b6685d8cd4821f5917705ce9e18020be30b6e82d8c2cda6af50b10825e42f7276750b5c5969eb5f60c00a2d3c30043e9215c338538275417aa1fd52b53827242ed27a870b189f7ecfd0e433cab53df29c2d8e09c7056d8576c19b60d3b0b3d832ec4efa36bca153dbb8c2fa17ca786009f7ecfd0e1f41066d9846c61ea0adb0afd8201c130e7c470b3c5c29e18021f49269382724da4e098d053096c9c15b61f3b0b3387af417525d26ad93c56ec744a1f090b7685af41ace0bdb055d9749e108a1e30b693d1bac138d4d27aa9382114f50d5527860087d241b1a098d05309389c15b616670b5e823a42dda09290f848f7c43cf54e27860087d2419b6167b046387d04125246bb05108b382e44f084531135489e2e9a08d0b113c7d243d2a46c7066d85b6c13b60adb0f6d8576c3e76098705a385b1c2e4e1667066382a9c12f63e810b18878c42e1609d505ea82a7c70de55c705d48314412a216a9053682094130a17750ff785c741b1a15c324ee5571e3e921e9511a1824a43ede09d1057487a143bda08bd0bbf82834123a0a8d04c685d342b864f73053f51b1e18021f490f4a82f8cc1f6170b056a8275417aa0c6520439ea1c870e1f413efd9f91c14fe7b470f9d82b6c2cf616fb04438779cd28609290ef187ba4b73617dd054f85dfc123a4f72bda3c30043e921e950b18878c4d28609d104308574415b609290fb7858ec130e1e7b0f42823443db66a41055387fbc17da3fe7048e85dfafc8f0c012e23858c4b1026943043087e8415b60a8d0b5d857ec100e09870fda823c42f727c47841282762b88f1f4905f187cec11760adb0f6d859ec2df608870ef39a50c3d760d870f93824a43bc61ee92dcd91934153e17dd047885dfcd58a0825147987fc4ee161fef1d289e712870f0c010fa485e04fd0e4187063a85944151a1e310f9d82b6c2cf608c70653824a4fa820a0ca0c3d5a1c14fd7e8786008570c1b1a0a2104908bf3aad0f1e9504c291a1e2e3a48a2bd43c30043e9216c70f638271c15b61edb0aed859ec3e4e0ba7065d8259c125216310f189a50c15d20a210b2882084117a166d0b6e5021e18021f4904e49d41c2d8e09c7056d8576c1a76167b065387e9c1976096713be858c43c6217d1043082ea417da4b1aba83c30043d2a45fb0fa09f7ecdc0e16310f188574412a21f6f053f858b43d0a686cb703c7a543e7608bb055d82b6c3db60bdb04438329c3f4e1de70ba387c9c1ace0a9f3ffd9196c1aba16b10fb8822f43fde77bb05f685dfc123a1ff11fbd927741aaa1f88bffdc5c74cff6175d045e9deec17da0c3cb3fdc300417c60a7f0bba82a3410c217f50ef185dfcb7364b7cbefdc30042b86098d0430859842c6231f1053c517ee180208c10628878c43e7608bb065d82b6c3db615db065387dec1b0e0a07054f85c7495f615c32d7dc363412421678a57dcfdec10021e95247d87ea4104a1e3d0ff7877b4cdc61fb124ee85dfc17020d550bf887e2291f71e950bb89a5cc3fdd60fb840085d243e921e951f408d1942bb60a0705c387d1c158e09c7045385a9c1a2e543b064583194a476171d2bdd827241a52372f232d9b1ec11820c510f1882aec17b60d670b5e87af43dba17a9061a820942c2a1fef337187e4c170208b30f2d9f7742f161f210b9082f2c18563a511a375b1ee18021f412c3d858c43c62086104a898f02b0f71f3b055d82b6c17b61fa706b385af43d7a175d0bba82a34ef7717f5061e55eee180217490fa49fceccd761f4128dd87cec15760adb05ed859ec1ace09290b5e821a42fba177f147982a7c74a21ec91fbd87fc47cc951bb8600858c43c626943043082b6c151a16672af685dd2cd7754bb235dc7d243e7608bb055d82b6c3db60bdb0b3d82e9c1ace09290b5e87af42fba539aaa5dc30043d2a1e310b288208418420a7f061282614f11654dd0ff75fcee1802464d053f954ec2c621e313d9d859d4d9b57b3b860087d243e8269430fd0827442ba20adb0bdc824a46dea163b0efc82342aa770c010fa482f8c3e7608bb055d82b6c3db60bdb0b3d8221c3bce0ba706b3824a43bc616bd0f5e85f7415d216e90bbf94e6cbbb64b7ca91dc30042b860d8d04c6829e42cf21661049087d02a8771ea5046a9b76cbab66bdb3eed940ec2c3a177ea81dc30043e921ded05f685fd42fba1f410494858b42cf60a7f056d8594479a16bdb8f4a82994153e1fef06458fd9493b97ddb869497d6abbb75b9b0fa05b76e3e921e95346d859ec3cf60adb0f6d87cec1b4e1667059d858c43c6216bd0f5e82ba49bd60ba90ae18322c14ca0a9f0ff79a5cc18024cdb048e85dfc17da17f5044687d04d9b708210b365336e2dba161d0ba68cfcc2efe0a8d0bfa85f42d1b7719b056d8221c3bce7a5b06949756cbeb717490f4a82994153e1fef064585c747ef61fb10fc9822cc3cb6178b05e58e94460561ec8aeadc7a542b860d8d0f9a829941916378f0b8e82a7c3fde169b06cd87ec43f26178b0b258246c3cb61e1b05d682ccc3da60caca32dc35747f5d7a5b860087d2417c609290ef19366c11760abb0f6d82f6c174e0d670b5e87af42fba0ae90bbf94e6c3e825b9b282d5c16e123a4b7ca82dc58743d2a777d053282a7c3fde1ed30645906743f260b3310b38de3ab7371e950f4287dbc11720a84a9cdc30042f020a0d3ecdcd914151a0c750b6e5366e18021f490b18878c4d2860ae904e8828843bda60ccb8cdc7cec2cce2680b0cdc79943e921e9522f585c2c13aa1fd52e0d9186c169216b1308d8f1f43e7608bb055d9e7d415b61edb05ed859ec3f4e0ba706b399134fd020a9f0ff785dfc174a1f93050e87b4c16661e5b04ad85e2c10960bcb0f3585bac1a36731b04e4826a496370c3d045e5cc6e2e921f490f4a826f4125270eb0434823a411821ec9045e857942cba16dd0ae285eb43f1a0b030bda5846e3e920cdb04ed82b6c2bb61f3b04bd858c4b9961e30a30dc7d242f76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8f05a4835242de23c7d377192c4c2fb60d530fed9cdc43f8a0ce725c99f5cc62a9654f8b4485c74ee16406339fb8e9448fee6f8f057792c4cd49d7e4f86008336c2ece424f0fa09f5cc3b8e1fa10fed8781c14f16a4f8b5d8261c2fce08f106a982092849f0cdb0bb391132b89f7f8f0f3282994171e0c1f057785c747ef61f930fd899b8ce7ee08b31d289be3c41117f8fba3a8ca84b1196f8f840087a543f261fb1045987e2413ca095b0f908212c17021e6b272b58e3e7eca658f0f2b831dc1a3249cb0b8e9b374151d658f860087d24136617112afb824c411620cb10fcb8243c2c820bc9068c9ca3c176e09490bdd821ec15b615db0f8b96f745941728f8b8e82114e7ee3a5136478b004b11d6c8f8f8b8325c15b615db0b638239cfae64c0eac47d8c3c2ece1f67047382b6c3db615db0f9d8201c2d8e0b3b06638b284d3ee16310f1885fdc2fa2174d37fb9bea4c199630f8ade9f5cc981e16c70f638271c3b8e0adb0f6d8576c3fb60d3b0fd387e1c184e0cbb0f238259c594269f70f03858c43c6258810b5e82d74119a17f70be885d34c6f26ff737d4830d42cf20c03056c9aa4a981f15bd06c68263410ea0c0305fa87b0c2fee6ff7053c8281c2bb60cbb165085d343c616ff78532835dc3cee1ff10fd89ea2a8fef08010ba496ef414923eb106245cfde137a0bcb0fe585e2c14961e5b04cd822cc17267b0aaafbc3464b55965f79bfe8272a8bef0d192b4e5e7deadae17d533565a7de13660967064b9a2ac594161f78b458262cd5997ef78ff897d92bdef0b9d06175bbdeadee0b9d054e822faadef084f044e8293a8def1f55045282f9453a96af7b7c68287a95ef080104de87ffcf6ee0b190b8c87c6411320c990b2b85edc2f9e0d2f0b97822bc3d2a60f7064783194681560f798ae903de3cca2772bfbbc26cc19b609db056d8576c148e0c9716008b20af6ef4cb30f168d87c100227cf04de54dde3e220b9d358a50dde3dbe497706889ac54103a0a9d045f971dc8aef2f733cbbc796c2f161f5b285b525de3d2a0a6f2b3b83444d62a081d054e939e4b15a767786ca92eaaacef0a2d06889975c67fa6b1504ce82a74117e4c772e3b967e42dc60c12ae3bc7a54174a1e1ea63bc7d243f4616630f9f9594c2bb609db3f498cfcc3e7608bb056d87b6c2cf60bc705cb8309c2f1a5c350b288254412527d63044a99c9454b973b78f4a8570c10465f3705ce82a74aa9a1fd704df85afc173e08bf04c28de3c2d361e9b04cd85e2c10960a4b0b558216c11b60aab325b828b43fc617e3068892adc816e1e94a55bc29bc3cf27e9313678ab3c505e15db0f7288d0c765e2cf31857592de1a2250b705379fa4c2bb65653261b87cfaa16f1e9504f1902de11a6171521ab57cde1a224337051699cdc9dae09beb39bc20043d2a09bd349b878d41a6a1edf2f2682614f7194337860094a2cb39615db043d87fec140e7e93215682d2488ae0a78b49bd68dc3d2a4ed70b5f829bc130a378f0b4d85e2c10b678570f9f85cb48ec622af3ac2568de180a4ed70f4a85afc130a378f0b4d85e2c10b67a73261bc5b8cd3297437860087d2411620b4905db5e0de906e0a5705db93b5a906f09190f8882b5c18021f492e59822c4156208410ae4879dc16923df50bdd87eec18f60adb0f6d82f6c2ece1e3b06c38571cfae6444106c69489c558965d78bb38239c19ce0adb0aed87f6c3e76097b0bed89df283af0d1913a59a232bdaf17bb2dab831ea9daf0d1939d95db5e3fe2290cab6bd54ac939566d785c58792c2f16094b0f2d82e6cb38972d78f5f834b410fd62d7b9cb98e5c3e5a0a7f0516856fc10460d1d3c865935e188a5f64a26bc30042f760c7b056d82f6c19b616070ae3829e4cb4e5e74afabc30042b7a0b350b9a820fc127e1ddf2b258277ab6af0adb05ed85d9c2c0e4d56a9abc5b8c2c2563578b7190d5e13ba0c0abeabc7d242fd20c1904945355e2b7a6fa9194b859e2caaf1f6b057585e2c2c96169b0b2d91d32e2af0bcb0fe585e2c1496085b04cd8de3c8e994e57863896c2aecaf0c010bc093b941ae20a712d959d3f45b5d4a57860083634131a1e212c005095e18021dc727e687f6c2c421e070b3c5515e3d2a638b0faa5115e7f027f62bc2bc278cd32958578f3282114d629485785bc82342e0af15bd04d98268c17460cf3109b8209cce1a0a26bbcbc56f4136609a305d187afc1a5a737cb5cbc7cdc2d6e6134b9cbc5cb4c72d5397868a87a52c72f15bd04d98344c19260a930b4987a4c2ee61eb70b8787abc19be0d3f05ff82bf413fa0a7304b99da5c2b7e0823274bc3474996576978fa485834c336174f391387bc48b4e57170b638271c15b615db069d859ec197609673c4b9ea1c12521fd51b065e25e18021f4904e497c5c2f426ee3041887f5417521ebcaf8bce89410621e310bc285f42ae2f1f49200b9645c1392431704228fa042bb60bbb0b8458c5e2e3a788aa18bc30042f0208451f408dcbc2bb609db0fa38229c8cb66c7aac8bc7d24dc2e1769047485af41ace0bdb055d821142c616e17860087d241252167b0f3d825ec15b61edb0aed858ec3e760da70b33876ec13b616bd0f5e9205c2f020a610bd09bb8c151a08310fc29489a902f0c010f8487d042dda7d9aa00bc7d243d2a170b056a8275417aa1fd5063295b9c15b61f3b05a385c9c2cce16310f189bb8c2ed265e70494879ec3db61dbb0b845979e18021f4905d48314412a216a9045e87d048cb616db0bba87b6c151a1dbb0b7687c22adcf1f49066d856ec2cf617fb04838221c178e0ca70ef39d59c12520d290b84830043d2a0be30bc0829842f426ee3045d82a7c11121edb04f687aec3ef61707061387c9c13ce1e3d0bc68778cb7363afd0fb7835e43c2a6d67053f9193412a23bf513475b59e2c5a62fd3dca5d59e100217490fa4821a4139217690474858c411760cbb055d87b6c2bb60bdb041d87aec2e0e0d87061387c9c174e09e705038359c117a5067059082c242efe0a9f048e897b47ef61e5b0bc582e2c1796) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8b29bf9e0fc2d7d49ff8f4a857943eaa0ac529cb8f99afdff08013d7f83604163217cf0f5795a34a6fe082ebd7fdedfcd9fe0a350fe798b4cad1a15df0f6f824b49b195cffa9bf87f5ad9ff0c010ade963fc2d32537f061787cb4764158ffb07f943fcad1a537f3d39543fea6fe5f56b07fc7e349efe738b2fbfc7a54191673b6a7bfc30042b7a0b350b9a94dfcfde57b7f8ade87ff410061eb7069f98b5aa6ff160d3d3f58dfe55ca65f6a1bfcab94b0297d7f8b4d85e2c10b62ae535be5d5fe3d2a09952d4a595fe3e921e3111a1836a4a27d697f856a8b0042d167f77064b8b02c83257e7f8f4a83694b77e42bca73fc7a542f4a7bb4ab3fc7a542f2a31f8a33fc2c74ca197a7f840087a54137a1fff05198322c10464e97058c85c643e320899064c8595c12ae17b7043b8273c2b9e17cf069785cbc115e1eaf068c87a54cf7e0c8f3bdfc7c74130a4af6b3dfc7a548952215d207b56efe189217b11baa52efedd7e4ebeb9dfc2b5413aa098b160087c5c112e0c97305582b6c3db615db040382c1c3dce0c8704ed9224ae37f084516059cb8cc95541bf8f4d8212c11b634d0b75fc3474e9254ebf8feb8213c3d7e09f706178277c2b7e179f041b824643d2a0985042287d249a7e733f05ea8b0043e2e0897064b85a5c15b61edb0aed87f6c3e7617bb059d8276c16f6465538a5820742e7a163119fe9cbd42fa2086904e48d772e67f1e652e3b974fc103a0d112346574fe93964d85377b534fe145a5e3f040e9a4fc3cca6b152caa94a2ad27f2c012a5596554192d513f8fa48ecbc59e630af0494578fe3cca0d113a658b00486ee084eb31fc7a5418ca643ebd1fc20042e921e950f598265417ca6c210f6487d4c17e61ed11cc493bd41342082cb21fd40aca8ad443f86329c1b2f07f73b729bb560fe9fde087eb41fc34b4873d483f8f4a87fc43c2a2d110fc4500fe165a2556bfefc25ec3c8e0c973eab98a4aefbf1f17064b85a5c15b615db0fed85eec13b60b7b232a91552c7bf1fff296f85efafbbf1fff0f32829943c9e171f0af78247493b945df8fff91a1c3c9e08452b6f969acee92448b0b638571c15b60bdb0b3d831ecdec556df866d82b6c2f765a6b06a49846c16914adf8eea85f54f9bd52dfbeaf8211499be7cdfac468576c12f64292a66fd62342bb60cbb27cf96e7c2fb60adb0fed8201c2d8e0ce7306fc56f4fae60d8d04c6829e410ea4372bbafc3524169209710b389846c7a5e70eab5afce944123a28f2b9afc5d243d2a1ed30f0a91bdafabf15bd0fff857543baa3f652fcf8336c2fb60adb0fed85b1c19ce7c5f0ae18de3c1b1a098d0b4d821d43cca0a650bc58300c3c9e171f0af78796c3f26171d05fa82ccc3da61e7ebe2fc7ffc98be0a650af75317e3ffe405f0f3f87ffc3cca1e4f0b8f824743fe21fb114798e944f515405f8ade9f5ccd83d5f9fafe68576c9f3f0cbb04bd830043e9216312f369b9e2b73f163127619b9e2973f639f320f8267c873d639f8ae79907a873f629f320f87d243c521dc905c78246414661e9506459f0bc2b861e652e5682d241a9208450600856f484ae424f06c68263415b61fb505308201c5b5e0a790b3c87b0c9725629f8fa4826cc2d125ee3320f878a411ca0ae50baf82b7c3b921e73268f85c2c17aa1fd5041a8362cf85e15c325368576c197658810b189b9e42ca27e4f056d857ec100e16c70b3c836343f6a08753527827629a3f1e953b0f8322cf85e378f0b4d85e2c3cb60d1904229fe3c2e3a0a65060f82bbc3f260cd305995d87e2e460965217582114903e16c70ae38771c15b60bdb0fed85d9c162e1e0724a85b07e1b1a098d043a94ea2a83f15c32b6b5907ef03e17d534d65e07ed03e62cd2d565a07e3faa69aca40fc3004849e0d8d04c682b6c18ea08072d6687d029fdf15bd04d987ffc114609a306d182e8c2f4608f30679822dc3c1e08af05af858fc2ffe0cfd0f7e859cc1ae609ff1fb283464895e0d4f36379f9bcadde5eef0b91971babddf1e95064583194108a6aeeab77c7a542e161fd506c583194d5df0c012db185ab42e3a770b39fb9018c74a247f725b78576c13b60d270b538585c155a7f6f0fa0831d42ca216cd1f389b9e2fedf0801059082e0415821f890f7896dbc1afe1ff1044f56dbe2fea083305f652dbe3e921e95065d825ecaca66e790b1882dbc2f2209510494821a415d232c13117836c417ca165d055485c54d09a082abf37c570cb8de1fd51bc787a6c94da084b0aed836ac19765653373c858c416de09510b288e394d2855c6f84229a9b2d8df1ea50aea82f5411aa16d52657936bc2b860c011f4096d8c2bb61ebd04ed82fec140e1f4705638271c2eba5caf06c6826343e8251bb0ba68598411761edb0b8387fe4bb5f0a6504ec821e29b5f0c010fa487a547d025b630aed87af42d7a09db0fa382b1c138e175d2e5787d04a3761f3b056d859ec110e69430494832142fba0b6f06bf8587419166e73053282fbab95f46bb0b289b9e2995f095d3bcb5d2be15b60bdb066d95d32895f0a330f4a8322c3cca70573d17821148ada0d4905a48f1f4197615db25368227c2b860ba50fa487994108a5b633d17915b4855a0b492b968f1f42d62599d06bf87cec1176679d14798bdcc15b61edb04ad859ec174e48ad04259f39413921e6b0b758346c17de1f93398d5e8be19b6400106a482d24a5d61fd5308d588be117a08350f9e5f0bec05e0b650b6b85ddc3b9e1e9f3cfb9c934106a5d1d0aed8276c138e08e724c5580becf9e16f706cf85c44beae730b041a8a994ba3967cf8f4a9b73c3d4a0c6505d287e94c79d73cf8f88876daa79f1f1105c758f3ebb9e4e13048c9b372bb9f0c1f3c1b5b73ef39e16b70f87826bc15be45f73cfb5e73e3e9209b331c78239419ca0ae50b7287b5c16ee1f7705e785d7c3b9217c90f3982dcc1a323f652eee82114b95a5c4f05ea962342bb6173b065d8319c12ce6e790b1885944fc9e0adb0b5d8201c130e16c70bf399d3c12ba1fb5045e82a34c6fa77bb0be859d3eca9e) (ReplayFast.packedGroup 6 0x7d732f4967e863e9209b343d08317414ba586b63d0906adfe42e7a18b33a9e86f0027d72e3d0c7cb49d5987a1e7e0877542faa3cc104bd8576c3e5a588ce5d0c34659f818ba1a15e836c44929b3a1841a97473a7431f4904d98239415ca16e50baf877243ce61faf05c2977743d2a0d190f968322c183e3f65765087e35a982378f5cd089edc1335b9a19bc78770c2f86169b0f4d8266c1b36178b04258292c2c96162b0b55859ac3ed60d2b06b58236c3f960aab0535879e5e5428aa1057782994b11a15db049d832ec3e0e15e70f189e5d42f2208d129c58230416b18aa1a9cba8483e54317490f4a878cc831609956e5097a54188a094524ff956d3b94308a5348a87c93d943629f042f6b2863e9209b3062e82974107e0cff0b7f832fc1846378f0b4d87a6c13360d9b05cd85e2c10960a4b0b258252c2d960d6b0fe5829ac3c963a514f90bfc862e221f2d0422b5c833e43081d044e859fc3fe21ed35540b3084c9add721b1178599c12ce0adb0aed8336daf81fb218b8e820042e921e951bc785a6c13360d9b05cd85e2c1496164b04a585b2c3ed6091b0fe58786c3c963a517c9082fc43fe215f105c0832b43d921eb1215e87b04a72e3a710faa7e48610021e95062487e2415820b810450ac484132a418ad890e848442a9d1218f9685c44d2fea020d090c5d243d2a378f0b4d87a6c1336178b04258292c2d961f6b0f2d835ac3f961f550af289e3c3d91c6219bc787a6c1b36084b0b25835ac14d60c45761072886100217493f3fbf0843e4209890af882e043d921ec11d387f08610021f891dff85ec452a9ec218ff887b4c5c41cc218f4a87ec5e0421f890b6585e2c1256096b0ae983454bd16393517c776086140e08e71d79aa08614f20cd9056c890bbe0431fb10fc485b2c2f160cd34010680864d9e2acf6fe0600863d2a483f0af290dc3bf837e930aed832ec12f6657ee7e0c7cb4108a17112a0fb9f03af830c016de0856f3cf830c010ade85c44630215db04edb6f06140e09c704739a3cb57830c010ade87ffc2e820a990b4c8355c18ee0bcf059787cbc155e0daf0620879042dfa15fd5e608570d05821f4929bf8de3c185e169b04cd85e2c149616cb0fe5bcb04103a0b9d0f4e82274151e092f334e825843e5a0d190422821e4100e0c0705038781c15b61edb0aed87f6c2cf608c70f8b85d1c197609670ee38b0042c621e31050685a342eea174d04a889c841579f2c18f96b1d042baa1dd534ee9e2047c420878c160c7a54174a1ecede60fe3043d2a0a33064594dfc185ea4c1726087b3da983162d288e9e453c983668b65a069306151e1e650f96b1d03f183081d73a087a541916537f20319dc2c185e0b9d044e82a3c125e6b5f14798bdcd6e021e5b0bc587eac3d9eef41840087fc4f51617b10fd882e04188a08a12bb979d069c26537f2f7b71d0736821fd504c585a2ca6fe634acda0e2d041a320845654072d06c05e162ec5a0c3464108aa980d9a0c7b8c2c25d3418bc18300b268309f75ea078d0613c69180d1a0c2b6c3fb617bb0bed991337a8308455cc0775063e221e4ecea0c7ffc2d129f81051682cb42f7e58152b9a9447416221e1935be9ea34fafe085b062d8596c2f16084b0b25824ac135617eb051582bad88820d650fa487ffc108a17230b8fb3105b88209294b2085eecdaa20adb0f8b969332c831f4905a48352484ae1f690f0482424a602ca412d269df7da481ca418b5994df4f4120bc53b2b749063e2e0c97056d8576c100e2daf04ed8239c6429dc4185bd9db943fb616972d26731063e921fff04e4834a4b2f25a4d370c986e43cfdc441ad35902ac108ab8418fff85c7cca564f730af79f6ac2b7a1fff2cce9dd24fae61679056c8300cdf52166304b785b8c8c559f81c1c0b4e051f021f1131ef63e063cca1f110b169fdac108ae7818f18858c5b7020b4906a49846c78f9db818bdd831ec15b60bdb066d85d9c2b8e7d7326f574e06faae097b0aed8276cbc4a4adec1c0c3595eb020835066a87b542faa7fdf0aed8276c9699f5818f8882114b11a4e930aed8325cb499c5819d28adc030b031fff29bf82afb73030a33654076606151e0d1121ff7a6062be2200ad4c0cec85a3020c2f36858570d8001d1818b919b42b230317490f4a8598c2c26085b0b2d85e2c2c960bcb061587bac3fd61f5b0575baa04132a0be50f6487774a9ca1ed105b4820b413e21df10efa7aa067b221e94d540d2f748579ca81f580825850e0208010f4a8322d79020d810be794dfdce02082ede40c26f519020b7d059f94dfdce0209bec640c26f54902097d0f1f94dfdce0216bed240c5c44fffed0816c40ba2042bbdd881a9bf87cfdd103172d289e6a206100216812e7f622061002098129bf87bdba10380810f6f834441046467f0bc760206a6fe1fd706888213c2c5acf010b8e9272b9e03378f1fb2bdc062cc6d000db80c247497ba0a48cb80d89cc3d29e7018f969a23464e2528ac380c7f3ca6fe69dcdd80dadf42c5a68313de57ac0766021fcf29bf830bc3e5a764ad980c200506020d810be794dfc9dae082ec180c7a54dffe7fff6a8085a7c3dbe0c8b041187a54ef7e58570bc7754063d2a0c8b29bf85afc3fae1ef704df82e7c7ecada010537971dc13c6b10127ff8213b620396010ae18770c6f1e169b0bc58216d3c021f3f0b169e15b3c03172d359991d8ca49a71bf0aed85944e156399ccb00e00043c2655950b2d8592c15d66e8b0f0f768063d2a0c053d39a800418ca1eb90f4a858b4e2ae16631d28bd004132a63171bc785a6c1336178b052585aac15563f6f0f0f7d0062e921e9568008de3cc3166557042d87d542f160be504f2830ac3f561f5b0f64831142dc64e950f0f740062d36178b042d94d5b40037eff042770006163a49cac000d2aac93957fff851a94dfc13bd6fff8b069effa9fff5f7f358a5dffe18024bff0ade59ffe6f1e37e10fb55effe180215bd276b92ffe166a173523ca89992c7ff1f8d25cf50ffe3d2a09bd3f7f825f41afa0caf0f1f82ffc1466)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177704e785a7c3cbecc6167e0768c6137a1fff491882df42efa16b704db87c3d68c215fec918c26f43ffeec3104be835f43e6e0cb70487a69843dfdec318f4a8322c108a3f65060087d243ffebed10448826441b220b9105148215c12ae0bd70b9b87e041482c9d10f528775417aa08d50b6aacf44186215bd0f9d822ec19760abb056d87b6c2bb60bdb046385d9c3bf6170705038271c1ace7d730f5e83634131afb51043a82d34141a1ff90f61976bb67a30a3771e88799414ade3d18f4a830c43e760cbb055d82b6c2bb60bdb044385d9c3bce09c706b385af4fae60a6504c68235c15aefd910b1683214e2ae17571d288785514c1c9d1e8e8b25442bb60cbb06187474618621f3b065d82b6c2bb6176777c8bc9437da31fff5ac8ac344181e0a0f0b978257c187ead910aed832ec12f6ecd10f4a87ffdb5a26d93296f76b463ffe17bf45688793cfaaee780c568c7a5418ca42935e688de3dc5a3162d7b8068b463fe21ed3631099e54c401bcd18fff9177ce0b61e7ef668c7a543ffe1ea50eea829943ccae9910af785c7c3c9ec8d11bc785a6c1336178b052587dac3f969450e468c7ffcfbbe45df0f3f6c34618021f4961c8824c411620cb10558820a410ee0af70420859042b920bc958a8877ddaaa21ea50eea82f5411aa16d529beaad43f6a315bd34fb8576c138e08e7360f6ad46cf9e378f0b4d8266c14ca1e650bc58292c3cee0d7705db85b2c3cb61fcb0fd887e4c2e3a3a510fc482ccc1a4aa120eaa8f154458020c970aedb25438aa30d1964a88576c18ce096734fb85af42be60c3ce4a8c281c138e08e7306f6c5463f1a0d197b288b0043e2e0897056d87b6c2c761f3b059d878c42c6208d12e9585f43eca31e95652887a943f4a0c650f3b82edce86e2ac50fdd87b6c3c760d8722208234394a3b2510b16a0143e4a37d7358286c9463d2a15c31bc785a6c3d36099b0bc58212c14961f6b046d87f2dc8a21e65053282edc3cee0d774a28ce9445d0de451efc8ac1442bb61e470bd38259c594216bd21bc87b74186a16153a95835db60a315bd0fa38271c75e60d8d0bc185dd300a3511d7dc89c1b4176ddf91f7c88576d4f21ef918ade8281c138e08e73eb9826341b1a0a79053a90dcb4f23093b065d9215c3c61fb9184a48ab142f761fbb043d82b6c3db615db069d878ec197608d10b18a46442fa1c391e6c8b3184b9e5fd918ade826cc17c61e0b06618778b5b2309db6cc87364616ee15cf04cfb44436b231fff0fcb87b5c166e63ff66309d374d72e15c373e076646138e08e770887a6463ffed11104af98f7b13231fff0516b86443e5a0a0ec8c8c7995bc21e1918f4a828cc130afe90c0c8c7ffdbd21fe918fffa7a45bd231f2d0f2f67a463d2a1fff648887cb43dfe0b370b9b8303c2e5e095f061f82cb4191617bf36c9bc24552221fff34188b4dc86fe6b7d3ebf8216c14b6165b0bc58292c2c9609ab0ba587cac15d6a4915a488e9445d7653970b8f6d24610021fff0f279ae2d3a81a49184de90cacf796c8913db592f2c3bb20bd9359c87df391231eb30bf993d93e1231fff0af7ba4443c9e1e190b3287ffc3d7208457288bc4442e3e7d735388825bdae2208073a578581bae2315bd0b3c9bea45c49a7118f4a91b343c2abd111bc79ea34d0622d3735be8216c18b6165b0bc58212c2c96092b04d585fac14560aeb5c206f4463d360d9b04258592c19960d6b046d829ac2dc60cd378b094793ca23097b06bdb14462bb60bdb04738ebccfae674c4cc88c308d7601e911b18baa447ee02378ee488c7ffc3e5a15fef888c5d9d46820ce6e888eb84584c20cbef088df5cdaf820d8d0aea9222c3cea55a4ef08c2d242f76a7a12f6b6b8463e9209b346f08239419ca0ae50ee485f243ce6179f7508828b42c5a085f0b8890e7bd4231e950f5ca9f841916a0110fd782e1532c20b8f29e7824643ccae0110fc6a50443e5a1e952c468576c183e0ba53295a1f8415dd94118ade8570c3e5a44d7215682d2484ae0d8d252b8336c2fb60adb0fed8201c19ce167937d4b4d03c023683f042f68046180ad66105c794f3c12321e650f9682114b11a15db0b9d832ec3c6216316dc090a9c1a91a7e186c5834649ec587e18600856f4197617a704b3858c43c6215d1141287b6c3f761ec705a48352410420b711e3e85b7419b6599d311782b6c2dda0b473b5c63786a04ac361051687cb5cbc195e1eb30a9183cbc31eb92e3b8346521c20ad505ea87f541b16168b1600834f43e2e0897064b82a5c2d2e0adb0f6d8576c17b61fdb0bdd876ec190e0cc7055382f9c142e09db068382ded35c2084f25df8b1ccc89a1dc33ce5952ac56399ae18b44a5584939670ab0b968b02c3e7e6b7d21bf9ea34c5fa085b062d85e2c1096092b0655826ac3d56d4e104f18598cf47e663eea70c5d2414de1e7939df9fa4d2e0209792d5587b24ecea1f05043485744197217090419830342fd990e1e0708213c3cca9340e070c7a5526820a650f778787df64249cb048e85cb43e7e683131bf9adf486fe7a8d317eb1d8610b60c5b0b2d85e2c1096164b061587bac17d61f5b0bcd82bacdd1653970b719d5fc3ea9c361f4b0b65843d2a0c655ab087cfc1a32524d38df9c2ad2ac249cadab0c3465cac29561fd908787bcac349cb385589d2c58168001288e9c1b3b2c31eb94cb0f598528c1e961d8b08775412328c6104277c5862ba66356d8b0f3f04109e1e6549a083444108a7a2f1f129c2737cc30c010ade87ffc166a173506cf820fc147eb661868c9fbcbacc31e955a30b098534c2cba12eee87cb5d9420c8b7530669862ebecba0f530e49843d2a0c655130629863d2a09e50faa99ffca8ad92619d28858b48d99a2618b16b8d0384c31f4904d98317414ba0d190f96bfc85cf4208bce630c775518c317d52545ace8368c30adf057fb2e8328c31e950632a918730c20d9f041f9742c2e220d193bff66187a0c20adf057f85dbc170a17117030b3f03a0c3d3a10b88a7e83c0c31dd51e60b018612f615db7fd0c276c11ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x262512447e526180215bd27cf8576db041e949842d8596c2f16164b05e587eac12d60aeb1d2883114e6bdc1498ef787ec43f261f1f0f6987fc416661e5b0bad85e2c12960bcb0ee58f33b2c931fff0b44ac925b49208a3047fa12243dfdda498fffa89242bae08f70b4f830fc2c7ec188d924c7ffc15fe17ff4244857fb449309b30fffa91251092bc498f4a87ffdaf12c131040e82e742d3a095f0f3f8322d2b12870940246912613661fff0bb987adc2e1e0cdf60c4877fbd09309b30fffa0125109308f3045b8783c16be09ff05ceb9c24a04aa308c024c7a543ffed789609882074173a169d04af879fc19166d9363c475e26126e1ff70b2fa6c234f13162d25d571e263ffe9d891bc785a6c3d36178b04258216c11b6838904b7bfe842bb6403f0bdf8598c2c5a5356c1c4c7ffc2e3e1e950f0abc5833b131fff17b9967e43cb6178b0fadbffc4a16e096ecac4c7a543ffe15ef0fd287e4c3c32d18904b7aa624b3f2fff0d4c4cde3c2d36178b0f2dac62611a60b32e8c4c7ffc2e3e1ed33cbb82ccb8313ee8905ceb2225c912c1310fefac223dd131e950ba78593c171e1f8f0bc78295c176ec131064582074113a6ef70f4ab8a243c8a1fa5068c87cb50ee2378f0b4d85e2c3cb65cc4f144c7a3c14ca8b090f4a87cb4108a877153b88de3c2d1e1e9b04c787854109608db78b0652263e220d4ef244c7d242c520a574244c2e758261f8898ba487a543eaa0be50f6485774837dc8898beb85bdc2e7ea708d844c5bfd3611d0898f4a878543fe276d7058d85c6c1136178b04258252c2d961f6b043585dac3f121f552f4abb0832e131f932cca79c26e5ae583ed384ef984173a1f8ec384c5f55ca227d56dd84c7f5599e22c00cd84c7ffc101ea1b10fbf72c263ffedd40c584c5f55ca223cc0d984c20751561d3098f4a831955a11e3098f8882edb4613162d5f5870c263ffe0abf04ef87afc197e09f70adfbb9c35a131e9505198322ca6fe770b2031a28258a1215bf4ab8714262b7aa1090ffe85c458262089d0bbf9ad7ce7ee2f7323fb8796c2f161fab77a082a7b4213b6095f30822742fbe6b5f39fb8bdcc8fee1e5b0bc587eadde82161edb04eb844113a0d190f96bebc414be6b5f39fb8bdcc8fee1e5b0bc587eadde820c1ec504c7ffc3bfe095f051fa1605b812169b0bc58796c3e660cd30b8f77026108a17115c58a67c588120a5b05258356c11661f3304de82e4c6f15c4098b569cfdc74a247f7640487ffdabe280090f3f720262e921e950fff829942e3e15ef0fd8a65c5d3021f88c004f7fc5ffe3ffa10aedb9bc3bfe30c010ade87ffc12de3d413739828b42bdebbf10aed8276c140e08e71d799f5cd5041bbf18600826f41976163177788336c2fb60adb0fed8201c2d8e0ce73eb9829e42cf21fa106cc92e4c3f060bf50fbe85a3417260a630f9a8f623abe3096d17b987e743cb609a70bc58576c13567ddf60f8667c63ffe1dd52149825edca2215db0af78239c7fce7d733f49825bb83e31fff7378825bc7a820a2d6778bbbc63ffe4f9f637873bc619b617db056d87f6c19ce7d73147279bc63ffe403f6378dadf42f7d86f1855ba31c3f5e31e95064583194ee16406339fb8e9448fee09610422bfdc43c8a0a6553b8bd3c45ee61e5b0bc587eac3eb6ef41285b82ebb99e30c97628882a5be9e31e950b37a03c41a3e1e1542788df5c3e6584f184008796c12b60d5b0bc58212c1496161b145a8346c19d60cad0bd89ac2c3d8226671c78603c62c5a6316ffb8ebdc413de218f0fc9991741165af7197b98796c2f161fab77a0b9dc4431e08eef3b8d91745fd5a771b2eb9f5cda2418771842285c447ecacb71160094b8c70de47b2e5b8ecdc42d1e386f22bb6cdc6c2aa65d73eb9a80843d4a098f336b8bdcc5bc21e5b0bc582c6c100247b3253e82304170209dd37ce655c63d2a749304ef87afc197e0c2f0feb82615dce199718fd887e4c11661e5b04ad85d6c2f16084b04a587eac3cd61dcb0f62857143f123e6705f891dcbdce3ae117b38828b42e5a9c70fb38c2075cce20d5f3a4982e7bcce31e9504c287a5499661ef704ef85e7c185e16bf0febbb1c42d120d1906328211495462c01064b8576c13b62c0b2a6594b8d38e3b5b10f9f7b1c63d2a2ee5064592efb18e30c010fff825041a820891042b8275c2e6e0cb704dbb5ec4103aa8710b069d24b50e31e95041b82274173a1e37052b8322c18ca2f73147999b5cd6be1e5b0bad85e2c12961fab0ee5b16047ecaef41056b75ec6a6fedab1041b79ec63d2acbb10beb85bdc127e173f04efaf984173ac4b10fc772ec63d2ab5b104988215c16ee1ff70f0785c3c3deeddb105ceb12c43b6dddb1e0989cf3c3e5a0d1920eb9272c123a0bf6dad8c7d24a04a511d74d8830a41a1e09f77a5882eddb3630b9d0588b04c3d3630a3378d8832fde9624bbef8d8fd2c52d6281b1067f85bfd4363164f05ceb44430363beb1040ea32c37d63c8b17b588353c12320b110f96a94c5a161f6b1c6f0b04c41622174ecb58c7d242c520ab70adb8295c173a0b11471876ac62b6e171147187aac63ffe1f2f051fbcac31563171160987cac63d2a0c8b42c094474887e1fff0f27af2c4162284b0de58c7a543ffe081d0b4e879fcecee79acc658ed2c5e963c4b10f4a6d2c749624bbf05ce8e1bcf359a4b1bc868bb9389630c65318b612c70b02160d5c58c7ffc13fe1dff0fbfa38c4157dc8b18fff8257c3ebe16df66c8742c63d2a0d4f3d1787ae4108ac3312c0a95cd556623d41042d8316c2cb6178b04258592c125609ab0ff585a6c2fd60a2b04f18598ccc967a3f3d76990fb56631e9505b7a54c42bb6087b3baf8227c17de0ba5329570cc62b86378f0b4d85e2c10b6785705b7a54c489ae15db05a483524138e4a56ca98c32ec12f6277cd298c7a95f2621e6506a77e4c732221e95053282fbc113efb212c0a95cd493ba3a51048e9adf4f51a637f63b0704c613661fff471887dcc2b6e088f0eff87cb41a326396c718c7ffd1322da3105b285b5c13ae) (ReplayFast.packedGroup 6 0xdd68dc4cc7a54191681e8cc4cc7d242c520957437872266a04a1e950fffabc6412620cf70ffb8303c3c1e537f0f7b87cb5b36282190632876db5e330c010fa487ffd56320b41061487e5c10ee0a0f068794dfc13eed9b105dba6c663d2a0c6540f46ac662b7a09b30fffad4643bfa0bfd0479822bc13fe0d1929bf87afc3e5a82190f5287a5418ca0d4f4a4482115d091b519e28c834bc107e537f528cf75a5fad1c5198f4a87ffd0c3282190f52b44642f9e172f29bf820bdb3620c650647744663d2ace196f0c8775ca7ba1fd76cd88319418adde19f70c94dfd8611ee198b06b75a566d1ce198fff877fc147e85810b06b75a43c9e17110422af1230c331fff05169ae5d24328a1942c082cb5d56217bec50cc7cb42e5a537f73d887cfb24331fff0b9794dfc3e5a082ec10cc7ffda832e8190bdb85f3c2e5e08af29bf820bdb362dd6906477506610021fff06408775c166e08b729bfb75a551029819ecd88315bd033c819067ba07a3903308010ba487ffd13d2081d26599dc2d7dd281e9069882cc42e621f3105bb8303c3c1e170f0f0085c05a5520d1905ce82fdc3b6e33ff17b9987f43cb60b5b04b085e2c2c960b1b0b4d87d6c3e960ae164f48b4dcfb9609bd285b829dc2f0a33fd13678ab3db3d233f30f9d82b6c2cf6c5e9299287df415a64200e2f4c26cca27e22f310c7859dbb3d309db0aed9594c8aee0a76e4f4e9e242bed89e98fffa07a416ee0c0f0f0785c3ca6feddb15f74607a614669ee8ff74c58356611bee98519a22053dd31fff6574828d415ee099f0fef830fc2c7e0d3f7d74858341a3a1e2d39a27eba63dbed9b10f96b4aa42f1e6af705ef72ba62b7a1fff29bfb6da591d21dfd0687827fc3d7eece90b888353c3cca08454b247b3a62e221f2d4a74835fc113a583f0b16bd2c329d3091d35af9018cee1673f717b999a743cb6178b0fd5bbd04113dc8e98fffa43a413ee0abf065fbcda321d31fff60748283d76d1c0e98fa4aeda566d20c290b88b04c4103a089d20319dc2c2fee73f717b999a74d6be1e5b0bc587eadde820d76ddb4f75a5a6d1db698fff85bdc147e093f04efb75a59111f369eeb493afb66d3171160c474da63ffe171160c48793c3cca084551247f5a62dfed789065f775a63d2a1fff0b448319502d209370697820fc3efe08ff0b7f832fda222081d044e859fd42d2406317b99dc2cd6be73f762c08796c2f161fab77a082c7b42d315c3565082c7b02d309bd0f5987ffd50d20d7d065182a8c3d461f370baf878fc17fe0bbd063e87bfc2d7eac690611a5784103a089d04bfb09a474a20bcb413485e2c14ca1e5b0ef790b143e3dc269ee34a09a61a3208450b88b2d23b8d30a650ef79db143e3dac6997a29ff14be56085b052d85e2c14960b8b04e5a61a4d61a091d0f96b4aa412fd9869caf082274c1f1a8698400826f43ffef9a90b8c87c64193216570ae785f3c2e5e1eaf0417a3ea51562081d044ea56a43c5d8fa98667829958f524ed7040e8227597521e2ee3d4c27a4acfe08450b8893b5c3e5a1f4f044ea9dc3975317490b6787fc43da6620104b5835ac2ed6178b04258252c2d961e5b0be58226c3f120b3306d887ab43d9215dd0bb6656a72e121f930f358212c12b6b188fcd4c7ffd65521dff059b8257c147e0abf0f5cb2aa46f1e169b04cd82e6c2f160a4b04a585b2c3f961e4b1d28b9aa412c2c131040e821152d520a65781465aa73192c428f354f1aa515524e7ee354c7ffc2bde0a65042285c45826298c9040ea77239553d3094554c20742e22b8b0d954c7ae5c551d2a9844e9075d8261e2a9840085d243d2af929064885a443dae1dd70f5b8580416021fd7068c87cb4108a17112e7982074113a16376d94829559e52a0a90b4d85e2c2c5616ab0f2d8bdcce58a17c30f228aafb4153378f2ce282d6c2c961f4b05708fe1416aea7712aaa73ca65ad68529066b87ec416b6175b0ff88592c12961f4b0ee5aeca615c24ea4ed94e4ca45ad68529066b87ec42eb61ff104a58772c3f119329fa948de3cb38a770b05ad8592c3e960ae105248fe143f620b5753b887d5bea53169b0bc58352c2d960ae1062487fc419ad852985329cb13f25315bd04d9a44a43ffa1f730adf834643e5a171131cb8207519919129868ca68a5bc52be61040eb4c25f642161eef14eb844103ad30971e4bec842d360d9b0bc58592c2cd60a6b1f33be8a4108aba28fd14ee3245fd5ba298f0fb68a62e22c428cd14c367c2f3ec8b1044e8207414bed30971e485a6c3d36099b06cd85e2c10960a4b0b25859ac1ad61fcb05358e945c8520c45060f87b4cfdede429dc64a2a847ccdc429c3e4a80a5a612e3c90b4d8366c2f16164b0b35829ada051f0298af7a2a842e3dd029fd908f99d719208eed014c2004137a1635069a83404110216ef0fd887e4c175a091b068d85e2c10960bcb05a587b2c74a27c34c3e4c7ffc3c8a9dc91d2885f2c3f96084b052585c6c1336e3c9061f822754791e3c99bc7b4c234793080104de878d41a6a0bdf3b6b8287b3b93080104de87ffdf3921e35069a830fc113a1f2d53b882f7c143ed08904377e7263d2ad3090ae18de3c2d361e9b04cd8366c1736178b04258292c2c96094b0b6587dac1236085b06d5835ac3f960a6b0f0d8792c188ab2c9044eb44843e5afb2105d78347c51ca0adb066dbe524123e166359a085f8c2e2af888d964c7a543ffe171f6e64825bd8c421e150656b28843ea9dcc98fffbfe842bb6403f716885efb19931e950f5b85c3c19be0d3f0ba78322c18cad3097d9082a7b71931e950fd88f97331931fff04f4a23241a321dfec464c7ffda1920d190fbf743263ffec131040ea03241a32095ec064c7ffdbe920d19060777d263ffeaf49068c8797b5e931e950fff83464166e0c3f0f27940942e3e0da555a4857bda612a1210f0a90a4d80c2096ed5a4f94448525cb49e0a487914c1f215c30f8f87a543e5aa77106b787855d292161366a482b6c19b6f9493939735263e7608070f18858c42cf217910668836643df2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x15bd0fff877f4114608b70b1f85ffc13fef03905cea80e52ae1f0398f4a8353c130ac4996fac87a5340730b9d041187afb007315bd716cb6f6417fa17fd045182adc1a1e163f0bffafb641a9e537f0f5f82c443d2a1e650422826154491dbd98fffb4f641a6e080f059787f7c107ec4d90fbf74f663d2a1fff52ec8355c18ee0bcf0fe787cbc135eab595f6c85a143d0a0a8f0467834643cca0d1130fbb66034bb30c0164ec82d0415ee1f0f5f6c94dfc13eee3096098727663ffeded90aff830fc147ebed90f27be3643ffeb8b1058882afb7db316896c6c77b66180296d906a082f5c136ed6d929bfb66c4106dd6d9de6c8295b2db30c010adebab64146a0b350b9a8367c2e7e537f5b307ab663d2ae4d9596ca2b661a7ef2d984c2b0d6365b392d929bf856fb25b33f6561ac78b663cae1dd7049b822ddc9b2a880de6cc7a543ffed8d905eb82bdc3f9e1fdf061f858fc1a7e09857fcc793662c1a8ab0d26cd4dfc106dc4d98b7fb0985d1b1f8d98b06a160371b3098555ac763663d2a0985546c7a366a6fe0cbed46cead65c1b290d90451832dc121eb798c86ce83658931e0d9867facd6341b30c017fac82d0596b1ff598f4aabd65beb350250632bec84113daf598f4a87ffdceb21737064594dfc18caa868f3acc30043d2a0c8b29bf831941846e2a9041b83505b561ab598657aaf0396b30d0f29bfa2ac413edb3598fff834dc101e1f7f0b7fb0d671ab21ff7069787f7c107e08ff057f94dfd09321e94c6acc200572b20d810bdb85f3c2d5e537f0417b66c565320c8edcacc26f43d66c85905be82c4c2e2608930b5b82c3c15be0b3f053ea0564a6fe09bec0acc7a541916b461040e82e74113a0b4f05bf8319416661e5b04ad8356c2eb6178b04258292c12960b8b05e5825ac3cd60a5b0ee599a7474a2096128e2b24441a3208454c2cad165d8b2bb090bf787ec45cb9ec59f22c8570cfae61e1332eb9a62b68b367cb422c8570dc8b3a0210bb7bb084193d8459864f87fc5d8422c1b2bb96616614ca0c9f376285fbb90b308017fcc832042d021dd729bf87f5c3d2a0c8b6eb4a6063ff3309bd6bcc825f42c1e1e3f5bcc8253ca6fed9b10b5f6de66a6feb298ebccf4e6416ee099f06cfb12659732168929bf87a5419160c230632a44a397330b8f29bf85e7c173ac8b0e9cce0e642c1a888129bf8208d29318399840085d2553320981069882cc419ee1e010b8087bdd8932c5990edb82e74e79ec130e2ccc7ae5b332178b0b4d8de3bb3330d4b0b65acc257651a9998f4aac664146a0c8b6db46c667993215c3454c87b7d5c22ae990b4487ae43d2a0c8b0f4a83195f251ae998f4a8213c1232378f0645879943d36084b06d583444108a73b7160085cf43e2e33fd056d8a39414dd8a99e94cacda5653350256eb474a663d2a8ab1040e82e74aa9a0c6506458308d40520d19042282995b451cc99e24c87b7c3d2a0c8b4d8cacda329331e955c4c82e94143dc499cc4cb226309330c8b528c7e2661916) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1dcf0b4f87a7c2cbe1e5f06af82d7c11be0cdf56dc94dfc173dadb98b06b66c41b1e0d190f4a8322d4b72378f6f5c696e62d361e9b0bc58212c2cd60d6b068c87a5418ca81910422b4aa42e220c5f7f5c829954ee217af76108207bfd730cef0fd8966a3bd73fee90f4a9272c173a089d06c78317c18cadab90532821143e5a171153b885ebd3572081eed5cd6bcc19dd9ab99401bb083d5731e95401c8207525721e570fe7826bd71b192b98fa487ffd3e7208910b1482f5c2e6e0cb7055b826dd18e2a4d90f4a82e74113a0a570f1b8322c18ca0c231bc785a6c3d36099b06cda2e842f16084b05258592c2cd60d2b06b587f2c14d63a511fb2b90a4188ab539056b67ce63d2a1fff4a9c87e5c15ee0a0f048787c3daa720b9d044e82edc2fee0c8b063287a543d720985624c8de3c2d361e9b04cd8366d1742178b04258292c2c96166b0695835ac3f960a6b1d28b90a4188a0d775a9ce8b441001d539a9bf827db2a731e95429c833fc130ab358c29cc7a543ffea939051f824fc2e7ef2d8d49cc7a543ffea439489c8344de5b215fec89cc7ffd34721eff0eff830fc3ffef8d9055fab8e4108ae638d71cc7a543ffe1ea50f328793c1916098540b4798e63d2a0c8b04c287ffdbad21e4f6584af12334731e95456c87a55e4721eb7796c7c8e63d2a92390b6fbcb6324738c3929bf87a547ecac3597c4c85d3b7873615513678ab3ccbae2c013eb9b7f0318731e9505ce94dfc2d7e15bf04c2aa6634873) (ReplayFast.packedGroup 2 0x10021e9504de87ffd9f720d81058c85c6419320957043b8273c2b9e17cf069785cbc115e1eaf29bf820bd86b216850f4282d542caa1f4f4558b66c42e229219068c82074113a0c8f5e1c878bd2b523ff2e7dcc5d243d2a1fff5ddc824c4159208570fdb8303c3c1e170f796c6eee62e921eb30fffbaae416ca1f650b6b8275c2eee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 79, 85, 90, 113, 121, 127, 145, 169, 182, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 127 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h127 : (2 ^ 127 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h79, h85, h90, h113, h121, h127, h145, h169, h182, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b63 b72 b84 b91 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xa5c025d0e2e83170117410bb002e0fce83e740f38373b82e700e743b3a0d9c059d0ccec1338033a1e9d074e034ef0d4e054e80a743938193a049d8227002743e3a0f1c071dc3638163a031d0ffe0e8ec1a380a3a0ffd048e008ef8787038740c3a1a1c0a1d010ec3838183a041d040e000ee1fec0fed03f686fb02fb407db0ef606f6817b433d813dbc03d83dda0eed03760d7682bb602ec1ced0676813b023b700760fb683db40ed836db05b601b6875b41ad80adbf0cb604b6805b43cd81cda066d869b029b404da1c6c0c6dc08d810da006d0fd607d681eb61bac0bad01d6876b036b7816b066b4135a01ac1ead0756c0d58355a07fd05560156e1cac0cad0256822b002b61f2c0f2d039686cb02cb7c06583a5a0d2d02960496804b61e2c0e2d0316868b028b701160e16830b40858105b00160fe683f340f98379bc1798079a1dcd06e602e68673609cc01cd0f6683b301b370d66056680b343998199b02660466803343e981e9bf81d306d34169a034c1d4d06a6c0a98129a014d0f260726e1bfc064d0d26829300934189b02260426801343f181f1bc0f18371a0b8d01c60ec683636058c198d04c6806307a370746034686a341518051b0e460646812341118011be1f0c0f0d038686c302c34061b0e860686814341218021b8783038340c1a1a0c0a0d0106c3818181a040d00060ffaf07fa03fa86fd417e807ea1df5837d017d433ea09f401f5c3de81dea06f50d7a057ac17f805ea1cf5067a027afc11e801ea03fd0fba07ba81dd61b740b7501ba875d035d702ba0cba825d402e83cea0e75877f019d434ea0a740275e1c740c75023a821d001d43f6b07da03da86ed41768076b876d036d40b6a19b409b5806d07ad41d6a06b41ab5f055a015a872d41968096a08b5802d07cd41e6a07341b35c1668066a1d35069a029ac1268026a1e35071a031af0d1a051a837f40468386a0c35810d020d4006a05fc1fd5c1fa80faa1bd505ea01eac3ba81baa05d50cea04eaff00ea0f6a867f41da835aa0ad580b50735419aa04d408d5c01a83eaa0f5503aa0daa82d5603541d5506aa8155025578055079541caa06541a55052ac04a838aa0c5504fe022ae085400550fca83e501e561b940b9501ca876503657c0b28332a099500ca0f4a807f61efc0efd037e86bf02bf7017e0d4a82a540528392a0c95873f033f4092a08940095e1f140715027e86c502c54062b0e8a068a823f401f80a2b8045038540c2a1f7c0f7d868502854042a1c140815f800501df436fa1fe40b7d01bec3af81fca07e50df205f2e03e41de506f281790679413cb06be02be807941dc80dcbc32f835ca0ae501720e728339604e41f6507b2825f01d970db200be82d9406c83acb06b202b2805943cc81ccbe06641a650f3e839f0299404cb033e0d3e829f438c818cb81190219400ca1fa40fa581e9009f438fa0c7c047de1da40da502d28669021f4134b00d20f5283a940d48354b82a900a94394a0ca404a58229002943e4a0f240725fc1648064a1d25069202928249601240c250212801f020970fde07de81ef43778177a03bd876f036f4004a1fc40fc5e07c41bc505e280f1077141b8b02e20ce2827140b78038b87b101b14158a02c41cc5833101314118a00c41f45f07a203a286d1433783a8a0d45815102514028a1e440e45c1378148a02450e2200dec00883f0a0f850f5e03c2f0dc205c280e143b081b0a0ebd81af01614330a09841abdc0308157a1e8507420342c3508150a02850e420642fc0908110a00850f82078281c161b040b05015e80c1072f70e82065e812f41a080a0a0905804101814340a08bc0205e1c040c0502028201000143ff3005e0f9e83fe40ff037f382fe00fe43bf20df805f9867e027e403f21ef80ef9f037c0d7c82be405f039f20cf9813e023e401f21f780f79c0ef036f20b7901bc0ebcc1af00af21979079e04bcf00bc0f3c839e40cf014f20279871e031e408f2073c0879c00f03f720fb903dc0ddcc177007721db906dc02dcff866e026e403721eb80eb9035cc3570157202b90e5c065ce04b808b9005c87ce03ce40e730d9c059c80ce43a701a73c36780a720939009c0f1c82cf60e3806390d1c828e008e70e1c061c810e4107000730fec07ec81f6437b017b3e03d81dd906ec81760676413b300ec0f6c83b640db035b382b600b6439b2033c00d90facc1eb00eb21b5905ac01acf0eac06ac8156412b03a7a0d3d814f005643cb20e580659c34b014b202590e2c062cc08b010b200590fcc07ccfc0f3037320b9901cc0ecc836660598199904cc806607a67074c034c86a64153005321c99832601264113200981f19e093c0b19018c8746034640a33048c008c804f43c783c3383860186434320e3c063d8086068f438320c180419f040c000c87fa41fd00fd21be982fa00fa43bd20de805e9c33d0147a09e9011e0e1ec18781dd2043d03740d74f05740174873a419d009d208e987da03da4107a003c0769c16d006d21d6906b402b4c32d012d201690f340734fe06681a690534809a071a43fbb06340434801a43f501f5381ea06ea4175203a81da906d4c335013521ea907540354f0d54055480aa43950195204a9822a002a43e520f280729c3650165203290e940694c0a50125201290f1407eef838a018a434520a2802290e14c18500852082900140fe4e0fc807c90de482f200f243b9306e402e4867240fb81393c03903d920ec903640d6482b2602c81cc9066481320232700640fa483d240e90369305a401a48752437b81293f0f24072481924349014920bdd80f70092438920c481dddc1bb80892084900240fc483e2607881b8905c480e2017778762067741b120588198904c4c03103d120e8903440d44e0a8802890e44832201226088800890f8483c201c27c3610161203090e840684814260908010904ee807707b770f040704818243410141301040e048302408101013c00103fe20ff10df805f880fc60df005f10cf8827c007c70f78077881bc435e015e301780e78833c409e011e3fc01e03ee20f710db805b883b7603701d7106b8815c065c7036e04b8805c43ce01ce20671869c029c404e20c700071e1fb00fb103d886ec02ec407630ed806d8816c433601363806c03ac40d621ab00ab180ac072c4196204b008b1f00580f9883cc40e6036620b3180cc074c40a621adc0931c02603c620add07180318868c60a3002310e18830c010c7820c000c43fa20dd005d10ce8c13a003a21ed107680368e1ad00ad1016887340334604d008d1006887d403d47e07501b5105a880d4075441aa302a804a8805443ca01ca381940694405ba1cdc0cdd0128c38a018a2045104280028f0fc807c881e443720172203918764036440b2204dc08ddc01b833221f5d04c800c8c1d200d221a9105480148f8724032440922089000910f88c1e200e221b1105880188e0f5c075d0dae834402d76051009110088878403847818400d7434220a1002110e08c1820082200110ff007f0e07e01be105f080f8077860de005e10cf0827800787f03700d7082b8405c039c20ce181380238401c21f600f61c0ec036c20b6101b00eb0835860560096100b087980398781980698414c202601c610630c08c010c200610fd007d0e07a01ba105d080e8076860da005a10cd0826800687c3d403aba0ea103500d5082a8602a00d5d0e508328012870450005087c841e400e430d90059080c843a401a43c0a400aba0921009004ae878860e2006210d108288008870e10061081084104000430fe007e081f0437801783f01e00ee0837040b80338209c1807007b041d8206c00ac1c398002ba1e5d066002608397608c000c10fa083d001d0786d002d0406821d400d4102a0c0cb812821e4103200d20e0a4002410e20831001106084000410fc083e001e07c3700170203810ec006c08160619801a5d04c0806007a070740034086a04150005030e4006408120411000103c3e001e0207010d80058080c061d000d0102808240004070f000700818043400140301000e008300410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x893065948f263bb609ba9ee4c7ffc3c36089b0ece82cb2739335e10add4a7261a661f4b0b6585c2c1316095b0b6d828cc2ae60cb29964c2aa4165922c98f718c94414652cc98f7882b226993083b0fed493262c9208cb041582b2413620c589fa4cb0042da92f49844589d226e931f13065949d26115616789da4c59241a2a0815058a82b243e521f729aa4c598c789239498f1e834cc18660a3304c1827e4155616ab0b858222c6e1208db12584f1261a66095b0ead85c2c15161f5b062d87b8c7f131ea306594be261a660b0b064585c2c1516095b1b848336c69612d898f1e834cc3fc6088f05198a2c412b6170b05854ba263c7a24890641830cc12b6175b0b858262c3e96174b1444492265d6227b11444ca6c42b11308984b482152411315b11f84c56042de20ac89b84c78f43f36095b0f718cc2619060c329184c78f41a663e090f718320c72130c331484c32cc12b621098b8587d6a7c130d331704ce0243f3536098f34857e24c13158104f887ac41591320986998882619160a8b066d832ca68130d3318048e0262e1628098fad832ca60130d330f25856245fe329b11bf8c5b2c1966098b0b6d4afc6100216490f1e821f42d36099b0ecd85c2c1516098b0f258332c3d1629b114588ebc62b121d891978c56c4159216f11678c2ec42b0134f18fb28345249e3223106994e3c63c7a15f9055585aac2e16088b0fcd8256c3d361ee319b8c28cc3dfa087c9eb8c26ec3c612d718b28858a26ae30cb318b887d6a72e31f9b0b8582aaa62e3170b0fcd8d9c27ce30a8b062d8d9c63cc637b09338c236c19653a718f1e834cc3e960ccb0b6585c2c1516098b04ad8266c2db62a309038c57042b013fb19c988598c4f6137b184e68778a4f630d330f258352c2e96170b05458262c3eb60c5b0bad8b2c253631649068a82fa43bd20ac89758c34cc3e9616cb0b858262c3f36095b0b6d8b2c63dc634b18519892c63ce60cb29c58c56c43b1128b18400879843ac215809f98c78f41a660b0b064587a2c2e160a8b04c58256c19b61d9b1518494c64462087c9c98c78f41a661e4b0ba585c2c1316169b0fad85d6c5463087d0519888c62e260cb29e18c59241a2a1e3d0f258256c2b120a3305f48324c1592087d06658ef461516099a95e8c5b5469a22f5104ac859643bc935d18b8582a2c2d361f5b062d8a28243a3093d0f018eb425da30b4b0b4582baa4da30c9305194eb461a0616f29568c5c2c161615809168c7c4c3ee53cd18ed182d643ef134d1849e876e43f060ab89468c200419161e2b1650856025ea30b330fce833cc2c993b51962082ae256a308750efa4cd46127a2151057e824e4157215b90b2c8760c2f721ff890a8c24f43b6a1d59042687ff43b713a518b8585a6a54a31ee31928cd4443ab5225186a9821f278a31f1305194b1461a1a1f8c9a28c2e3c2ea61e4e9c28c5a2c1255285197c88556a60a3170b04ad4814612b63f918b85821aa5f23088b0f0d4de463ee2092093c8c2e8c2de53b9185dd8e04414761f9d1ec8c339c2c792d918ad0831226b231f690418496462b420bd09cc8c20ec2af52991849e82e0c3b0617f29f48c26842c612e91859985dec15f61ddb0f1d85d1c2ece1f970b6a858f4147a1f9d12f04a2463c921ee91cf085b543f3a0ac70b1e878ec15cd2b118efa8cc4618b60a8b06754f44610fa2d11865182f8a6a230a8b062d49446748216289c88c7924166608fb04638239c172e22e10b14828f43dd21f5d0b6a82bcc14e52c11841d8d046118e16d49208cb7842da938118f2482ccc13760bbb0eed828ec2ef615970673858a414e61f5d051e4f78610761dba96f0c585414e535e18bed82c9a4bc30bf305394e7863c920b330fae87ba414e616d50acb8776c2e8d3ae1841d8231a55c3083b04734cb863eba0a729170c239c172e2ce19600858f269c3093d04f385a5c15fa163305c1824ca7ec31ddb0ac34bd862dd216289bb0c3004127a1699046b825dc3f9e1f2f04c7822142c222381055c8c58610760b0690b0c592411520ca90fb94d9861a2a17e506928209254c316e10bf082d0244c3088b0b5587be258c3099b1a30c2a2c19b524618eed85d9a70c30c010bb389d043bb609e104088e2826f431673053949e863c7a0d33058589684524123a18f1e834cc3e962c2112d0c5c2c18460a231d404c686127a1ffd0b01824ca5d430c091b50c785413d126a184008d0042c912aa18b8682432654317e5059285f127943090d0fa64b28615b208b89a50c5f6c3ecd24a18bed8291a714315db05a04a2863c7a0d3313908288c6a4220c1065949c861a2a1e3d06998278c3bc60c231690c202c196535218f1e834cc14462dc09490c34543c7a0d3305858322c3d16170b05458262c3f360cdb0ecd8af0258430d150f1e834cc3e960ccb0b6585c2c1516098b0fcd8266c2db62bc186598202c41821de316e0c598c10f935c18b248757c159139c18f24830643c32162890e0c592449820d329760c79ec2af61ddb041d8565c11ce22c19600828f27983093d0ee187b0c15f924c18f9982b2271831649069982324196520c1868a8202c11460be29ba0c25c416812741849e85d9c11ce1ddb041d8576c2dce157b058382bf414921ec31620856e27c83170b058d4b9061116085a9b20c268c13c5264186688560274831ddb0bbd4a90610fa15810ecd8262c3d152c418600824f41a721f8305a08c10614421db89020c56a42c793f8184e1856e25f031ddb041d8576c2af62b8185a0828241891238185cb8b0045b031dbb047d8239c73031e310b1887924147a163d0b7482ea42c5126818eed8576a75031f9b04f14aa061a2a08a50561832e279030d1505b28249410a924818f3882d0271030d150f0285be261030d150f5187d942af12f01860087924127a09590aac82bf42dce09e70af38776c10761e3b04dd823ec2c7616311700c58a43da20b409300c34542fca1715054287e1244030d150482829e25803300105994d0062b020ac9064582a2c199530018b058242c14e5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8750f318d9c43f360c5b0b8582a2c2dd61feb067587d343dea0a3504864c9563f36170b0b7587fac794134558599858c413d20bbb0fae828ec14e62f95866385b942da927958ecc8ee5661020cb295cac2a2c3ab60c3291cac268c2b9a0a3505f18965618b60a8b0675821d43de9219585248fa5673222380974ac556415f936958f1d8579a4d2b170b0f954ea5618021e490aed85dec792b0b410fc8858a2692b0d450ba28556414a52895860082f6c148e0b41041087f041a8927158fc98568c2de52b158649821f2662b0c5d053948c56134615cd051a82f8c47d20c5b0b3a8c45615160ceb0f7a4f85615ca16d4970ac246c15160bea930ac5ff470120b9a950ac30043c9208b1065882124110a157b041d876ec3c6130158f528dd82402b1e3d06998308c14461ee293f2c2b343d9a090c95f2c324c3e5933e5865c82a2c3c553de59a6882bf25bcb08010ac4876247f922cf094f2c5d6c1316174a90f2cac4417c53ee58edc8d3446dcb0bc3057e49b963c3a09b504064ab967c82095a9972c28ec19cd22e5842e8ee4279cb0c010acb82e5c3bb6083b04dd87f6c3c623f65862882d025ecb08010b24834543c7a0d331152822543d2a21a517d282a042e221f11044885adc68ca3a650f7e8228c6ed13a6586998caa42e16095b0519879cc5d51346598328caa42e161f2b04bc4c1963c7a0d3d10d44fe9613860afc97d2ca6c43e9616cb0b858262c3f36095b0b6d828cc3c7a0d3311748308c496131a58eed8565a434b08010f1e8226419320b5714d88798c44c208ca9152c20043c7a30a50f0085c04117a1ebd123c4c2963c7a0d3316e28a0946c4a3ec505118788c167a0cbd0f718ac143f360c5b0b8582a2c1a9615890ec487ac45bf136258400859243e2208910b5b828041a022de9123c8598c54a239489412c20042c921e3d06998308c7d8a1f110448828041a022de91aa4891e25b8b08010f1e8275412021f010f9e85af450b13ec58b248fec42b121d8912a287ac413620b290b948b7a4560a166317a28cfa42e160d331fa2c7d6c7f112f459b8487b8c2e16085b062d8222c1516082b1468831646c89254586998a6145b0a2245152c832cc3e262ef89b22c5a6c6a423a458abc87b8c648b2e41045548916100216490f1e8d3c453922309190482b2479d21ef104f8856042b8227691354821f43dc62ca90b4d4b61618f225849ac2c5e141465258586998a9647f11298591828ca1454b23a850b858b7e4114633049d42c34cc12b634b09942c20043c7a0d3305b98cc142e16095b051987bf44d520bb115828be2472920ca10ac04ac1651f239989982ca0241a6523058400859243c7a280514e482b242de21ef104f8888142e160b0b16fc856041a7a15c111b4488161a66095b1b84830cc1466157313344a0161a2a0d33152c832cc5df2171316fc85c2c12d63709042a820547b512df98b24834543e960aab0b4d82b246a4208151b044bbe61a2a0a3304ad8556c3ab6170b044582a2c3e9609db0eb58ed2410a928f98400878f41a6617010f80885e418460a230f7187e6c18b6170b05458596c1a961d5b0ac48ff24186521798f1e821f47f62169b0f4d856242e16088b0ef8857c412b61e5b17e4491e610021e3d199c8275467723999044c83264155e3ed916ec886e2677308010f1e832042d6e087d1fd885a6c3b12170b1a94486e610021e3d06998e6643e320899064c82abc7db220391c1c828cc3ce630989c5ccff6417c528b98699828cc12b6155b0b858222c3eb609db159cc7dcc196533398400859243c7a28590f8c8226419320b5705578fb645bb222390b858792c3e561d8905948880244730d330fad832cc50720a331c1cc56c4695128398699879cc407322e91feccbd2410b52fd986238291c3bb617db0bbd8565c3e8e39c11fa44b7662c920d15069985ca411ca1d891c048792a7db31649068a883641466095b0bad85c2c13161f4b055585d2c15921589040a879a42df120d9868a834cc3e262659058a8e0242c920d330f2585624196608db0b6d8222c131616ab0b6585be43cd20ac89b2cc5bcc14e526598699832cc54b31649068a87d6c2db6170b04c5825ac2d962f18942cc20043c7a0d3312cc82a042d6e087d1dccc5a6c1336170b05458256c19b635999ba4828ca4b3332991cccc20043c7a0d330ac082c2c7e62170b06118288c3f361ee2994cc20043c7a0d3305ea828fc42323f190f898c266701233e8904cc5d9410a93f198f8989c625e330ac9040a821524e3316490699832cc3eb616db0b858262c3c96095b0b658562457d20c32908cc59241a2a0d3305198256c2ab61d5b1a5485c2c11160a8b0fa587d6c3c361d6b0ad882b24102a08550659834cc2ee60d2c95f4cb9a4159133e98f258e2c247d3080113d0856025bd31e3d059e85cf419260d3305198256c3ab6170b054587d6c18b60cb3045188ba63cc61ee29e74c20041a0216f11ed4493a62bb61fdb0eed820ec2ece0b9711604bda62aca08449bb4ca424146527699e3485c4c60d22669061948da615463c690b898e4c4681230690ec4830cc3d623da91734c7bc46cd309f11334c34cc19661f53046d8222c3cb53c698400828cc5f52175b04e08262c7351306984ad85c2c3eb624f097d4c28cc2ffa155b044585e6a57531fff0b1b87f34196d3da98b248e9c4159135a985fa8cc4417c539a98ba5876225353088b0ef54c6a63cc61ef890d4c798c71e13ea984ad89b425d5326a91ca48e3c24d530d331a908aaa658c20cb29954c2aac2d3635210afc4b2a62e161f9a9a54c256c2eb6170b04c587d2c2e963b289f94c5c2c3e9629b09b94cbac44f623b2994d88762256531e3d0afe827f47a530a331694cc94417c5352984ad824b414653929860088b8410761fdb05a0831443c6209bb05dd8776c1476159706738b38258530bdb1a14c5f6c14f524298eed85f6c2c4e0b271628480a63fb60b409fe4c57c46f912fc98fa9830ca6f931df10fa949f262e161e4a9de4cc5843b752bc98bb282b226793) (ReplayFast.packedGroup 6 0x90b0f2a875543eaa0cd50b058777413ba2ffc9941c21d46a392283868a878f419861f430adf87afc145e16df04f7832fc123e087d0f9285a4c2ea6169b182887f4a7a0708010b24834543c7a1f19054c829dc3b9e16cf0f9285a4c1466095b0aad85c2c11161f4b0bd582b243f620a449c01c256c6ba21d5a9801c3454164a175306194bff618021e4905998ecf472fa17411f7e829cc2b2e1ddb04dd879ec2c621e310fb48abb27dfb0d15049e82ccc12460d23059185c8c3d6e0b0f0b578757c2c7e17ff0ebf826fc1986090516be831fc462a176f0ae8858c4180a3f6104dd4b5f618a20c4d1ce4878c272fb0d15049e891f42efa1f7d041187adc2c7e1d7f04df8af7419861f510ae88a0f42edd247d860087924127a0b3305398bf642b2e0b970eed820ec137617bb0f3d85f1c122e1fdb0b1887d443da21f690ae887e2419e23cbd05a085a642b321e7d052982d12797b0c01068a824f43daa17d50fea820dc3c7e166f0f6f82f7c78ea20d49d9ec3454127a0b33047e833f42fc61613068985ecc176e0c8f0ed78237c167e0bff0b3e855f42efe1dbf06618a77457ba1f510ae8823bc507b1e63043a827343c0a22d50ef1828d4622a0c5a95eec30042c6209bb0eed8576c3bf60b410404827a253bb0d150ba0824143ac6255d17ae823bc462a167f0628878c4137615bb0eed85f6c2c4e0b27040b87e8c7ebb0d0d06264bd763ac615d10b18826ec3bb608870ac38285c2f7215630602495762c920d150eb18807410a209bb0add876ec3bb617db041d877ec110e1e87052382c1c2fce1fc3178e8574413d20b890b4f85d14164a1753040f830cc2d26095b0aad85c2c11161f4b0bd582b243aca1fb10b22876643b71269d8f298d382753b1e491c88820ec2af60c490674823a4493b0a3d0b6a82b9c3c760ac6904ec331c14760bba978ec7ee42cb20b78938ec263412413b1d8ba9821b2563b093d0f068e4743ffa0afc968ec33a41479351d8f7a8f9c419d5391d849e820342f061e0c908ec2d6c14653e1d8b76832fa5c3b2f891f984d8763c9215db0fed8776c10761e7b0bb3823ec14922f4d0b1e4e07616f21fa9052c823c2403b08510f184ffb61492399111704dfb618020b1d052483124147a16210b84879b4101935ed859985dec3ef61ddb0bed85d1c2ece0b470b6a828f417e609149576c7f043f1132ed841082ae245db1e490aed87f6c3bb6083b04dd823ec3c620a510b144fdb63c920b330fed893a410760b5d047d82e5c45c233150b144d5b6546a080092b6c200416c235cc94b6c30cc12b6170b0f55821ac190a1fc49336c30043c923ccd05a0879c4471a0a490f3d825ec3bb617db0bbd87e1c148e0d170b1485a142e8a179d062e835142eb20a5296d6c59241a2a0d3305d28302c10a931ad84c585d6a435b17c704138309c3bb6083b051d85b9c2b2e08e70f4b8b232595b0d150f7887f942f8938ad8fa58332c2e160a8b0b158266c4e1a0cb89396c32cc765b1ea30b3c4acb610020b0b0ac0857642be23a4c9a96c336c76e9252d848382c1c2e0e1ddb041d828ec2b2e08e7117087a5c4e992a2d8f1e8220c1871222d85858322c3d16170b05458262c3f360cdb0ecd8edd47a212fcd9c28832e26f9b093d0b1d8ed343c7615c30b618579c15f92dcd8531821f26b9b09610ac0497362e4215809ce6c7d9410a929cd84008560411c23ecd858585c2c3b1536cd8fa582b224d9b1e3d06998204c14261fc49166c5fc415913ccd8f248576c3fb61ddb041d879ec11f622e105248bd362b5216289ba6cfe443f89274d9a6a828f2769b15db0fed893a43bb6083b064b82e5c69aa22e09ca6c20041a2a15f10f78856044d420b0b05f48f232749b1eab0435832142f89224d8aec85602789b1d750b064b1362e0a0a6e9a26c20043d36159b0ecd8222c2d16098b0635876ac3d1615810642857c42f89238d8f2488b842c7a083b0bb387d9c108e1ddb0bed85a142ef61efb144a858a43ae21fa89946c5a6c561a3c8d8b858cfa2591b093d068e858f4147a34d51846c5b0c2b860afc9f86c56243b1209f11d3a49c363c7a17431c7a4ac362c92169b04cd85c2c15161e4b06658c832721b1d9b043e4a43617620d35173a484362daa174706638776c14763a9505dd878c2641b0ac914d8827c42b112c0d8495899d42b11240d8ece822b2701b09fd0541821f2601b0d350ac0480361a1a0a4c9ffac300457ea0b411e60825643b712bf58600824f42d321e99055c4b7d6146a337505fa8edd4421208ea98fac5c2c3e9521f5965487d2a7deb1f910fd44bbd619ba083c9b7ac2ccc2bb61fdb0eed820ec10ae0b971b2c4b3d62f3a16dd127ac28b42ad938f58461821f251eb16f10ac44c3d610760b96907ac565c14e53f758b8e83474149d37758645856024eeb1e350ac04edd61a2a2d2106994cdd62b9a09a3051a8d6a25aeb15b90eed8241a4aeb1ddb1cbac34cc13760907123a485d62de215809f3ac24141a292e7585fa8bb443b1126758b4582d2a74eb1df105d889a8264eb0a750ac0489d62ac61ff89e3ac350c19860c0d0f6f491d63c621db904c889e5260eb16290ae8858c27f6b1e490add87d9c2c6216e9061e4aed63c6239c90fc648ed61002169d119a8d2d4161a1f5b0b6d8a2d42e16098b0fa08762c109616cb047085e4453621721165ac56c43d1134b58699832cc3d462134945ac59243eb616db0b858262c3d9616cb05648a6c42b6216a8919ac257414ce1e670bed828ec2b760cbb0ba8878c2426b1f13145c4f8d619ba0c3c971ac59443f19363591c082034746b083b04134a8d62ac216611ccc8be242b012c358ba38331c158e1ddb051d878ec2ef60bbb05738e6026fab1e490b64857442c620bbb1c08828ec5f292dd5859985dec15f61ddb0f1d85d1c2ece1f970b6a828f42dca3ad585ae829ca55ab15cd196ac268c17c522d584e6821d464aa1de29a6ac2ccc12661e33047987bcc14e520d58f028cd527eab170b054587d6c18b63b55865987a8c17c533558ae8859bc139a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaab0b5585c2c11161f2b046d8ee525d37088b04a54da6e563616111fe98f9d4693616cd04428f06a593709e505394d26e110a28931f258e0aa51370d330fa58f58c2e162f1b8fcd8256c17c61e7305194ac6e3c9216c9160d833545802159705cb8776c10761e7b0fed8e86c5c370c0104088278416813a1b868a8de2c17ba09051e0dcb12c51252c1b8442834545fd60ccf0f02858445125201b85cb8ffae662a22e097f5c34544dd6161111f588dac120a26aa91f5c28741a5e364b1d2587e242af6083b046385b5415ca24330b674dbae65d61e489375c2bc47516161118754cbae2bb61fdb0eed820ec2e8e22e11c75c5ea42da928eb9a5882f8a61d72b6b1bb58f9d47c952f6b8f7d87ea26ed70d150b668241458952b6b9a358f5ac46d716cd1c254f5ae1a2a09050f248ceac2d9e21531fd585b5413520a490f3d855ec3bb6083b063d8565c11ce222b0b844d1ae2e8e08c70eed820ec2bb6157b1bc54feae1a660be504e785f1418d62bab8445899c267570b33053882b9414921e7b04bd855ec3bb617db041d8565c18ae08c7179549aae16660c490f3d825ec2af61ddb0bed820ec2b2e0c5704638239c76560ae51795c5b546a5616151bd04ecae2d9e21531a95888ac1a5e23cb04e74d4ae166616d50b0a829cc18ba212b998285c2c3f36095b05f1828cc3e460b130b79488ae3c920b330bd48579448573ad5041e4e0ae3c9230c31f6585b3c5b960c490f3d8776c2ef6162904348f40a47970d3314848c00a5b971e49057888f0c2c52177b0eed879ec40653ecb86008792461960af11d4588f0c2c52177b047d8776c10761e7b0fed89204149130cb8f2482ccc18921e7b0abd8776c1076177b0efd8565c118e1629050a85b542dca0a730fae8574413d13e4b850e8fb0c1a5d364b85f28a70c139d3a4b868a85ac414e216cf0f9289e4a5897388b15458ab8c7097304b1fe988e2a60971e490b648f3347d2a378b86008312414923a8b063882d0247170c01068a8e44410761fdb0abd8312414923a8b05a0879c42d9e1f251c194ea2e6da60d149545c33b479163fd316694f22e3c9216c91e668fa547215388b8f2482ccc436616c91705833b4799a390b0f3d855ec3bb6083b0acb8231c45c22c0119054e42e18020c490524831c44aa60b409705cb14c1a2a25f30b6787c9457e5320b8bd48317448213c0b860082ccc143a3f6d05a0831c414923fed0f3d8bb0418ba1ddb05ae883d257e70d150b49828cc2ab6088b0bd58bda24be70a7105728c30c50e6257305788cdcc2daa17470fa38231c3bb617db041d8576c110e15870b1387bec164e157b152182f8c3e4609a30f17821744b25337385f28273c4cda17c5050e8d94a4ae70b331e9987e2410761e7b04bd827ec118e0b970eed85f6c2daa1f870b0a829cc2d0a0c5d144a87ea250e70b331ce987e243cf6157b0eed820ec12ce159704638239c2daa1615053983174187a163d050e8337243670d151fe98b34c78662b33041d87f6c2af638b314e9828741a5e20c314994e2ce18020d1505a0879c414920a1d06978830c54863cc29599c79243b7608fb183a4f4ce18021fdb0abd82d043ce21f889499c792465a609d10b18826ec3bb6177b0efd8565c2c520a151a2a4f0ce1a2a16cf0f92890ce42a629529c19ce4441076157b1019ce54c14913fd38f248b0042b2e1f970eed878ec3cf60afb0b14821a464460ced19914e74e14122ad294e9c34547222083b0abd831246da709cf050482c9455a70d2f1969c2bc45b8522d38b6a85b9414e52cd38600824f419da3911041d87f6c2af6082704f3831241492255305a0858843bda0a2f0f068e4746dc9255385048f48a72a716b113c94a54e1a6616931bb44854e112621e319c9828ca6ca70d2f1329c21ac60a230029529c34cc10ea1ef51e29ce02411d52c5396008d14e2b2e0b970fcb8776c10761e3b04dd87f6c15f6229293c9c5a4c77270a3305228ce4e2ab6088b0bd54f64e180217a10ad0828124b270c01154987ea43f120d5105a882d042f7217a10ad085fe255271e490f548fd7245270c010f24858c43c6209d10ae88f25251270ccf169185b345c262c010acb82e5c3bb6083b04dd879ec3fb62ae306248292472270c010b18878c42b421fc105a04b84e3c920d151d71821a4102a2ae31d9185c2c17563de30b148e4442ef61f7b041d8776c2fb6157b04dd85aec189233e38600896442c613de3868a886542d620a710b6787c942d260a4490f1c34543e4a089305b2821124dc7170b1d914eb8e45c62ae3858e8cb8e139a0a2e9171c59241a662d631eb182b243c523911041d855ec18920af106598236c11160c6b04e78ca841a293d639bf8834ca5ac723a30b678a58c14e2219494b1c79241a2a3911041d87f6c2af627c306248273c2c520af1059285f942ef635ed0be28776c12ca1f13043585d9c2e16163d0f5187b6c6747169d0fb948e8e2c920d150f928224c16ca084505d585eac2e16088b0fa5821ac2cb6155b0564828cc2fa61e291c88820ec2af60c4905788fc8c2fca17c49f91c5bb43ea52f238f28878c26e470bbb1972858f276470aab05688e20266470c4906048f48e2dda0d2e9691c34541a661e630ef187e6c10b6170b044582aac3eb608ab18d482c544e59322396008565c172e1ddb041d879ec3fb6202313e18f40a40470a1d058e8247417ba298293e1c300418920a4904048920247870c0906978b70e139e30030ba988144184929c3980185d4c6e9a095a9f61cf30c61862a429b61c79ec120e17470fc482ae43c8a16d49e61c2f8c4986300304e74930e1a6638c384ad85c2c7e8930c3868a8830e164a09ce9fa1c5a4c5e87156506224dd0e1906087c93a1c32cc58c2087c95a1c3004127a1fdb059d82c1c13ce0b4104048774470861e390630856e4157208431d21c280c15f92a43869987e6c18b6170b054587d6c3ab635989c21c20243c721dd104f4828143ff60a3b0bc349e0e1802093d0fed82c1c13ce0b410edc856e41a722e9511414a60e3fe6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a90eb98298c3dc5254f8b898228c133a28b898a7c792c1756096b0fcd8256c14660c330f89859241a2a0d3306598236c19b60adb0b6d8222c1516168b04c5831ac103615ab04cd827ac2d9629b11a8782b245d1e0cef11878759413622601042a4ba3e1a2a2099068a85f94491d2a8f8f1e830bc3d9e15cf1647c2a4c16a6087c9247c59241a2a350f056488c3c16a63b0f042a8771459693b0f8f1e889dc3dde2b149187c345468f61d6506774d43e2c920d150f1e8b2b42c3e0cef0549821f419061e830ef18b03c10aa0b690ab489f92581f1565068a4d03e10021e3d0b8c8226419320a9905ab829dc105e0aaf0f0085c043d7a2f770f148abdc4bed35f7862e85bca4bef164918fb834ca53ef1f230f714c7de196608db0b6d8222c13160c6b0b6589e9a55ef0d150fb28f9d4139e24f70b858ccda49ef16490fa5821ac595a0ac8907bc5d1c4d02277697bbc3454120a3d7693bbca98418013b7785998231c172e2c9b0b6a4f5de1a2a0d3310db8a6dc54ee1e95065985b6c154a098b04e785b3c2d962276953bcdedc64ef0cb30699489de2c920d150eb28cc141592170b0f788792c12b635850f444bede3aca0ac89bdbc59243eb608db0b6d85c2c1116098b05d5831ac2d960aa51fd34a6de42a631b7855285b3a436f1649068a834cc5fae0ccf17b282984658e23371f9b82c5411ca157314e4828cc159226e304ad4fcde78a2155b0445822ac76593b378539878542da933378f958ecb2466f0d151eb18cc145362170b04b58f49c2d9a3637042a85f94139d3637868a834cc162a0cb3046d8336c11160a8b0b558e2043ea22cbb0b188573477221e2e97ebc2be472ae32c705308cb5c7bad33d79e538256a47af25110ba34f75e1a660cb30fad8236c2db6170b04458262c3c96095b063585b2c186629b115f34cb5e51ae23971dcb85c2c3e9629b1106b8ecb251af09cd0488828ba41af1649068a87cac1156170b0445859ac1296156b0aad8562410aa2b9706194e55e6b2e16731bcb8e4447022083b0fed87a8c68ae1ecd0f1782734145e09111d934d15e472e0be3062d82a2c3ab60a330699879cc717137978b6688e5c734d3b97978d834ca572f1dc504b483052472f0d3305b9855cc7a51359794f3825946bce16cd1e53859243c920d1506998256c14660c3305898254c196608db0b6d8222c13160c6b0f2d85b2c462e16d50ba38776c2ef6162904348af22462f16490f2483454142a364b1ca38feac2c520d2f0fa985b7415e2177b0fbd823ec595a1ddb0bed820ec15920c4705d38211c154e1d6505b685a142d9e0a2d065685d1257cf164919f48562415922cad1b344d79e594e1e2f0f668ca9a53cf0d331ab38bfc44b4e1649068a8b29c3c5e3f67198285c2c3c96096b04ad8562410aa0c3304b48771468f53f6785308ba9c1a2a15cd165d8b0d4151616d50eb582f9410a9356786998969c7ac629b11c048d99a42cf0c050bfc8310c2ac536678b24834541a661e4b05d5825ac10aa0cb3046d8222c18d623a705308ae9c7f4f16cf0fc2826c44f4f0ac916568273a574f16e51c088ac9a474f164919f48562412d20ac892d3c5b34534d39a78f518e2e2534f25470be6878ba434f1e4b1a94876225d4f3911041d87f6c614e2ca716634ca9e134622a79f0482f8a794f170b19824b29e3c922e910b14828545122249c9853c2594520e16e51c088951c3c5e3b279e4383002564f1f2b053c826443c613d2786678a26c53623c2704b28f31c6c4e16cf0b728e0446af5362790a98cc144cb2170b04d882eac3f093c279fe385f343c5e2f470f3185b543bc60be51a634ff1e2c921e49068a8931c3c5e2e910b14821a451220ac9051e85d9415ce38b90f1d87a8c158e33050b6a85c2c17ca096b042a4cb1e577634471e63c5f34598f24c70f174d31e72e21ef89263c34541a66254704d187d945c120be297a3c59243c920d150ba38776c2ef61629043482b242eca254784d18e2e2728f1e49059983154142a16150b1485dec15f61ddb0f1d8215c3f2e0a730b39884aa688f0c010f248f41c5666083b0fed82c1c730e0a150b1485dec3bb609bb0b18878c413a20bf9197682d02730f0c01148388fec19ca09651c5c87a8c13461e2f12438776c13763c878b18878c413a23f649243c79241a66177b04438561c2c5217b90ae88301419660c631983c7d6c59521de29e83c333c5eca289b14d88c41c520f3a5b0b674c41e3c920d331bbd88fec17ca30070434858a42ef61ddb04dd858c43c621f5104c88966c2df130078b2482b241a2a0d330bb28e2e410aa1ea31c04825aa47f70c010f24824f42daa2fd90ba38231c198e1ddb041d828ec2bb6177b0b7382c1c177616290b18878c43da20b41041087f0469a21db904628200c15f9377b8b24834cc12ca38b90f51899641292357118dd4d5ee1a661e3104c8829e43e5608ab0b858222c3eb6085b1daa4e9ee10060b44953dc592412b634a90b85826c46d99347b868a834cc19661f5b046d85c2c1116096b0f358305410a93bbb9c5d824f257771e490b668acec199e2f65185d858a410d209cd18ddc59241a2a325b056485d9459760a8b06558336c14f20ca91a5a4b2ee2f161e2b0f9c8238271770b0704f38fb926177177b0eed826ec2c621e310fa88264460b52b3b8600879245666083b0fed8279c4eb6223b0b1485dec3bb609bb0b18878c413a20b410f66831443c5d223b860087924127a0869050a857447cb6163104dd856ec17761ddb0bed828ec3bf608870ac38589c2b2e0b2705338339c2f7217f906028318c18860afd1bad8f40c68aa16e5067485e84187a0b4104ae876d418a22a43068687b8c3e46084c9badc787465c5275b8f248e56c13761ddb0bbd858a410d23e5b06728f40a72b70c010b188807413a20b409f2dc28542ba216d5104e858c274b716930bd88ee4a64b70d330fa585b2c2e16098b04ad85b6c6b31285b8bf9829ca60b70d1506998d66c2df20b15053c87cac1156170b044587d6c2ab635989acdc34cc4b37) (ReplayFast.packedGroup 6 0x3088b230c78f42e9627b104c58320c2eb60c32b830c20043c7a0d33112f9cc843fae16f7051f87c042d7a6da114d887d2c2d96170b04c58256c2db60a3306598224c154a1eeeb6d0dd6842c3d4da18673828f2eb430d153f9093a841466095b0ead85c2c15160c2b0eb585ce418720aa50bf28c8bc3ddd4ea18b9c9aa82ed433b270add8ee442fb6085d0b288bdaad5430d15055287bbc112650a10bf29528418661d5b0545875ac645d54a1868a834cc178a0cb30fad85c2c3c96096b1cef542861a660c3915d5828aafe430d150699878141a0a0c3918ef828ac154a0a33044587bbc11b633c8b990c34543c7a5e4105198256c2ab61d5b05ad85d6c2e16088b054585a2c13160b0b0fa5830ac3d561feb060d85a6c3eb608ab0bd58786c2f361d6b062d87e2c2e966c210b5b8343c197a201514d8878141a0a31deb610daf04f78277c105429e08413ae4820bc10c34543c0a0d0512af5208610024fc117af8957c77261db11f6287c842b014fc1b34091602ef8308010b24834c416621e88bde0c2ddc13ae29b0b5e0c20042c920d150f1e94504c18216830f6c8560c2fb246c122e087a54647d45c18400859241a2a6ec10ac09d30411821e8904e287bc457920854b760c34cc6b3e0cb31e408331442a546c1840083454172a16952e60828046b3e08450b628ed7c2b115cc1840085604f18274c18b248d2a42b121eb116645e306100208c1056087a2417e20c2d0f96583061a2a1e3d043e95d043c0a0d0505ca8c77aae830801069985ce4ba8229b118ef8576473323ec5056085ff411460cb2aea0c20041a2a0d3306808d67c187217e517b2832cc79020b65054485912a28308010b24834c42e62379eaf20c20042c920d1506998f9d44ffe6781069882cc43e920d0f05bb833643db277810f4487a54e802170b0f9587e6c12b60c333fc0832cc3ce6249f04cd82a2c16560bb90b3c5fe063c7a0cdb05458266c562977818f2585c2ce801678184009f204a70220153c008316c3e4233e4a9c0c200413ae668122c08a6c4199638ad054587c842ac23774a2c0c2004e3021f2105508b03419717181bf4085c2c2c56356d15405fa0610020b0b0615856042c721561185259a0610021e3d04c18be2413b20c330ac082d6c2ac22fcca140cc8bc1a297c818b6c87b64f00208010b24834549e021e9505f4877a4e802170b0b158aa042ac226a10b88822443e560a78a780c20042c920d150f1e834cca202171104489d404186615c53a0085c2c12d608551f54855cc4e8575018f1e8256c2ab6170b044585a6c1156087d0f7e879e2a20308013300830cc12b60b5b0b8585a2c1616092b17ff5980610020d15069982f142b8a74010b858792c12d61589042a855842ae622090ac05d0063c7a0d330b4d87d6c4a617801840085adc402a1f9b062d85c2c15160b0b0f158bffe2b021561154049ffe7f7e359f17af89e7c5bfe0aa505f74b7fe3c7a2eff14d887d2c2e16095b06198260c525d2eff8400878f466fe098305e28e3fc7f6215d918528e66411821e889c7fc20041a6632df0b89832cc681208db0f908222c14560c3899bfc34543c7a0d3306198256c3ab6170b054587d2c3d56086b0fad875ac18b60c85123f85f94196631df0f3985a0c3dc5247f8b248345410aa08250f788af227f7f1e3d06998224c15262c3f152f8d8fc4d7e35bf04c18e4226b7f08010f1e821f43d36088b0515820e414721f21147c49afe10020d150f1e822543d2a3e3f119f85c2c12b60c3304c1821f43d36099b044582a2c14560ccb051c834045361233f8400859243e960c2b14d887c4411220d01195487f627c7f08011d1f859226c7f0d331f4f832ca747f0d310b9887e12647f29b10b888224414f12c3f868a85adc1a1e20150fcd8316c14b6089f0b8582a2c2d161f4b06a58756c16d629b1061985714178a39df842a85e143d1131df84008256c2eb6170b04c5830ac2e96265f061c4cb7e10021e3d04c182f1410fa169b0f4d85c2c11161e4b05158dd7a5ebf0aa506774dd7e18721f210ac44ed7e100216490ac0823843e220c9104e687d324abf080104ad85d6c2e16098b061585d2c3fb2265f8f9082a842b112a5f86998e0241755225f840085924773e1e810b988343c5f3e279f05bb8fa7c71812f9f90a989e7a6f3f3b9313cfc2a942aed3b9f84008fc7c150216b704eb8967c6b3f0aa50b6b4967e1a2a3e9f193b8224c16ca32ee9f4fc78f43eb60cdb0b8582a2c12b6099b05198b23c18652c9f923085dea693f352f04004927e3c7a0d330f3985c4c6e861ee29f8fc78f41a660aa519978e5bc543e0cef0f77832143d5615ab0ed585c2c1516168b04ad8336c2b360a33061982d4c4a612a1f8b248345476de29b111f785614130a1d65051982b2412b6175b0b858262c3d56174b05428cfbe3de21e8891f7c34cc7dde0a850f55856ac2e160a8b04ad8336c4add3eef86998c3bc2e161f5b06598224c65df0a330aad8222c2f5617b10b22493be16661597052b8a16a61df1e4b04ad828cc18660b850f6287a2276df0d330fa585b2c2e16098b04ad85b6c4adf33c905194e5be1a2a1e3d0699856f418460a230b11832f4113e0bef1837891bc172a29b110fa87b8a48df31af056287b145f5d306f868a85a542b0a22c897d7c3454675e0b8505198b6bc3ab533af868a87a241a962daf8545875ac120a08549cd7cfdb42eba24e898d7c34543ffe0c3304ad8756c2e160a8b05858292c10d61f6b0ff58326c18b620150f0287c54144a1ef10af882fc454f61d5d0b688f4ba665f0d1504828a8ba7a5f28b10aba82b326a5f1eb10b5487d043b11292f8f1e834cc199616cb05458262c133616db12984a8be445e27ce9917cb03c10a9222f868a88054113e0bef0fcd8216c2e16088b127b85eac3aca09b10fc249f3e10020d150f1e834cc629e170b058587d2c10d6169b0fad8a6c419662153067787bbc49ee08e512a7821f416a60c3306128556c3ab6175b0af88222c1516098b0ac08272c18b6174b0f58876243e82)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe30fcd8216c18b6170b044582a2c2dd6169b0fad85e6c19d61d5b3784926263c7a0d333d4487bd4146a0d35049a8243410fa41f12b44c320c19661f1305e95ea2610021e3d0b7a822842b020cc12f8490a26192617fcbe44c2c2c1916170b054587e6c6a5a0be2b244c23ac19d66a090b8582a2c2d361f5b062d9b5c2c1133f8906995022616167609064557c2618ea087cb784c20041a2a1e3d060582f8c43ca35a90fcd8216c18b6170b044582a2c1616169b04558756cca12087d2a84c2cd464e965098400834543c7a1e750f418560418661ec10ee082a542af17e098f1e8228c13fa51f105fa5d8262e160a8b0fcd8336cf8117a09b504831d43be96a098475833ac2e160a8b0fad8316cf8133b750ef15702610020ca30b1a8278c3dea094d045085a343e821580b404c59241a2a1fe50bf282b2417727ff185c8825e2bfe33e0933985bfc62c920a690b685dfc63c7a0d3306598ee5c2e16169b3a00821f414663251106058fc63c7a1f5b066d85c2c15161f9b04ad8266c66e20be2a2f8cb60473220c48acf8c78f411461efd133482f4aa3e33c530699587c614c67af0a0f8c20043bc61f9b0b8582c2c3fd61581059087d328de3176905645ebc689e20cb2ad78c78f417ea380d0efa5cbc61a2a0ca5059282e3a85e3095b0ead85c2c1516169b0fad8316cbae164f185318778a89e31e3d0fad8336c2e160a8b0fcd8266c7a2160f18f24824f43ac61f5d0b748eddc2f722166abb8c2c9418656771849e82ccc2c2609130ad65adc6127a0afd0fac8d342a6e30c010bdd8241c60820cf0aeb8c778cdae31e3d06998298c196620c1043e515c618021fdb0abd83124149208091ba0545c610021e3d0aea9a9c413bd5e71a838832cadce33cc10edc539c640820a48bb38c79243d520ba90524858f455c2157ab538c3454146a2a530f7a8202c19d635113838571c616660ab3062e8f8d2e8e31f690b14551c63c921ea936b0511c61666345316f0968c2d0e31ddb04dd8e44ae0e32a532838c5a8c17c560718f2488654189209a91c8993ec616660bbb1c08828ec15e63d90bdd8c20043cc63283116a834d44c8153b18aed85dec5c0143b1857e834e416815db18b3c825e43b3209912ad8c76e477921e30a2d8c7fb413da1e4eacd8c20041a2a1e3d060582f8c3f36085b062d85c2c11160a8b0585834ac2d36082b0455833ac3ab676310519830cc3bfa6cb13e58c27542baa1ef4b658c20043c7a087d0f418354c43ca080f059b895b419823e09044983162c163473104ef829fc10fe6f31bc988a90c3d460aa33398d1b843bc54731851a8268cba62793105f1896542afd5331868a8317c3f3e0c0b11ca574c61a2a1e3d069987f8c1026083306058b4a2f2630d1506058a90c17c549318400834543c7a1f19064c878bc139a0c0b06618951aec6308010b24855e42cf2171105dc568c67cb616d510868331c13a20a3b2eb0508c62ece26812af0570c62ace54312618c5f6c17b5743194d887a22a86309670ab38776c2fb609bb0fbd88a4a90632381161a9414410761fdb058382a9c2b4e09e70f2482ccca4a240d10539858542daa69d12ae887d9c19ce17db051d8251c17761de50ed4878c2aba31e490b1e828f42f521f5d39285a74618021e49049e82ccc6faa0ae50b148e0442ef61f7b16ea878c43bb617db0b1685cec18ce17670ec3858f4147a15f32a6882574764e1e9904cc87fe2a9a30c01049e82e742ea21f810fe08308410421dad06298f79281a30c0105999754457ea55e10b1e82bccc3c20c5d0b6a85dec3bb6173b04dd858c43c620bf9197685d42baa31e490fce858f42ece0ce70eed828ec2ef60bbb0b18878c42ba22d70a8a8c3004127a1d630f2a8582c58021d971a2985f6c3d3209990ebe8761c2c2e2274a528c794c2c657251b1c8858a2a4a3745115fa9578472b6163d04dd8e904c3c174518599829cc2c2a16d50f728e04457ea395aa428c20ec160e2bf4a828c565c3f2e1ddb0f1d826ec2ece0afb1cc05de463c7a095b0ead91e462e160a8b0b4d8316c97230be30ef18328c5b9963918bbd877943bb61e46aec8c78f4cb220a33061982a4c44a165918f1e87d0c1686087cacc8ddf0410ed69918b4987f4a9323090715fa5c6461a2a54e114a9859cc16ca089305198256c2ab61d5b0bad85c2c11160a8b04c587d2c1a56169b0625822ac2f5609db0eb58316c2e964b612c4885a8c3d9a0be2ac48dbc4419ae0bb928485c24617e21e88a848c7a8c12f2167905cc97c4642c21790b788c30043c7a093d38708298c10fa16fd04518a2e42d3a5a113a8885f54106a08370aef82ee4e2222bb4ba88c5924a222093714d8826742f620ac9263087a22e223099104bc54446edc2083b0fed998443c623b2704c885d5c17720978b308c792416661d632608568463c920b330eb18313c131e164f3b70820ec3fb63b272608c26ec2b760bbb0eed85f6c1476177b0b138565c128e0b27040b8331c19ce0d0d1600829cc187a16150fae85b542c5273e10f7292f863f460c4cb9f0c79442ca21de4b1f0c2a2c199629b0bef0c200469521589153d876c442e955e18bb38339c3bb60a3b0bbd82eec452549e1865a82e742f1951e18bb3858f2c3c31e4905998317415e63e5b0b1453b862bca35f6bb70c76ec566666e18b28878c28dc31e3d0699832cc3eb60cdb0b8582a2c12b6099b1ba1830cab9c31e9d0fb95b3863d5617ab0eb594382a9c329530449828cc3ab60a8b062d8798ce1c31ea30f71543862c920d1514d8821542fca0815054282b2413620c44b3b0c796415f947618b49828caf6c31d8b0fcd8d9c411c14b618400859241a621731062250d861466339306225758617761630b6b0c56a46e461e30bab0c756c15160bcb0eb59f982f2c32615069956586127a1d63057e87f0c2dce1ddb05f35058660a2169abf30c59241a661fff0bd282d242e9217e916d6519862c920d330fd282a12d4c31f130f96529862c920d330fff87ca4159217a516d6822242fd14c618b248345418d2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bf15218b442bd7316cd2a385bae61a6656b917048778aad7361f1069959ae617863fa4a35cc3454164a7d98ad5cc5c2418916ab98599879ec2af62ec10eed820ec17e615971ff55b2e63c9208c70563820ec3c76157b0573939c2b1731e4904d485ea47fd970b98fda82032a1731e49359c820ec9a3215a90bce8292412f60b7b0bed878ec1a2e099725285ace62af60b170b4b8292493b21632a19cc28ec17761fd0ae9cc2ccc118e0b971d9b5d4e63c9241692d0c820ec149215a9268c5a4e63c920c970b4b8265c3bb6083b0f1d8576c2ef60967047382dec14920c490ad4968e6e0322ef4b51cc264cb9c14a39abb883452e4730c01052483124e0325119261c8568410094c39860085e842e1154398aed85dec4f861628bc1cc7a94e7d271d926cc8327ae0731e490624879ec3bb6177b06538769c2c520a2d2becc5d7416d967d98600879242e8e1f4704638776c2fb6083b0aed85dec1a2e157b0b4b8292418921633248c82d04101216290538927662ce21e52b8ecdd564aab24419302c9fe64c9b254d916008565c172e1f970eed820ec3c761e7b0fed82bec14920c49380c9b362f9b327c30538858a2d9b34d993a2c8354c163d54d98fff9ee62c9b31e3d06999d16419061e8306a98778cd4120cb30fcd8216c18b6170b044582a2c2dd6169b0bcd8756c86b20b1d050e832fc166e1ea339c450d663ffe0cb704bf85874d8b216bebaacde564aab34d990b4f5956614b20ce505a25e566a0b21fff220c99164196e1e3d0fff9d16419061e8306a98778cd412097f0fcd8216c18b6161d0b858222c151616bf0b7585a6c2f361d5b362cc77d4ae924988ba2cc78f4e7320d32b22cc78f41a660b1d050e9a2a4197e0d5339cc5416680b26059a6cc85c7a80b367993fccd36642b9d5f99856487f9479014f9985398565c3bb64990b3ccc7ffcb7327b99a6cc87c7ab7331e3d069995664e733087d0b4d85c2c3f363b54beccda2a4123d5d998672829641a894d99868a82c94f6d155998f1e87c0c19061de30fcd8216c2e16088b0f5585eac16a65e98bf4cc756416815e9985429a2a4127a0d3306a9832cc2ce6091f278c9ca64ae320c48b94cd5264163e0c01380c8282411f60b41041d82884777554998f2482ccc2bb61fdb0eed820ec2ece08fb05cb829cc163e0b5d06048bd3410794f19849e82924ae331e7b0ebd8776c147616e70b8382bf417861db90ecc8556443c60ceeae8cc20ec3fb63912a68cc2ccc118e08e705cb85b544bc2083cac8cc2924d233701906245246612e21e710f295446618021e490b1485c2418e20a7b261882d02ec333cc10f19558662b4208090b1487aa43fa15a19849e879ec16f61ddb0f1d85b9c132e6e68be0cc24f42bb6163b0eed878ec192e15e73734510663c7a1e8b20448262c1906390cb80cc30043c920a0931745006617e60cdcbff4c792416660a490624825c418e216290474833a42daa083d057982572e7d31e3d0fad8336c2e160a8b0fcd8266c6e861de2baf4c24f42bb6163b0eed878ec192e15e71846878cae3d31fcd11c0547a6179a2f22b0f4c5a5c82d216c30f1957ba618021e490acb82e5c3f2e1ddb041d878ec3cf61fdb057d82924189262e985a08302418e21628ae74c3004192e1e9704cb8776c14761e3b0aed85b9c2e0e0b7b05a09b9c414420a48a074c59241a2a0b651e408264c158a1fe5062287ec415917b6985a99cf22b6d31e490aed87f6c3bb6083b0f3d823ec14920c490b38830242c517569bcb49cf24b2d24569a178830caf2d35169068a565a616a60b76b4b4c354ce7914969841d8b602e2d34a69068a545a6164a0b76b0b4c282416814169849e8279c2d2e6e69857e878cc10061632ab34c776c2dcd6669bd34832ca8cd31fa105a05e9a61a661d730f3985cb294d316250b8a83092a4d31f6d06248769cf8d31ddb0f3d571a6127a6e711e6082c0c12655469868a834942f894469aad490ea41a6638c306999bea43ce60cb30fad85c2c3f3664f0b7d4c78f41a660bd306418778c3f36085b0b858222c3eb61e1b0659875cc2e5943a98f1e834cc10fa099b05458336c7f1155a98f1e82f8c3f360c5b0b8582a2c2d36178b043e83454a5520ca5045287d8418ea21e4bb54c24d415460be31ad48316c3ec20a8b0bc552aa6a55273c8b954d0bc44da152a98f1e834cc1a7a5ff13c98879cc3ae60a330aad8222c3c36172cbc54c3454164a0a1eb454c20042c920d150f1e94f242e2208910b5b828041a020c0b3b14834f4da520be3042d8316c11160a8b04558756cba520a9504bc574a678a25ff0b694c34ccdc5279292ff8879cc8a5342f105195e4a61a2a0a950652822943e4a1f6105c58222c105608ab26145b8a6ac9249493d045d8a61a2a1e3d32149d0a410fa169b0b8587f2c3e561f9b0ef196f24152a08a50f92930a618b20a78ba14df824126a35a8b214c3454a0520be3062d82a2c2f1647c939e4540a615460d150f1e821f42d36170b0ec587e6c3bc65bc923e4c3294114a1f60ade4cee5c8dc16bc98b51832ca97930b250f0f5cf26c7e277f0a9e4c34543c7a0d3329648308c144616230f118278c18161f9b042d8316c2e16088b054582c2c11560ceb3b6482fd43bea4b8904005db2610026ac90450856043e820cc10f3c5ab2610021ef50560907c2a5930d150f1e8302ce7125949304487d6c19b6170b05458256c13365749043e98fc413fa08a305928a94cb3e17f49868a87c94de931ea32ff853d262e420ac10ac055d2610020c7505319a8243bc61ef50fcd82b042e1641f10b758aa82fa930c01127785fcc3bb6165704dd85f6c3c620bdb1fb256526fc1256492924525263c7a0d3305418320c3bea0cb30575879cc2d160b5b05e9559263eb60cdb0b8582a2c11d61f9b04cd96bc43bc552498f1e834ccb0921df5047582bacd412170b0b4585a6c16b65689043e5612610021e3d2fc4879d415066a0920448c03417e95f898400878f410fa169b0ecd85c2c131608eb0f4582fd497130d35193a5ce26f912) (ReplayFast.packedGroup 6 0x5a55b84a99252d4ab56e522925295618e20a4905bd878ec132e5c54be2ac28ec8c295c558638829243cf61d7b0eed828ec2dce1707219256156180265950ec0831c414921e7b04bd855ec3bb617db041d82aec2b2e1efb0edd8231c2daa6d950f2482ccc15661615268c82ea4bb2b0bd10fe85b65616660a73062e8ea543f516595859990054c32a0ab326f28234ca1720a712b9258656e42a7315384a9925418ba6694a74ac2d04107a569592308576acd2b629505048e1843d864615041e828ec16ce0cdcb14ac300416827c958aed858ec3bb61e3b04838325cb9c96495859998e9414e616710acb9f1a4149170958599829c414921e7b04bd8776c2fb61f870acb8291c2d0a0a7305c985d12b62b0c0105a08b0a42e117315860082ccc18921e7b0abd82dec3bb6083b0f1d8576c194e1da704b38565c11ce099705a0829cc18ba083d066e82b4cac2a16330ec9828b2ac2b0ad30fba85db28c2b0c01061d85c1c16820d390adc5c856127a0afd325285b9c3dce09e70af3831743bb617db041d878ec3cf617670ab3823ec2c760a492d1c83122802b093d063e93794c94a1593062e91f94d2721632a3f2dfe94634216f31b7a8215c18ae1ddb0bed85dec2e2e097b3032829229bcb1e49059982accea7209f30f7985b54118e0ac7041d878ec2af60ae70524856a410796ee5841d93b96160e09e7313255b96d9ca66e58b6a91b962e8e08c70eed820ec2dce5264b972c576c2c761ddb0f1d8241cb9cb15e721925b39618021e492b92831c414e215a90b3887aa4deca16e70af38776c3c7609bb0f3d858ec8ec96f6585999ee94156642652cb296d928ecb0b4116c887f42b6cb3cc10f198325c3d2e09970eed828ec3c7615db063d85dec2e0e0b7b06249c064987215b8acb2c300415a64e6505a08576c17b61ddb0bed879ec14f65ab8a732d499410761dbb3932831243af60b7b051d878eca6497265aa5283002a4cb0b073132c5a5c86494265849e82bf42b2652a53fd28c6842de636f5042b8315c3bb617db0bbd85c5c12f6606586249c06413a57fa586008325c132e1ddb0f1d8576c2e2e0b7b27925ee96f34a63a4add2c5b0c3c660943064b8776c3bcd63a5849e82ccc14e664a50acb82e5c18fa1ddb041d8245c4d3979a58600824f4166609f32952831f4d672083b0edd87f44d54a0c490ad082d042bb61ddb048b8325c94a16aa585bd954943c760996a952c300482d25a193e0c820ec18920b410edd952962b421fd0b252c300416660a730acb8765c172e1ddb0bed820ec3cf61f170fed905a49e4b0c4930b48274aae4b0a493392c79ec3af60b7b0eed828ec3c7616e72992c5c1c132e4325849e8f304b8d21e330adc8590c15f955258599827ccec314525868a87ffce7f20a490f3d825ec2af61d7b0eed85f6c10760a3b0aed85dec3f0e16e70acb824ec3df60a470f638345c3b7608c7061385b5417ca56c504ca82a54164a1f1f355c85b341a2a1e3d069982c943e4a41c50fd482644878a4bc50ff18204c17a61d5b0be682a2c14fe0c5b196a52f163c7a30c322e2856f4a88943c58b24834cc10ca17cd0fcf8268c17c6324504bc5171610021e3d2762827542baa1dd53bc29fe1413bd41c5862e85e742d0a3495067753b1616ee1fcd3ecc55b1610021e3d0fff9d3143e320899064c82a6416ae0a770ee7822bc155e15af0f5e8da6ae98b1fff2aa287bfc2bfe1e0f0f2f820fc7cea6b45234287b343bde1fbf27a2859443f514f45849e8797414ba16850ba28351416060a52b5a2c2cccd70a63452422829cac68b1fff0b0a9cf243e3e1d6f05a98776452d95545868a9aae42d9a09050400878f4bc8a09d50aea87a7c147e0d3f282257916ac8a5d3104d185f3414fd5645ba22859241a660ba504328557ca48a17cd0fcf54916ef220a33058985a4c15de08c50ecc8951ae88b78452a22c343cd15271e90f5f5e1163c7a73c9069e996e2908b1673395497fc2a08b778504ef8268cf2617f8584d197e1617c6168d14d48216aef0b1dcd042e85b7c9a321ef50b39947c2d70b0d150fff87bfc2bfe1e0f0f2f820fc120a768504ad8756c2e160a8b0b4d8316c17c61de3055182ccc3ffe5ff11a90859cc5bc21d6eb742c224c15265ff0bb42c28cc18660a933c1c51a163ffe16cd355c87bfc2bfe0cb70f078797c107e5bf90b5f9f4149a0a1ecd0fdf820041802093d0b49821c41466095b0b8582c2cae0a1581057e83484723a77058b5a82d02ae0b08010600824f4156a1e0d0501821c42b020d2105a08354412417d05868a87ffc3c0a7504a682c5a4caa0975059149875baaa0b0c010b2483454127a1fff05198256c2ab61d5b0b858222c15160b0b0fa587aac10d616eb0ff585a6c2f561e1b044d875ac159267f90b7e82bf4723a0c352402822b42d3a1fa9061095de43f6a0b65058687672900b0801060087ffc136a0cb505a087efc1a420ca30ac0821645f5167f9868a878f4e9f2087cadfcc7ffc2b9a66e10fdf5cfe62c920d150f1e87ffc2d620a713ebc87bfc2bfe0cb70f07822bc3cbe083f0ef787c942d260a3304ad8556c3ab6170b044582a2c3e961eab043585bac3fd6169b0bd58786c11361d6b062d82b24cef24f79043e8f9d4e9f315650b24834543c7a0c45263082a143fca0b53042a8289414d216690ac185a0c4fc94f79868a85594aef317990b2259de63ffe53791f3a82f8c565220c1065189032a6f30d1504829fd2417c57d798400834543c7a4fb93fdc87c94c8f2617923dc8275417aa49798b49828cc50a21f2cb0bcc34543c7a0d330fff87f8c18260a130b99828cc2ab61d5b044582a2c2f561e1b044d8316c188a1f2d0b9685a543b3a1f0d044682f8ac8f31e3d06998308c1446169305198756c15160c5b2f5c85b8aff731fef05f787bbc8f714fb98400878f43e320a991d2551ee61a2a5eb92a3887f34bb7209950f9282bbc2aee68a904f7576e6f37255b9068a82414e55155b99f3a996e6ead2783922b45e6e62c920d3305d287e9415de169321b0586e6d152))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1f0af785a4c164a56f5069e85bf4fada0bbf0ee68f33445c22e910b1e820ec2ece1f670b3d8209c13ce0b170eed85f6c2c1a0afd0b298221c2b0e0c570ec189e442f727238beb6c20042e6a0ca33b2a82f8c2b02085b042c8222c2f364288b4b6c34542dda0b1f04b7857bc2d260b2511f49a9b498da0bbf0b3987cd4adea0ca3042c9e582d4db093d0ee688b841076082704f385834101a0c031fd2531b616660a7305f9820f486720ce6bc36c5bb42afd586d8b768203ad0db1fff0b76825fae0db1fff339a95e34e99a0a09349685b54ed5a1eff0aff822bc3cbe083f25d6904b49b694bad849e87ffc18e20a4904bd855ec3af617db041d828ec12761dbb06138f9d4ae5a16cd0f6696fe43f7e16bf0b5a83544723a1e0d1d2182482ed5b0b333f96831c41492097b0abd85f6c10761efb04d38239ce15a54ad062e85e7414e609f33b16552b618021fa9041e8308412da166d04d69d8b2e15b0b3330e69333413e60a72bf96c2cccbcea408d053983174f119572d8638829243cf6157b0eed820ec2bb60abb0bbd876ecc29a0b330fff8585414e6167326da87ffc45260bcd375c87efad25b08c7273a820ec18e2157b0524504b616665e752e46829ccd71a408cbb16cf02c3b9a67cd05998758c14e6408d062e831c414921e7b04bd855ec3af61ddb0bed820ec14761f870f7d8205c1a2e0c5704738309c2d0a1fa9041e82544512a1e6d307a8218c2ca616f2b3e6c2ccc156616152f3a831c414921e7b0abd875ec3bb6083b051d8581c194e1da7268c85c1c59ea1d750ffa82ce42b7149cd8699832cc4d523306b0e6d6b342c2a5e750638829243cf6157b0eed820ec15761dbb30a656b3616661fff05399023418e20a4904bd85f6c3df64db52666c31747de974cd8599831243cf6097b0abd875ec3bb617db041d828ec194e1da704b385c5c3df609a7062b8231c2e0e0c270b6a9c534aa9a434d05399023418ba454ca1a6c2ccc15660bf3268c82db42f3a0a2caaa6c2ccc13e6794ca2a6c31c47de9794d849e9c234127a0c7d0f695c5363ffe414d26da585363f225d94a0a6d5134dc9a5e7520465b93616660c71232687db417e608dca326c24f416661d75057e9093417e60b6d0f16828b2849b0b3305398237416da0a2d0b2e9e032a89b0b3304f9829ccd71a0c712026828b4c09a1d750f695813611ba1d6ca026c24f42cba780d04da82bf43aea488cabc6c565cbdd21ddb050496e363cf60c48b5c6c3004127a568d0624879ec12f61ddb0bed8576c1a760d4706538769c12ce09a705a082dd411ba1d6d0516859c42cba780d057e8590c122a09d1063055a3618020a0905a08576c17b61ddb0bed8241c168e1f17048a9dbd43da55c8d86008215c18ae1ddb0bed8576c12f62b80bc46c30041412096d274a5223617060a0cb846c2bf4170616430adc5023618020b333806831243cf6097b0abd875ec3bb617db041d828ec2bb608870ac38351c142e15970f7d8301c3d8e09a7062b876ec2e0e0b412486829cad21b1fcd355c524363ffe680d26da8300418ba560d0fd4859c4916a0ba10fe85583618021e490eb187aa414a217b93606922d43eea0ba104308558c100a0914b606de034d6e2085305d685bcc3b1a0bb4bc06c87442f260bacb406c2dd43c5a48b4b806c30043c92093d059987ffc14120b412f748576c17b61fdb2db4829cc3bb617db041d859cc13761e7b048385b1c2f8e1767048b8215c168e0a49048a829c42b521ea9357a877b42d7e76f5057e82f0c3b720903058185bcaedeb09391fc055bd6f5ea33d70be951bd63aea0afcbd7ac34cce7d20cb2b57ac20f445c21e6d0b669add43b9a4f74be7ac78f41a661fe3040985f4ae9eb1649069982e943f4a0aef0b4983112d1eb0d330f4f828fc1a7e0cb2b07ac24f443a20a0d040187ff49dc14f75b3ba8874417860a0cb3bac24f415fa1fb504e182832d6eb79752eba9f5d41a2a090536ba50dd63bda0a2ebebac77b42b7d5d758ef682e7adaeb65750b2993b843e4622a6b2bad65d417f21fd0bcbac77b43d7d5975849e8cc142e161f9b05f187c8c9dc20b03055c579d6166609f3333a539d61802174717c08231acceb0c01059993ed418921e7b0abd8776c107615db06538769c3b7608c704538239c168216d505f982db43eda0a2d05d082dd480ea179d041e501d63ac61fd10b188594410594fb586008792414120b410aed82f6c3bb617db04dd879ec2e8e16bb052485b543d5216152eca536d63bda16bebadac3004127a0b332c2a92954dcaa4335339a9d2d4d96a0ab30669878cc2c660803057e99f642f0616d505f992ad416820a09293452ad617b60c3b2db485f6c14760ba70b53893d2d96b5a55379a9d862e96b0c01064b8265c3bb61e3b0aed82dec570148b586008576c194e1da705a0828b41412176cb79ac24f415a67fa5381a82bf2ce6b16e704f38579c3bb6083b0f1d879ec11f6163b2c8c50cd63ffe097f22ea96954f86a69350f4b828ec15da16bf0b6191852d26b093d0fff82bb42d7e16c30f198590c9c6a7c550ebd538d618021e490524831243d525b150ad0908d4864a0b07041d876ec3fa1423596ba85b9af86b093d0fff980d4e06a0afd0f7385f6c3e2e09d30576878cc2f8616beb81ac564c8fca1632b01ac3004127a1fff064b82a5c3d2e7fa50eed85f6c14765a193e0c85b9c18ae0c27062482d0415fa21d10fd08564c2de60aed0ffe828342d7d45d58600824f416661fff055999354192e16970f4b8265c3bb6083b051d878ec2bb616e7046385c1c16f60b410b6a831242f421fa104f9877cc15da16bf2dd282bf42b8615b8b26ad45541802093d059987ffcf2aa0a490624829c42ce20aed0b5f98d542b861e330499827cc1a0616d52d8a8231c3f42083b041382832c6ab093d059982bf42dce1ddb0ba38245c2daa1e5304f9858caf2ab0b330abd96864107609f31a08545563ffe08d30f1985b0c15da16beb72ac79242b525724bb2ac88b43c795655860082d04b9d272e4bd2ac7f941049) (ReplayFast.packedGroup 6 0xb970b148cc54107942c3868a8241499855cc3ba00828cad9874f43068a5330e1a2a0c0b3ab45530e1802093d0fed82c1c104e09e7057e8e4741386160d0bba8790c16821e2104dc53d0e3b2a7942bba1c34542d12159504c451d0e1a2a0ca53ea156d0e3c924243059952d0e110a50dd237e54d0e2c52080905a050d0e2eea0b40bea1caca4fc1235a8b6a1c7a8c54861ee2baa1c75d416ea0afd0ada82d02f2870d150fca8edd43eb627c92cc85450e180215e1060882d02fc87083b2f21c279c2d2e4042a721c2bf4ec871e49059985b9c13ce1ddb041d85d9c11f60b971170828f48487085d0fce8cb842c516c4386058345298871ea304bc5d10e1a6608b30b5b8343c402a21f514d85a10e180237cd3821c7b843fc20b40b021ce2c47e194043849e91e0cc3d209330b068783414860d03057e51e0e611a093cbdc1c5ec43d115b838f1e830cc14660d53158a54e0e100216610ab085602fb0732090b519f222db070afd0ac9829caeb07164905cf877dc2c6e0ac8bcc1c5ec4e121598390289c5a2d30716930bd882fc42ea61fd314f287a22fd0716ed0bf68793add070b370b6b8275cad0716933341c5d4c3fa546839a289a6443b1d5a83bf4c82bf2d507093d04ac85564e1b95283aa1e9020c2d9a3911041d87f6c2af60a4906249220c3c9260710b6a8ea7447ad48838f24823a4a1fa1628b041c798c6c814083868a8302c3c5a4102b781c2f8c3bc616a32b5c55c0e10021e3d0699827542baa1e9f051f85b7c3dea08eb067582bac2e160a8b0b4587d6c18b60b5b14755140e2f960b6b3f305640e91ba16d4b481c7d6c7d3e170b058f8256ca7f941038400878f41a667d3d300182ef42f7a1fe304098304c3b6e15bf3eba82f4c12b6155b05ad85c2c1116168b05858786c15d646fd053f828d43e5a1ef505fa8228411821580b001c20043c7a56bd25fe87c6411320c99054c82d5c3b9e0aaf0f5e90dd46d354bfd868a82414bbf953fd8699828ccbb2208931554577f610021e3d06999fef499fa5c1d2b7e827542baa0a3f0b6f87bd4548608eb057582f8c2e16168b0fad82d6c696156fda37e9cbf2cdfb696922b451bf62f9a391122f88865477225d18b97eda2a43d7e08bf1521986e417c616a32ff8533f6ce6a578d307e8e444735e083b0abd8292418927019287eda1c42ef560fd8400830043c921e3d203e8776c3cf6090706938319c2ece0a49062485ac418120a090b1487dec11f60cfb0bed820ec14761dc705d387f6c154e092705a0828b43ce21fc10b1082884ccfa09d505ea85b7c3dde1ded24bc599f6e0fa79750ef6824f413de091f0b4990bc42fa6095305a99e1f476a20afd047a9bd74401a16dd0ab65e1f61a6646dd045f859ccf5e1707db454827bc3d7e785ca03edeef43c917fbd8f2482e7cbaea69bd25de831243cf61ddb3ddec5dec3bf674bd0b1452ef618021e490604828242c52177b047d8776c10761e7b0fed82924168216b10f389e6e2d37b731d1c88917c4432a083b0b5887f6c2af679b91c8988f2485b956bd868a826543e4a0b2518618307c2c3e1e49339e820ec11f617fb0b149d2f4b83a7d98ba5ec3004127a0c090bae83124e0721e7b0eed8571c194e1da70b8b828b43ada0a432b9e82e8411e9573d975087b4ace7b0c010fed855ec14920c49235c9707414120b410f38833bafa7b08010b24834542d021e81069887cc411920d0f04478580416021df70ef69b8f4132a08a53b54911a2dc7b0d15048292aa2ec7b1e490fe69c7a4432a45f1041d87f6c2af639133038826ec753a2510be1ec24f4160e09e71ddd9dbd4cec1543d8fe68e44410761fdb043d859ec2af609c705e38209c14920c493bee90f72dfbb0b1f27eec5bb4548577dd86008792412e2457105a0858a43f42177b04068776c2d5a51e0a1eec30043c9259dd30ee82d0419e208090b148ba443c8a3bbaaceed87741802093d05a087e84d5d961dd8600876042c42391d0406833d418127019164f8dfb28dbb0b3304ae890aab5bb157f100a8227cf0da0c5b0ba98ae5285bb54390f245f37610021e3d0aea82f543bbe161f0b7685d4c60062ae504365a3762d461f72a46ed0064166570dda30a82bf2a1bb1e49068a85b243c520c0b2bae5bd76127a1ffd0481876e2aebb1e49068a9c87412ca09a90572876a414921e7b0abd8776c107615970edd8239cd73a09053cae85b343c61795db52e991741a2a1fff0ee787a7c3cbe155f0577962e444561dcd0f928317c3f3e77910b4985bb414656a5d868a87ffc2bfe1fef2c5c888ac3b9a0b7f053f8268c3e4a16ed2e9859176b0ba1fcd2c5c5e17685e27684ac2ec7ffc3dfe1def0fff9fe743f7e405d85e6878c2ff3b0d3304d182f8c3f36085b0b858222c3eb609db2dceda8e419656b9d868a87ffcf33a222b0f7f857fc115e1e5f041f877bc2d7e09052b4e877b48d39799d868a87ffca53a1eff0aff822bc3cbe083f04bf877bc2d7e0905334e95a762d9a5bf8b34ec2bb48d3b0d150f1e87c94e7920d3d37a49e4c2a53b0d152c5c85b34b83a0905040085924913a6b1d04408320419921db73454858da913b0801068a878f413aa1fbd0f4f828fc1a7e1ddf0b6f87bbc65062a530f9287a8cb3616b1da98e82e7ce63b17cd299854c762f9a691d2e8e924c4145d5d1d868a96474a7921ebf045f827bcef221f253b42564761a1e7e1cb48ec34543c7a17bd0adf87fbc3e4a60b0bf0ec20042c920d15069887cc42aee1f252554518761a5e0cbf062f82dfc101e68a8b90eda954eb6a706d34369d074b83b4c1d0ef6832fa983b09ed1f0e5d0762dda0d2f0eef8317c16fe3e7539f687924afda15a90524879ec2af61ddb041d8565c118e5decabf6c7f34d972163d0b6a85d9c3bb6159736f65cfb62d9a6cb90b6a9aae4a8e20a48aef6c5b54dbdb0c010f249a43414920c490638829c42b5216710f54961b4f0da5b15069087e842b4276ed0b7682cdaeddb0b3334b68585414e616730b7694bb2d5db160d04068300c3f6952ed868a878f4127a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb0af58206c2d960bed0b2487bd42ec608e30b468323419520ac905a6875a43e99587385f69a1ce1a2a0ca5066195c0aa0e70d15057a87f3418160ca50bf695acca7661ddf040e8e6bce7665bb391c09aece10764bb3841393acae7677043060054eced1ea1f5b0b6d85c2c13161d8b0f258772c12d615eb0fcd85b2ce36608e105618cb52e36716490ec48562413e24a61056482ca415194eb3a3318eeeaed67159d0fb955ace3d3a1f132d598b8541a595ab38b5187a7419194ab3858e85b7ae5671de1050882d02c5675e71069950aceac463910be59c776c1076177b0abd9414ae9675383045c832e4100215890ec482a8413821580b859c20043c7a1f191a07502ce10020d150f1e98ccc13aa15d50f4f82fd411d6170b0fad8edd4120a0d3335e488792c66769330ee7994cafa67369b1a0787a3ada670c01049e9c34c89a60b40b299c3454120a2df4bc99c7a743d261f72b499c5ce4dba61f77068a8f9d4b8660c0b2919578ce3c7a08eb067582bac2e160a8b0b4585a6c18b60b5b043e8cc243bc552338f1e95f8c11d647910675570ce1a2a1e3d06059bf4c51620ca5058587a2c2e16098b0fcd8256c3b360be30ef1830cc19463742b7e9c3454cfa60b25060f55f4e61ea2c00b3e9df74c2e160b0b0ff585a6c8a06168b057585fac14b656d2bee9c772c12d67e60b6e9d0b0ce0a60d1522a985e5476ea7d830fad8236c19b628b10b858222c151608eb0af587e6c1036099b2b69c20043c7a5c09043e831d414c61ef504f1878d42e1a7c53059095a8ab9a709bb0edd8776c1076177b0abd96a8a89a71e3904e89608c2b721d8305025c34e2cb20851067c5834e18021e490f18858c43da215a10b1487aa43f1167538f1e87e6c10b6170b04458306c2d361e1b06168af9410f97d53868585c74b64646e524e19f254e7265212a2a9c3454146a090504d19f60c97c60be30f7a87e6c10b6170b044585a6c2f367a88ab29c3004fc46093ca329c24f43ac60a590bbc85e8ce8a61603068389284cab17c53840087d847d9a1580a629c78e4168174538eb19bd742f4564538eb185fe4180a09390ab15a14e2cb2085105bc5c14e7cea7312a829c2474b545605398d2826ea80a70a3505fa823ac15d6170b0b4582c2c3e960b4b29495ee4e3c920b330632829942da973938f2482ccc193a0a9d045b87cbc3fbe0cff0b7f820f42ece08e70eed820ec2bb6277727725c64e2b1266930ec45864e18021e49062482924ffd27722a749c7f447bc24ee4ab49c5844a045669384008592413621db11f845aa4eb6467c9524e19c84aa52747130ac458a4e3c9208fb064382e1c118e16670eb38239c3c2e60932449858a4142a60f0a449c79242d921ee52c815824e16664023041e82acc2c2a752304ae5dc4e100216490ef8898228e2708010b24876242b62290d1f845cc4e10021e3d3ec19444c76ea1f5b066d85c2c151608eb04cd82fd43bea16350f1a821f43cea1580a889c20043c7a4be305fa877d42c6a1e350ac0879d410fa169b0b8587e6c65a96a138fed89dda94270a3505fa5c84e8dca5213841d8599c11ce0c010f248b86c9fc650dd06249ffa4a6854413ac09878f2f0273e7529e45604e3e161e8b04458262c10361d9b3bf15004e434e0bf4bff1c200417ea55090efa53f8e2e3a6724bbf1d5a8c10f957e38400878f417ea1df50b1a878d4dbc54be38699823ac19d663e38b8582a2c3eb60c5b2f385b78e14ea0c7515205d78e10021649068a87ffc11020c81054082c4419921e570bab82f5c106e1f37065b87adc176e0905207159b8e3c921e510518857441a1a16290f72821743f52163d062687e343b460aad0bda5d38e11c21d88aa71c24f416660c4d042687e74b6860c03053982bf42c2a2990a071c345416324ba3060583454dac60ced3454858dc163a081d0aab82cdc194a66fca9b1c5c2c15161f9b04cd8b7343bc56d63b33182bd4f2c61ea50aab87fb4ef457963ab318555c110a15d320b18b004c2c750dd20415058eaf1a0b3704f690bc4600609d6bb31d1d0cf34556638ff69a2a2ccc77a630b1b5198ee8c6093cbd31c24f488c61f55066a8b0042b2e0b970eed820ec2f8e3bbb15d49d18ea9860bc30b818783288c70d1504428aea4e3d2083b23d19de8cf5463bbb2a6187c24194a155923515de8e3c4a359f33d1dba148a5147a3b5d187a942fda1556b5d1c5fb4f5454ba385309b10cd3465da30ff6858442aad5da3868a858442aae42f1065291d0c186679a3b9e49cfa4934569a38488858da93471e3d37519a8243bc61df5062d87a0c57296ea38f1e92524150621e4ab51c298c18ea1f4ca351dc6442dad7aa3b5518555ab54756c305245aa8ea1ba543ca551c20ec3fb668a2a951da10c435a7e4316c05f28e18020b971a29820ec3fc21ee110145928e2c7a44a3ada1828f2f1471ddb069382132d1470c01057082f84168150a385f18778c15463520bf91d588c2c515f238f1995c8c12654f2384d183232ee47167129a155c8e127a0b33066982b4cdb055b238fed8b86c9dc94b239cd789ddae6470d15375c9a48c3bc60a5b0b4582dac73994d23b77288e02ea471ee50b6a5548e3e422a2cb291daf242bc545238fe687b7af2470d150f029bae2d2470d1505ca8a6c443ea1de2b091c5ec41489412384d18578afc471e39049c96a0adc471f2d0ec48ba6c3c355623900d82ccacc47098506425188e139a162f0b6687b34125e085d0b288dc8c80b94223aa3888652f8471e49047d82e1c2c520a150ae883012c847578d16005108e2c763695057e5608e127a0b0704f399d8415715023a86e9bf0ac04715f1061c5008ef5860a151dbb57f0e2e821580b7e1c30043c92088529418b0042b2e0b970fcb8776c10761e3b04dd85eec3cf61fdb057d8292418921629276195b0c3ed20cf10fe087f42d3875ce90f195270e2ef608fb0eed820ecfd8541c3a76182922fd870907064b8279c86494ec3be6c87922ed87586d3ab455b0e3c9245710b38858a2f5871e490599823ec11ce) (ReplayFast.packedGroup 6 0x155b0bad85c2c1116098b058587d2c3eb61e1b04ed85d2ce9361ed504ea82f54186e09f706178567c2fbe083f0b1f82cfc13be1f2d058c85734110a17b10b6f8213c1222431aba4dc7ffc110a7d1b0bfb87fdc125e0d370fdf8577c2cfe09370bdf8217c18fe0b193d8d829842c22164f0bd88d2a2f6374b1b218d82734117d4b1bb8c898c6c2c9d531b8f4c8c052c637751b040050c6e163a72eabe8dc34541a66156504d196e72ea3729b10bd89c184fbc21e89066089732d2371ff104ba831b2e2371fff2e0e85bb4fd060b2f05ef8303c2e6e097f0ebf879fc2efe0a5f068c9c86ca2866deab90dd342cc435521ba6f5995cac4371ecd05df5086e3ffe75e3320d93dacb83a16ed0fe6825fac8371fff2c0d93b2c12fd581bb00d97faad0370cbf280d8293ae0374d0b39d95406e53626042b00dd3dacb83a0d113f4157faeefd657eb27658303aefd74ecb0b9b55faef3d6380337e5970742dda7e83059782f7c3afe1e7f0bbf8297c1a326deb84429cbaa9bd71f55160088654189268710acb5e7aed3d64ecb05ef5a7aee3d64ecb05975c7aefdd66f310b7682c1412dd7eeb858c9ebaabdd71e490599823ec11ce39c1064e82a742fb97aebb57593b2c14bd6aebbe7593b2c2efd72eb8f529392aa5d70d3304ad98f8c3ab57ceba6759d3ac9d961d7ea675ddb2c3cfd74eb91c0820ec3fb608273075970749ed568eba9d595784764e46cb27d8583aeaed6776b16009b1ac9d960bbea7b5d0bc4df95776bbe51915aaaed77b6b16009f28cd4d57b6bbeb582f8c194616a33b6197fc42fda796b3f415f5ae18b64fdd05458203c3ab64a2b3cb58793a8ad776cb04b75e5aef2e616a5068a9a9acabc2163d0b4e9bc0c10b64fdd37ee8222c2bde09db0b499992c7c121e95346e5a9ae12de4fdd37815c9ae3e261f652e70589ae1802093d0f069d50c2c196c6b8586901acc8d5746b8ac6858f2a8d70c630602591aefb5608850f2482ccc18ca0a650fc787a9458224eb2a035de62c9f564d0b0ed29aaaa9f577dab0ed2928ac70060c6f230582c142dce1ddb04dd8ec9aa7573b273b50951c477217dab9f3a82214af961d5f0bff9e6accb570d1522d5c2c94193d79ab8442824f4166657cb04118248c1a460b230b91821cc2d5e163f058c8345495561ea50ba78302cd55742f1251552aae1a2a0c0b0f249b8ac2e9e6d2b0bb78e00cde5615db05ed87f6c3bb617db041d826ec3cf616bb047d858c4c1a669cb0fb482f42de57672b2e65875fc2dda6fcab395c30043c921e7b0abd8776c1076177b0edd878c42c627d2b8b28831445c016d2bbb70820ec3fb6157b26659732c9fba1d7eac95d25a4d2570c010fed82c1c104e15b90b068783410c27704b715de8ac3fb6083b25158e00cedc2176ebd15dc8acb457380325155a8ae17420b40a515c5fb4df95722b8f2485dbcedc23b272af0820ec137615bb04238776c2fb6177b0ac382c9c2fda5fcb051e858f410ba1629050a91d2abf972a433da55bf2e14661f13064997fc2af971e4905999772c193a0a9d31e59e62c3fba1f55352558f2e15aa1755352585f72bb9775cb0baa98e2c738175cb849e9f62cc0961f5504e182f0c9c8569cb868c87a94189171cb8f3d875ec3bb60a3b0aed85b9c184e460aa765c5bb4cdf976cba7ee85bb4d2960be2a365c21742c797acb8f2487dec164e1629042e87aa4189962cb8f24828f419d2361cae65c3124e2960a48a665c792417c6554b0f3d825ec2af61ddb0bed820ec2ef615870fc382c9c11ce7b4b0b1e828f410ba16290f7491d2e2dd20c04bda5c30043caa1d55060287fe43b420b410b4285ad4109a28950bf785a4c8c95554b862482924e2961d7f0b769a52ed2d224c306195c52e18020a09380c82d042ef616b50fe09e28a9c97508b35515d92e2d361f5b36b85992ed2163e08a325c2f8c3d460aa32b7a5a92ed76608e6a525c209cd915724b85cb94e2aa4970c01049e85f1c184e0a270eed828ec3c7615db0b73875ec3e0e0b41062485e84cd7215b8a825d108c1681604ba3859342c5802159705cb8776c107617c704f39a82a8f17080d0be38209c3bb6083b0acb94e2e5802740ab1c5c5decbe1608fabec5d342cb5155d8b866598a2c47414d8b8430856e2eb170b330fe787cbc2f5e4f98bcc5c792416660c9d054e87cbc19fe16ff0bdf820f43b9a176704738776c107615db0b7394a2af5170cf5040656a2ea116740b3b21820eca5170827230558a2e77a26590a145d822417c57c8b8ebd9642ab9176d7120445b22e13ce460aa645c561c3b0e1ddb0bed85d9c3ef61d9732515a22ea286770aa445c213c19864ab2a845c33545802159705cb97c2e3bb6083b0be393acaee1708272f2155c2e16ba175d3f9151c2e3b9a76433a059342c10760827350554c2e173a0cb50f5650c2e16661e0b0505829cada174c0b2685c7f6c49d2083b047d82e5cb68622e0ac85c5a948385690b8fcd8216c18b60a5b0b858222c1516168b0fa585eac3ab60b6b207485f4a8c17093d260599ae4d4170c01049e878342c1a0ab50b5a9f02e86860afcae05c2fc4f9b96c0ba6798277a981772b306005d02e11f608e705cb9128c45c1780ba7f982984dfe629b10fa585c2c11d609110b6f82fb413e96ff38b088213a9fe76ef306a18221495e629b10fa58232c1596170b044585a2c3e5615eb0fcd8592c1036172b04d193c8c2bc6169d0f319bfc4ec62174d0ecc85574107a08e7041d82c1c3b716ef3b97992bcc536256f38fa585b2c2e16098b0fcd85b6cc5654af3bbb98213ae5e7164916268268cbf0a0be304949d3cc3f354cf384429a3cae9e7170b0fa587fac15921e63056887d32d1e77e73042785844eee60ced058e828742dbe1ddf0661945c2eee70c010f24995cc2dbe55732d9193f8c8dca49c3041d8312414921dbb0b338239cffd256192b2a555ce19867972b2b9c7f348446763cbcb9daa8cc2c55973869987fac1036170b044587e6c11b65e70bf39d41cc2dbe58731dba87d6c11b616db0b858222c1316))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f030bc699d4c53ed7c67860094ec43c916c6784dd856ec3b760bbb0eed85f6c10760a3b0bbd8589c2dce15970f6382c9c18ae0b07067383434b9f6403aabd3c30043c920b3321188d14cedc20c3d041d85d7416ba1fdb04e3829cc764e09bb0add8776c2fb6177b0b1387bec164e0c570b14834348076165127938b8d2bd4f0c010f2482ccccff671272713908c468a676e1041d87f6c138e09e71d93826ec2b761ddb0bed85dec3bf616270f7d82c9c18ae0d0d2b93900ec187a0c510bae82d743f1a1629053993c9e2c4215e50fd455c9e3c921e3d049e82ccc15ba1f9d042e829cc2c52161504348574413d20af10b04829b45d127d491e188258c2e160afd0b4d97b1ae24f0cbf192d8a6c4d036328d0ba58c6b4b7054e27ace39709c4eee15db0fed8776c107616c7069385d9c10ae08fb0f1382e5c80755c2786008792418a217c105e09371ce04e0c3d0bae82d74c04e1628b813c5d9c48521f66b013c2cccd78e1ddb0b138565c1a1a0a730fc6857943e4e1fa9051d857ead78f0b330b7d8349cfdf61fa90493857941476179705395371e2ef60cfb0eed828ec1a4e092716285671e3c920add0fce82174dd8e15d10b14997ec11f55ec78b7e821f2dd8f56c713bb95a54e18d56c786008792418a217c10518826ec2b761ddb0bed85dec3bf616270593858a41a1a084d050a87c8c13d22a43053687b8c18c624eeb863c79244eee15db05ed87f6c3bb617db041d826ec2df616c7069382fec11f60c870f1399b8c2c5217b9050a9f08c13d20c63057889222ea8f168b0f7e88472ca8f0d152f23879843ac26147232382004848e1580b0a3c20043d026cc3301d5791e100256470f409b30cf1b55647868a9691c8c8f0c0b04e69a1cab48f5f7b3b5d5a91e1a2a1f9514d8887d4f30d62478ae69a4ca848f0b0b064587a2c2e160a8b04c587e6c19b61d9b04e69722ab08f1ddb0ae35a11e2e16088b0f258232ca03560478f24834cc2bb60bdb0eed85f6c137617470b5d878c417a20991043482ba47f6a16d50b4e82594516a0cb2aec3c5f0c134a1e32a6c3c33545802605305185961e10c2160ca2c3ca6c4e96579878f669bc0ab30f1ecd337e5a61e2f6a1e0306265c61eb10e49e0a8c3c2694cdc96187a5438576c3fb6163b0eed820ec3c7617c706938789c2bce2b1d068692782950f0c010eb182d04764e09d104dd876ec3bb6083b0ac38285c104e0c051c8e8558ab10f0b271a50858f2910f0c01049e82ccc122271073b70829cc10761f9d0fed82c1c13ce0b411d93827443c7209bb0add8776c2fb608870ac38589c164e69070bdc85fe414aa15b93b7a8db92b20f0bb12c035a41e3ca20ba31fae5c41e2c2a0c01049e82444edc2083b0fed8279c16823b2704e8878e4137615bb0eed85f6c110e15870f4385fe4140a17b904b19f0f43ca20afd04aa8768c3cb20cf8ac03cd2a4e00d68078b54826741965700785198324c3e2646e11b945ffee2d36099b0b8582a2c3c960ccb1d9459fee5eca1e6ea3fdc573481657bfba68589ddcd7f71e490b1e8e4a42ece0ce70eed828ec2ef60bbb26fdc58c43c621ed116b8597ee10766a12a2fdc79242bb61fdb0eed820ec1a4e08fb0f13858a4fdf7085d06868b8d2ddf708010b2482a842de208b905648c7d42c555afb85a089a0413754afb8fed82c1c13ce6e711e609594c2b715cfb849e8314412b221511ef2553ee139a0a750efa513ee9a162776bc7dc200412f216c10b3c523ee16160c8b0b8582a2c3c960ccb280d57dee10021649068a87e5476ea1f5b066d85b6c2e160a8b04c58792c191616cb1d7850dee1a2a15d33cad878b492f61f37050785cbc2fbe08ff057f9d9ec129d497b868a959ec10461eb7058785abc2c7e17ff0ba79d9ee194a6ebaab3ddcbc4b4f6447b0ad79c36ab4f708010f1e834cc13aa15d5051f834fc2bea08eb057585c2c2d161f5b05ad8d66288f708012ddd876dc111e7cf50fa78256c2eb634a90b858262c176215b1058587d2c2e9621c1345d85602b7771e3d06999af6cf37675bb051185adc1a1e087f0ae69a48c80a575bb868a9b56c2fee0937375d5e6ee1a2a66bb13bb87f6c10760b97275d82edc191e0bff375dc2414ed754ebb960095ceaed770801395d85922cd7708010b2485d5c2cee1eaf1f3a9caee91760a33315dc256c2eb634a90b858262c176215b1058587d2c2e96158105649a2ee536228f4a45dc20042c921f13064991b8457e22f891b948bac465e22e88ab9dc78f41a6615db0fed9342c3bb6083b0b638349c3f4e1767042b823ec3c4e0b97044e900ec2d3a663b06118288c2d6e0d0f04e69a48c2dc61f9b062d85c2c15160b0b0fa58352ca525663b868a980ec172a1695221d828cc5172095b0bad82b8c2e16098b3af182c2c3e96174b2cc894a4a88770d330f89832cc3eb6170b0475827348025603ba46d94b6a80771e490599830f42eba0b5d0686858a414e62e350af2887442f696bdb84678263c169e277736ad8576c3fb6164f0eed820ece4960d270fd385d9c11f61e2705cb8227458023e753f6d9556c3b1d7edb855287924c5b6169d042e87e742c525d3904b28d2d43eb6170b04ad94b6e139a6fcab16dc7924187a175d0686858a4139a6489171a830d417e944dbbb8985622f1b748db061982734ecc548db84e690bc2e1b717190b9785abc3b5e1e8f38599d56c4eed4f5b84e69d78aeeb70d3322ad828cc11260cb319828336c2db6170b05458262c3c960c8b0b659c64adab715cd3af19a4caeab757d30fed5556e139a570333d15156efcb60d14bcadc33b43fda45b10ba78233c129e098f25915056e1222179ebf2dc256c2eb62a7b0b858262c3bd20b0b0ba59f782f4b709110b175696e1a663e9f12b7834cc12b6155b0ead85c2c11160a8b0fa58276c3ad629b1222dc32ccf0b71649068a8224c16ca16a30fb985674bf31405b860094c6c12795f9b8f66824dadf370d1514a98224c16ca0a3304ad8556c3ab6170b044582a2c3e966ce0b1cdc20043c7a1fff0b49828cc12b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9eb1a7d820c3edd434faa279b93c3ede5e4f0b6685f3414fe1e631b20820043f360c5b0b8582a2c16160ceb05fa953ec4ee95e4fb8ab9348adc9f4afb041d9e93c14fe15cd04d19693af49f17cd3b705693e1a2a624f0fca9014ae49f0bf52a7d881c2c49f080105f18d6a443ca1f9b0f1a829d455a1544f93bb8576c3fb6163b0eed820ec3c767b97064b82e5c2bce0b7f1e6083074be454f8f868a834ccfb1e08b30b5b8343c120a7f36b5c7c59e4f1f60c58b9c7c2214a71f171d0b089863cfaa57d8f8fff9023c3cbe3e7534c75d63e8dc22eb0aac7c2d4ce801658f8600824f42ab2095928255a63e1a2a1fff3c9b9463e164a1f1eb0c7c30043c927c9524e199c94a1ba0c490b14820243ed20b41062893a4ad51f083b2547c7f6ce51f0b0704f39423ac51f7c95277299c9414920c49041d876ec7225548f8f2487794e7c217a90b265623e861616d4b447c79242c3208190b145423e2b7256530edc5023e16327b0f0b6685f34ebc669330bfb87e7cf025470fba299b4caf61f7d0f2c9b9891c2fee1f9f318754c3e14c260b6b187cf9d4e3ad430fa53b834cafa1f0d150586933dc3c4a09950eca93d6cb21e0b250bbb5643ef152490eb487dc2dc1279490fb2d59043c191e08df38eb5043e1a2a780f066a8582c12164bc90600879241666640f053982e5c10761fdb3e0782a442d224d86be07d503c2c2227772607c3454194a098eaa07d22dc956d640f868a82c942e3d780f8f2483454166651f7064e82a74116e0a0f0f978597c3fbe0bc9061e85d9c11ce0ce70eed820ec147615db055d855ec17765df706528253abbef68a30442858c4764e09cd05e8855bc52425cf73dd89a72c143a1e7ea8fbc3454a5ee5ef705928575abdef0d1505928787c2c227af70b3b85f3cfe6d7af7a5a182874139a0c1f3b6194f22a5ef7cf7043b85e3cfe6d7cf7865283452b9ef0c010ad08fa4299ef4f5b227b9a3dc19ee78f6a27bc5f5cf1ef0d1504829e4dad1ef0d1504829d6dae1ef1e49049e82ccc3ca21e31259b826ec2b761dbb05dd8776c2fb6083b051d85dec3bf608870ac38589c2dce093b0fdd87bec3d0e0947059382c1c198e0d0d33db909dc3f3a085d05ce96d0c3f720a730b1487854c4ee16591e689a14c3ef20afd04aa8263457a14a77858585c2c12b6256eb13bdf19cef6d42778f2482ccc3ca267b70fce82174173a5b430539858a42c2a15d104f49dedc66a2165904aa85e24154a0cf90fb889c72ef6f66e715ee82272cf6f0c010f2482ccc3f1a0c3d062682e8c14e61f5d0b1487b943f5216210556924daeb6f65b70b2f9e4dacb6f164906999e4dc3b4a17a50fbb85f3c133e1d5f046f93adcd56e16110bc753adecd6e0cd52b5bd2adc580166b7b55b85e3ca3ae1ea525a15aadecdae0d14a55bc79242b2e1f971e728776c3c7609bb057d937ea996f15970fcb8f3943bb61e3b04dd879ec15f660d2a45bc26bceb1570b78aac8e9ec3b7160b78b089b4da816f17a1059c5fcde139a53c8af9bda28cb2316f378442826942daa20f728c359cde3c7a0d330551855e43bfa2b38a59bc78c445ca6bfaa99bc5d9c19ce1ddb051d82eec89cd6d378bf090dea9a6f0d153c9b822fc18167296a29bd65843b717937a2eb83452b26f75e30ae6824da926f16510f18826ec2b761ddb0bed8589c3d8e0b2706869375aac6f0c010f2482cccbfae7c670eed826ec3c8e17470bb3878c4187a16e90b1487dec11f617db041d8559c3fb60cdd246e82d04156616d50ed0856846d8673e0afebc30043c921631214b826ec2b761dbb0eed85f6c107615db0bbd87eec2af60b410b14833c410121f88a6ebc24f410ba165134c38b8d28baf0c0b301d5e75e1a660a332dc187c4c555171d784e69a2a2a3af0d150bc79f74c143a170b06058317c2d3675612dc159b5e18161e3d04e69dd5cf1ae170b058585a6ce9ae087d3ff18aca415d675471ad45d35e3c7a0d3d063a978cc3be978d78400823ac3f360bf50efa953ec3bc62b29069a825341a9a44130ac05dd5e3c7a17610f308758451620b0b0f858322cdab6170b044582a2c12d61f9b04ad9ed842c961eeb16d682f8c14666ff1048687bf4882571578400878f4b4ae1f190f3b82f3c2e5e16af0ad7876bc1a2a0c0b04428d03ab4af1e3d202b826f42b7a16b70687832f43d7e0d1506059d10c402a1f9b062d85c2c15160b0b0b2d8352c3ab628b116f2830ca80af4f970edb9d78c139a1636a7cbc78f4e32e0bbd04479965c2b7d7b978400923ecbb2e15810ef8859d410da0b1b342385c6abb2f0bb1069a87cb4dc463f290b0d5965e10021649068a8302cf9ea2d89315d5c65e1a2a15d332a385b7c3bee179f055f826fc3b7e162f05fb87b7c18160885314b92a5e117e72978f669de44df9562978f169bc5a852f1e490b18826ec17761ddb051d85dec3bf609670acb8331c19ce0c3d204b858a491ba3e14a04bc79243dd20ce91a2a5bc5ebd4e0a6136738227418021e49049e82ccc91ce0add0fce82174982e1d8106288f3943c620a7304dd856ec3b761ddb0bed820ec5486177b0efd8589c2dce0b270583858a41a1a1e153e0b879bc2ba209e90536893bc18c609630f7182bf43e461db504265f05edf3609ef0552973ea982f0801060087924166666e70eed826ec120e16310f1885634e3ce162922fd87dec11f60afb05a08ec9c2fb6083b0f1d834842b421da105d0879bc174e0aa70fcb8b874145a0a730ac09be6c11da0cc104f785b4ce0c22f01055c5c79e18021ed10ae882d043cde1e6336a19be6cc08e0aa504f759b9e18021e4905998576c2ef61dfb0acb9f19c168216290539858246d416ce78fd38219c3bb6083b0edd9139e2c621e312c73c31442ca27c66a473c200418021e49059985eb4af4e1e6f170e8798cdf3609ef05529b19c2c621e31062885944f8ce1ddb048385b1c1a4e1767042b830f42eba0b5d0b1487dec19f60afb0bed828ec3c7616bb049387e5c17a20d0d0539834843b4216e50ac082ae44e2a0bb105608bc042f6a) (ReplayFast.packedGroup 6 0x517f851e87e7475a9417f8ff6857b4197d5e7f8be694542dcff1e3d0b15878ac2e160a8b0b4d8316c402a087cb53fc3004127a1d810b108283414860cf4be3fc34cc16ba0cb3041e85a8c112633a2b23fc7f34b0fe1ea53a57561fe3c926fbf041d823ec11ce0b971600828f4ae167e82b7dfc7f6c104e09e73f77989acfd0547bfb11f83454a77e63bf042a87d94660953bf9ba4834cac77f1649068a834cc162a081505649dacc196555bf866a922fc580145bf85f18328c2d4649ccb4dfdc9ac1a2949bf8f4e88b42e37f781f1f04546fe3eaa6422b0dfc7f6cafa669debf5fd7e7c3fe61f55066a8b0041a16160b04858565c172e1f970eed820ec3c761e7b0fed82beca17e16cd3d9f9b4fcc97d54bf8f549d1c2c97f277728459e2fec95e58bfa55b87b34117d48bfa55b87b3414fd50bfb79f82ebc2e7e64af21d7856fade7f673f0f57878fcc95e436eb39fc3454120a6b3ebd9fc3004c67e093cb59fc3004127a5e3f2e9f98cfe2faa1fd532579887aba7f753f369fd92bc9a7f7a5b3ac55d4fe4eee693f0f84992bcec7e1fcd290d5a4fea27e64af3f1f8293aa27f0d15065293daa827f1d830ab15f8fe3f9a508aaf1fc5f3c133e64af25b75d8fe1a2a162f052795e34b216091f04f7824948435723fa42896d7aa47f1dcd23c5588fe10021649068a878f4112a1e9537ef8560419a21df905ec85a8410fa0ccd0b3482b241a520b910f4682ff474896fdf8400859243c7a1fff0ec88e9143f321dc1043e87a341a5217e90b34829a4199a15830efc5b77ed5265022a6efc268c3cf175df84b582dac2e16168b0b4d8296ca14569df8f248576c6c3a24e90eed833a4b7197edf8f3187dbabdbf40e906595bb7e2f9e0b9f230587e7aadbf4b910f1e59b7e2c920d150699821543fca0ac9065985674d1b962df85c89237c2d517cdf868a85f9410aa1f653c915d37e2e96098b0bad830ccfcbe0a32ac6fc58bc3b9a092ea46fc592412921729059487ca43d62673712648e9129ebf764b0ef15dd7e1a2a0ca52f2f87a228ebf083b0fed9b57ab6bf08c7047388b84147a1e49059990acc72220bf31c755b57e98164bb2a6afdfbbcc4d5755f868a8302ca5d66fcaa2afc30043fb60b0704138279c8cc60b413f779961c13717e5f85a99de02bcbf1e4b0ba5991842e16098b0bad9730a8cbf16490f1e876242b1215b10b7882b243e96170b04ad8faa41866087d06418bac2a8bf0b990b225917e1a2a0d330bb285644d00d685f8600824f42faa1fd5040687b7a80bf0b050b375fe7e4a5a16b8afcfc3004127a64af398f87a64133216770be787abc175e162f0fe69f67c981e1f09202d5f67e2e720801068a9e96c110a0c0b38f49414410760b0715fa829543d4a0aa504c78573c3d9e706132778fa7c159e449f05ca87c54eeb645ef0f9085c84f9de7c9f05198aa3c18657c9f84ad85d6c2e16098b043585d2c85de5468a24fc79241a660b332d2d824bc99165d510bfc87fe414e615d10af9832cc147a08930bb3828cc3bb642f10bbd9188c2c51731f8b249e87c11921ef706878223c3bee1fcd228f821dc3c226deaa28fc7c24d986491f0f129d2ba923f088504889d2bce3d2083b0fed82c1c104e09e738309fbbc3b326bef0b065e87e1802093d24d79b07c2faa1fd5310fd148c3dbe088504888d8d2d83f60ef0f1282d54bdde1fcd240f5107e2f6279b8bc0fc34542d460b65351c5207e1222701f8600824f4e3d2083b0fed82c1c104e09e73f7795fbe3c1a160d35f7878842e067c0ab5f7c3004b3de1eb9043082d02c7df79870f669de443f364a39051985c2cab1d55ef980185d4cb30545ef840083304539959ef849e9fbbc3c1a160d0f5c856d483df1e43057e5fbbecd72093caf77c3454173e1ebf06059e3bc1a2a1ea505528293c123e09ef32779cdbcc5df09052d2d50bbe3b0a1e88be77c5a6c3d36170b04458c3bc18d65468b277c34543c0a6f9abc77c29843d4a0aa50527827bc8ab64760b077c3454a75e090527b757dbe19163461218753dbe2ba64d6ebbb7c5a6c1336170b05458792c2c560ccb22c352dbe875e0b9eb9b7c79bc117e17052e6750dbe875e1ebebeb7c7b3410fd5d6f84d185d94ffe14d6f868a90ebc173e1ebf06058b8742e72088533d7936bc9f5e505116c0820ec3fb608672418879bccff63fb10400830041a2a0b330f169ca5c117e5337387b92cdcf7f6085d051e831443f3a5b4305a0829cc5d220d2105ae825942b0223b5065f823043bd209f10f4453ebe14c2277723d799feacf5f17cd254b51ebe3fb6083b21598e4442c2a36eab9d7dca5c2c9d53afbad79f6bc875f1fcd3a575f6be1a2a0ca50442936bead260a4ebad7d16bc3f9a08852951516be1a2a738f052783494123d49af8f1e834cc3fc608130f9985cfc2b7e1fcd3a57834543c4a0b55048298abc14c25dcb053f87b3413465d30b157c345418160bd32ae79156c154a1feeba57c221412225bb2b257c78f41a661fff057a93e3c2fc61fe304098304c3e661db70bdb8223c151e0baf066f85cfc15fe17ff055e857fc16320885319754cbe2f9a724ab197d74bc1a2a0b25054f574be10023e75381787fcc3eaa2c010acb82e5c3bb6083b0519879ec3fb6095b05ad85c2c2d160b0b058d82bacc85e7c2f251787d3c695209cd3927528bed1464deb2bc685b3456a20b7ebe17c2f74cb2e1f4f3451932dce39e0a7eb217c29845b121f4f28e782dfc143a578cb817c3454999e0c0b05198256c3ab60b5b0b8582a2c2d160b0b058d8316c15d665cf376798f3c5b1255ceb1e7c2004139a54fb05fa856042b8234a92ae7c7a943e9d65cfb2cb87d3c143a0b7f28e78273456a171cf8ae69284aa39f080104e6821d43dea4f4904365bb3ecd9e0a6116c49408c3e9d66cf8400827346ce254fb05fa87dbc2b021e35053f85f3489f65ccf8be69342cd1d54ccf868a85ce4134a538f0fa790d3c14c228b10f309793c16161f0b0b6685f342e16088b053f87e6c14560c6b31a782be4187209a305f1832544d9a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87a104dd8776c2ef61dfb0ac38285cf8ce16290ab1827a58902175d0b4f85dfc2bda63eec3d0c30043c920d150b18878c4f8ce1ed105d0827443bb61629047785cec188e1f7b0f0285d442fb6655905d38207c2eda6f9b0af685dfb1b430c0178d0858c4a3d27c6705d0876843bb6080d0bdd8201c120e0c47065a85dc4157289a18ba287d63e3431e490eb1826ec2b761ddb0bed85dec3bf61587050b9f19c3f760a4704d3858a42ac609e9624094c2c2d3e175d0bb885dfcfd061745192d82fc4bcbe081f14d89ee0b95430c010f24876051942cca10b5a83144101a1e3104dd8776c2ef615c70ed3858a4afb20cf4e650f92842cfd8ca186008350c3c1a0c210f10956c3c9430d150482b12862fda7296c250c30043c9217c70fe38209c3bb617db041d85dec134e0a670edd8239c2c5216310f189f19c2dd20c21062887f043fba1dad04ae73c8618021e490b64a4c842f8e08270eed820ec1576177b0ed38259c3b7608e71149858c43c620bd105d082ea42edaf900c990c30041a2afc2105a0ac8856a4216310f18827442ca208ef0b3f87b343c0a5a2ada90c3454137615bb05dd8776c2fb60a3b0ac38769c12ce0a170f638269c19ce169f5b1094c2dcd02179d0b3f85ac416e21fdd040fa6b042eda177f0af682fc4e9be5a5b05ca87a236c4317ed4310821743fba9ac10bb6833730c430c010eb1859fc3f6a080d05d082dd42ac6177f62409661b64430c0106a185834174208610b188ef242b71fc21860085d043f221e3104dd856ec3b761ddb0bed820ec2c4e1da70f7d8291c160e169f441085fb590420d437410c78343c421db8e410dd37da0418821842e85ad41a1a2bb4e810c20041a2a167f6be087ea42e8a1edd040f82db4bede17b12d2d85dfc2b020b950ef887a23af830d150eb898bbc103da7c18400859243c920d1516c08b0d410760b070b238271c178e08270ad385e9c2d2eee41060583295c28217ed756085b243c5254717340afb042e821f910f1882eec14760ce7051e858f42aba17a90b6a85d1417ca081f2fb785a4c2b020a3304ad9156c2e161721059087d2c2b9629b123786fb0618020b417b60858c43c620ba10b289c2e3ed8309bb05dd8776c147609670673828f42c7a085d0fda8203535830b75066e7ab06180216490f24a1d0551820b417260826ec17761ddb051d85dec19ce1629051e821a42eba177f192d85a7c53620ac93a6f82fc45969e4c18600858c43c627c6705d08776c101a17673a3587ed35183ef416460c7924137615bb05dd8776c2fb60a3b0bbd8299c19ce1629051e858f42ebad880f7a0c30041a2a1e31062887f041042167f0fa282414eabe639b040f61d061802530b0b3fbb5042c621e3145a0826d537018b4186008792416827c670ed087b4413a21ddb055c858a46bda173b0ebc85d43da830c010f248758c137615bb05dd8776c2fb60a3b0bbd8561c142e0a670673858a42ac60a3d0b1e85d742dd21ee90bbfb620570825986f0a0c30041a861e0d0b06856e43b7208610f1082d03dc831e25052ab61059302b2417c20b99043dda177ef320c30043c920b6d0bb682dd42eba0b410b1487b342ef6167f0eed831447ae1b2418f2483454154a169f040f8302cc9de08ef2118828f5f0823e7575c0826ec3bb6177b0bd8b36042c520be90bae9dd7c17e2177efc20c78a59b01b841e24082d03b0831e49068aa0e042ef61f7b0eed85f6c13760c670bb385aec2c621e31051e858f42dd2c80105d48350c18160aa50b4f8207d2f02090575c065e061802f3810af685dfc2eda0b750bfa82d0537031fc10ed67ae06c9de5a5b04778ec9c2cfdf38184ae87bb42b1a3b270bbf8203416ea0bd0c1c0efc043bb61587050ba9a043c52c98166c0c59241a2a0aa50b4f8207c181617ed3a6f85ec42d260a3304ad85c2c3e9629b119f782b2393030d1506a187834186a0aa50605996442fda169f040f85a6c2b3617b10b4985c2c2d16161b04ad8286c3e5a1fd30ba9830b3cd03179d33b869a0618021e490eb1858a42ac6f0810add82eec2fb60a3b05338339c147a163d0bae85ba42efed88105a0b1205b901bc818af69661bb9031eed068a9761c154a169f040f85d4c1816641b0b4987f4c82c26590e240c34543c0a08ef0f1c82813b1030c010ec0833d5510326e5040685ad412b9f0818600879242c621e313e3385ba43da20c2105b69ea2b7e0309bb0bb38e6033e031ea50f248345580021ff30eaa833559402e601052485ac53c02391304dd856ec17765cd30eed85f6c1476177b04b38299c19ce590b380c85a7c103e177f059285a4c2dda17530fe98256c2ab6170b044587d2c2f56176b0f0dae4042d9215a97c80c33743fb9b9018b24879241a2a1e3d0b1493bfc10d20ce90ba082b243fba1d650b4e825742c8a08ad058682ff411699e018f248576c3fb61ddb041d826ec11f616312a5f878c3cc031e490f3d855ec3bb6083b0edd858c43c625cf70fb48ea5394030d150624879ec12f6157b0ebd8776c2fb6083b051d8576c2ef61f3b0523876ec184e672b1149858c43c62167f04778781590020d4368008207c168a174532ac8256414e21750e400c30043c1a160d06109a8aba0037987042d8222c13b671bee000dfffc110a45f0bfffdd7fca7fe0a493eff82924110a1e491c89951c417761629051d833a49b4153ff8abd98ffe1076088516c05f7fe2ef61ddb04dd82214722575ff8aed89184c59565ff849e8576c2c7675e90eed878ec2f8e15e723c1878342c1a0ab5052182bf29dff0c010f248576c2ef65342a37fc26ec3b761ddb041d8576c2ef6157b2c8c9086a85ff1fff0f528353ab9ff0b050ab75b3fe2d4649bea67fc766496fd74ff848382c1c2e0e1ddb041d828ec2bb6177b0473875ec18920a490ef693dfce032421aa7bfc792416661fff064e82a743efe0abf0fe687f7296ff34d1229b5cdfe127a1d63209f58dfe2d9a4d7f066a8b004139a58bea6bfc2734110a1ecd045f965fcb839797fa8df97072b2ff0b33282894cdcd7f6) (ReplayFast.packedGroup 6 0x3b2cfc98c3454164a091eec98c79243e4609a3045f9e93c10761fdb25478ec9c137615bb0eed85f6c2ef61627052b82c9c1a1a54e30628859442c525637050a96d0c56859631868a8350c19861f435ae882c74123a0a1d2445877dc2c6e15bf0f5f82e7c197e090532c885a6c3d36099b0ecd85c2c11160a8b04c587cac3f361edb040d8332c16561eeb066d87a2dc7a216cd067187d8c10021e49068a834cc166616115de88e5d43bb6177b0acb87b34117e090d299b832cc2ce61f650f89829cc3ee6169d04ce830f4eb06155d0fae82b44159a162904ba97f0c926dbbd18f3782ee4951e42312e18976c4107609651599911c47cb65c70f1e8c34cc2c22cdd10f3792a3c10767a4f045fbb746134669bf0659737461a661e631fc48578b6ba316115f6885b350ba21e9f0fafb9b430ba3b9d15528856fb73a30801068a878f5cda209d50aea8775417aa1fd70b7b828fc12021f010b6f91c2c120add50df68c3004b6be61bf041d855ec3c0e0b0725479a72c1492f1910adc79b4725a20d15552887afc3cde090532c885a6c2e161f9b70c8822fc2f9a4b373b3891bf325a30af92547820ec190e0b87047382e5c2f72aa51068a877dc2c6e1ebf05cf82415a72265910b4d87a6c13361d9b0b858222c1516098b0ec587f2c3e56096b0fcd87b6c2b160b2b066d87a2c177208010b24834541a660b3339b78268c2bc60c633e11832cc3c5216730fb282b2414e678fb35c7858542b020ce10f929f1fc3ff208d12630832fc11b209750f5078d46f03e0cb2d1a8c5a8cd71dc35186008792411620a49063b775461a2a6c0b04ef87a54f015cd51daa88755c18eeaa50daa8c34641a2215d7060087924e95e08b1055885e043d921d7705248ffb43cf6097b0ebd8776c2fb60a3b0b7387cec148e0c273f77976643c1a9961150a7b9462dce09e70af38776c10761e3b04dd823ec2c762292d328c2c64735e73b2c328e6944149261935bc898a4b34a31e7b6828875eb54a30b1921d77294617e23b1cc528d91fcfd7df251858587a2c2e16098b04ad8766cb705c25184df8773418fdfc51fd48aaa443f9a167f0b66876fc19861ded34997d14618021e7b0ebd8776c147615db0b838309c2b72e2e12629761461802093d0bea87f543fbe093f0aef948fc3dbdd0518eed828ec2dce17075dc8701462bb6163b0eed878ec120e15e75dc87be463e266683060a73e463c921fe9050c858a36f2367355dc88241c2e0e1ddb051d8576c3af66918ddc8c24f4edea67610edc7ae4612d60b6b0b8585a2c3eb60a5b214574e463e960ccb0b6585c2c1516098b0fcd8266c2db6659121457b64610e2545ed6c8c30043b0269c304b8831c4d4fe584729b87964618021e0d0b06858848cd1f99186008289ca4961e3b051087c1c3b71c991868a9d77c10a9f1919620902db63231e3d06998588c1219e1918f319048b43231ea504429408b032308790ba87fa46127a0b33049182c8c18e649e106939f2cc2e4df691849e82ccc12460b2304df87734e30dc6918b5b876dcebc5fa918be6aaa43752317cd2cbf76a461a2a0d33044a9116b5523093d059985f8c2c261e1304898344c2f660bb70647876bc11be0b3f05ff859f42afa16b30ad9a52443b7e0cc36a48c77b4c95d94918f2482bd53e0208cf6cb082bc545c2e7110be38209c3bb6083b055d85dec3b7608e74048a12842c520cd5168e6024618021e490b64bdc442b425cf70418833541752163cfb88cea5410621e310b8282f43ce231e496708bf4442d92cb1104428b6041076167b0f046ac462fda755ee588c30043b02088516c0951c410761fdb04e38569dcd02bec0fe88c79256a221f690674828f419ce0a3b05dd822142c61b5118600879242c52177b0fbd823ec3bb617db041d85cec13760c670bb3829ec3fb60a3d0b1eb78443b021fa10ad0973dc101a08310f82a6583bc230c01048482d043cdaa880e708c79241a2a1ff30f2a875543eaa0cd50652b90443bb609bb0b6387a9c2ece16310f18973dc3ed2a2110b1487dec2fb60a7b0f046884618021e4905d487e442ca21ea90fee82d05cd020bdb0fda85f6c101a0a7b0f3682423c8231e490aed831ec2ef6160704438561c2c4e1da7050bb4f842c521e090600834543ac61d810fd085684b9ee15bb0b4f834242fb6156d0fdd87bec3d0e0b2704d38205c3dba0d0d0ab1b12047b2608ef0fdc85f943cc6b3e10b3f94c2c2ca2381d25f06cf863d9a7322e9f0c20042c921e49043485b243ed20ce90b18856ec3b760bbb0bed820ec1476093b0fdd87a1c148e0b2704d38299c102e0b07067387f753dc20d210b0485dfc2d3e15ed18019d37c12b6170b058587d2c2b0229b1056487ac43d119ee1860082d05c5c20b090eb1855b42fea0d0d6d7094c2c18a2084d0fd1995642cb23790ed70c30043ac6095d0bd1876b4e1a60a210bdc82ae4c8a60b38f170fa0841801a2e18600879241a86df610eaa87d5419aa94e10b6487da5094216315910a3284b5f594e1e47085f1c104e1ddb041d8576c1576177b0edd88a4c67c5a8e1ae7b82f4391c30c015910a3284168215db4f0088bb43bb6080704838311d13421db8efb0c30043c92b3610b64bcd842c1a1fa143b08776c137617670b1e82ea516c18761863d8ea5412121e6d051e8339c14760bbb45b0c22143c61f361b1ff8209b66c393610442a128326c30c010f24878342c1a1fa15ab08776c2ece0a3d0674879b42c5209091a1487deb6ac30c010f248576c2ef615c705a0858a591820c211ac876586110ae960ccb0c56342ea1e9618f248345588c215db05ed87f6c3bb617db041d826ec188e16c70be387a9c2ece1dc705d3823ec5b0216310f1887fcc3aaa1f550b4f9cbc5c4c20ba90fc8859443d52167f0ad685d14120a1fb5040f85fb43c1a0d432d2d789863c920d151599858a411de1ed10b748781416da1fdd0bbf833d42bda080d0b06856341a8663ef0b3f7118618021e49068a8758d4f821ff30f2a875543eaa0ca56790a128595420b415910a36842cfe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd190ae9834541816b10906a187a94e3960a490624822141802093d7cc8a47c43c1a160d0eed832d43f42090729b8856e43b721e4332c7763263c920b330f849f3dd3c920a290ed2831942cca0b5f066f827241366f3490ff987d5419aa0ad50685ac4241a86692b041d876eca3d21631202e83145cbe21ddb04038241c2f8e1db90f06832d4156ac9f10fac7cd261a2a0d335ca48302d621265910b4d8266c2e160a8b05d5825ac12b60ccb066d8a6c416320885737885fb4154a0a1f0b7785a4cbdbe1fd2dca4c5f0c134a65ff0442bd9242f8e0c2705138776c14761e3b0b7387a5c3e0e4324c0a4c78342c1a0ab5237a779261a868a50cf24eb92411aa57cad724e3924f31675cac724c3354af95f6498600a47c43c1a160d0eed85ad4120e4d8b05a07e926127a0b330fff8208c12460d23059185c8c10e60c730f5b82c3c2d5e1d5f0b1f85ffc14fa097d0f59876cc13fe3e75058cbfc242e9e91897ac4b6125889217c368c4711261a2a0c0b0652822151091d849868a87fcc19aa0d0b0652a2126180253370f16aa0242fda5e5f56388b8745362fc7159c4820ec3fb60aa70bd38225c145ac78905a085ad418a2084d1ce4901738f13080106908560411821e890578a2e243afe0bf1064f62e2616ea1ed30bb66ce263c920d150edd823eca3d2405d0b188594418a21629043485ba46b8289090bb288ed3eb130d4368c483354cb22169b04cd9a4ac2e160a8b041d87cac19b61dbb202e858c42ca20c5112ba9f19ba31308852c95646263c4a0b550faa8295412aae08971448350c18022d81299b820ec2c7a1fdb050382c1c138e0bc7041382175a1121e0d0b0682d05c982158d0430856ec2fb61e87047cb4a26154a1f590f5c78a2618021e49068a8b604a66e083b0b1e828f43fb609c705e38209c10bad08905a0b930413761ddb0bbd8561cf8ce1629060285d742ede1d7f0f768302cc9de0aa50bf77422791820c51202e78226173af690d044c776c147615db3e457fc262ba60d15060587a95fd22b909044299cac18920a491c89876ec1076692b064f8350c164a1e490f5282214a66eb90933959a72c14925ccb1c8985ac484361d7f04dd856ece236325b3ceb8776c2fb6155b0bbd8299cf596088b276185b242f56176b0f0d85fbc2d26b900dc84c576cf8d20c4905249d7fc19aa9e00c484c7f7415aa17dcd884e38243b4a1dd7067b85f3c133effb1368582b54bdd6083b0fed8209c13ce6edec704e18242bee1d9f0488b6144d0be0ad51d1a97bab0c130d15490487894194a0b250f92a282354130d11043b728261a221f8ec504f4824981e0d19202d74826143ecd50c904ef0243b6e0a8f05d78337d10e2ffb0de04c79241666d2f10632829942cca1e6505eb823dc15ee1fcf05af827243b9209b305d982c647cea415b0442bc023501317ed2f2f8b875f0e1f009b8e5a87c43eaa4bb3041d87aec3b761d670473901742c620c5172f88776c2f760907062385f1c122edbf105ce832d43fba080d30c3a6b0417a1dbf1eef887e3c14920c4906788e44cb9ee690f0b1d8294c3c765b1505a28579ccb1e7eef1e26777c63e1217ed2f2f8b87558e229b17e38b1bc42dde690f64f8797c6180215db0b73a47c416827eef0513876843c761f070adc727c62f760c47048b85dc414a61744c8f8c576c2dce460ad0f8f9bc43d4a0aa50fc78287c2dde17ed3a6f85a4c2f625f6f5638828cc5362c6f11a5479bc6f7263ae125d971bc610020d150b4985ec414661e890ab28556c2e42088b0ac085eaddb21d2f19f3ab73c42eae0977058c9fafc2fda405b04c7773c618021e4906998244590e209310458832c43cae170f0620857241632af71063b821243cf6157b0eed820ec2b2e22e1160085a75bf62421b388d8303cf3ae095b0b8587d6c19660d150fb28d2d35ee317ed0442ab1c4536297711600b6dc32ee3159705cb8776c107617c704f39fbbdcce1db71c6b885b9c3dce09e70eed85f6c107609bb048385f1c2d761dc71170b7ec42c621e31060782f442b1a92713b7a9ea2b1ae3093d3f77b99c42f8e1fc704138289c3bb617db041d878ec1576096704a382c9c3b7608c7047388b85bf621f070b18878c4a3d20a3d0fce82e34181e0bd10ac69237524e276f50b6a876e415fa15592a47799c6127a1e0d0b0682ad415fa1d750f218303d24e215b90583820ec3b7622e10ac6878c324e30aa50bbb875dc17e217b13baf7f1c6100216492c838762441121588d638c7d2c1996170b054587e6c12b6099b0619828cc1926249f3ac77e1c610020d1529c19ddbcb20ef0710ac0721c6163275cac438c2c64e035f071a32f82fa43bd229b1377d87d2c5d12170b1e187fec714a208d52ee577ec6166608e705cb945fc45c1cfb18b058242ceb15f7b1858e858bb6f63e7b1058e82874197de7b18527820743c9dc7b18b6693dab0f630855041285d944599dbb1ae058587b37630af551d87aec63d4a369ad5d8c2ccc2bb61fdb0eed820ec2e8e0b97160088b4b47631fff6ed885abc2c7e408f04ff776c75b6209cd5d58a1ac35b6308010f1e834cc3ffeceb1065987d6c2e161f9b325785c643e320899064c82a6416ae0a77041785cbc115e1ebd70d88ab543c5de1b1868a85f34a61e4ab716008273c164a7d330f529c2cc3d1dceb1868a87a8c3eca08010f1e992bc3e320c9904e68e2e30d6308013e58878f375630d3304758fd5419d5eab1868882c74a045cab18b1b85b7d996216112811833b4143a0cbf7c98a0ac6f3ae095b0b8587d6d39630d330f31ab2c6da860cb2e658c34541a661e6f739885844a0460ced050e91874ed960a950f92abcc417c61f9b042d85c2c11160d2b0fad8312c105608ab04ed82ee41966097935c79e3ecf2661f132f886bcc63c7a0d330f5182a8c19661f5b29b18336bce6316cd068a878f41a66161177288d14ca0460ced048e82874197ed9317c989e75c9fba4d3704ad8556c3dc67a4f0b858222c10760d2b0b4d87d6c11560a63058382ee410fa0cb30b7e87d9499fe) (ReplayFast.packedGroup 6 0xa490624be64411d208090604973a50532430b4094a72630533093328c395954128aad90ce4cc565c172e1ddb041d8241ca6e21fdb04f38ffd329330afb24e1878ec3f2e430ac24cc79243ffe16c90f1495d743aaa0a0b384a877bcf03e6eb8d84cd0bfc110a90998fff87c7da00263ef0ef79d3fc127a1fff210d99cd4fdde1db90aac82bf4edea09a334df875bcad7247bee38cf54655a32db190688ad8a3b6331ea5068887b348dfe0885458cc78c42c62a3190524831253c023912d18cc79ec3af61ddb051d8576c2dce0c273f77b20035a33cf91047d820ec3fb651436614754662b4a9919056a859542aaa08d54894820ec3fb6688acc8cc3444110a4bb33147820ec172e430ad88cca6c513d1d1198fffbdea42d7de1198ae9a70634233098f0b08af9a302331ef117db7f8666ec2ae190b179fe7c1a86f968d70cc5f0cff3dce19868a834cc134615e30fcd8216c14b6170b044585a2c3e961f5b04e5877ac13b60b6b62b4859241a2a0d33042a82054c77e0ac9065982e442b3a16a9049687a33383381e90530a87a528321e9f04cfbdea5a3d20b9eca0cc20041a2a0c0b4c0c82604105ef7a968f4828bb30331e3d580c82ef42e7ef7a968f4856fb60331e3d400c856f43c7ef7a968f487afb003309116cb4b9fa5dfd2cfe904ef7bfa7ef5208bf67f4c5f3489f58fe9840082a05a8d1b7e9840087a05ef521df6f3f4f6fa43fae16df0b088330d5b52084eedf4c3455ef5216370efb858444eee0a4f05ed87f6c194a17db041d8761c190e5b5f0f6685f459bd217ed3f5f6b7a6162a6808e6f4d96442d36099b0b8582a2c3f360ccb14d88f9d573d2e1910f376e7a610f217b904d1ab5a42bc60be52a35627a62bda44db0ec46c7a6bade0d14e8f4c7f34e76634c92daf687a6185ef7a93d2d607a7ddd20c2f7bd4858bc3f9a723ef774c2005add209810417bdea554a20a2eeb74c3455d2d2d969597487a7c147e0d3f0b6f8302c19860d15797487fb4120a9bb0f974e8644109db2e9868a8302def521ebf0b1b877dc2b7e0b9f1f3ab3da43cdef9310b9c8798d69d2a96905276d3a721d20d4305a1996442d36170b0fcda63a4117e1ecd70c8663a62f9a532f259b9342d8552083b0628905fc4f0590e9bf5fae5a482fe1de334918296c2d160b6b57b4aea44117daf69be6f8247b9ed30d15057c9cdbd0ad20ca5068a87b35a72209a314d8a4da4162aab1132c885a6c1336170b054587cac16566809048f64da61a2a0d3356b499644adbeeb910fcd821542e161f6514046b5a61a2a0d330b4d8266c2e160a8b04b58336c10aac5698fb2832cb0ad3b26905277e5a617da7ebedcb4d8dfcfd7dd9698f6abdea43dbde969857ab45a352d390692811725a61802a169049e7c5a6cb223a5104b5745a61802093d5528a85a62faa1fd522918d8d3fcd30b0d73646f9a61a2a1e3d5934856f43b7a1eaf0f1f82ffc2ba650230605bdea41a860ac30f5fa24a48e164a8f041d823ec118e16670473b01450ca1b2698400af1a4130217190417876bccae6f7a905176f1a73f5294690f6a830bcb99e657304ef85b7c2b9a7772ea34fdea42c6d94698600824f5b0d21e997bd4858bc3f9a3760ec34e21a590d265737bd49cdbb90d3f7a96c28621a6161ac0690b9c9b77d20d30d150605a81a610f29630e034c3004127a17d50feabdea4c43d9fa9849e823f419fa0bb7059fbf143ef530af566d46dea62d9656f304c585b6c76e9a7a98b4d8266c2e160a8b0fcd8336c76ea7986f5d4c345416ca3304e5d4c79243c622b330ed4b0ca3a7531e5516008582d57620b9713bb9aa3bfb530d150692a5aa4fff59da9868a85c94e325ada985f691feb9b530801068a878f43ffe15d306058330da92217190f8c8226419320a9905ab87d5c14ee1e770ee782f3c105e172f045782abc2d5e15af0ed787af416320d157b5487a3c3fda09050442a6ec3ed530d1521ba8830dd76196a98ac482ec47299a6a9de54b72a38d531e550eaa8242c580215970ecb82e5cbcfe1ddb0bed820ec120e16870ff38761c3fb6470ee154c22144eee56b72cbf6f2a63bda408eee54c58dc149e09bf05fb858bc3dbe1dbf0bcf878dc173e0d19068a82414110a1e497594b9ca43eaa2c010acb8765c172e1f970eed85f6c10761e3b04dd879ec2d761fdb057d9a28cec7e0ced05ee858c468a660d305e8821a42d922022f394c7a95f262bb29067685844f2e5bb29bf5fadec485e279d6f594c5b35ba520ced499487a94a0464aa32daf64ca65802797f255182e5b86531e4922388f96cb8e21628ee94c5ce43d4a16113c5f8b00595620a4efa94c3454194ae528ea94c34543eca6eb8f294c34541a66c991040a832cd32527582ec94c329494559929b1df85674e8021663316f624a72c62eab0f894fe92418fdb1298ee6a6b23a2530bcd3b70644a611f608c705cbb3e44b11d81298acb82e5c3f2e1ddb041d878ec3cf61fdb057d9a28cb545b6298fffbd0a43f7d96298fff87a94154a0d4f0f8f877bc2bda5a5aed14c7ffd89420d4f0442bf0a485fe673526af85f1c184e1ddb051d85dec3af65f36fe14c576c3bb61e7b217f831253c020a48e614c5d5411aa9428fa14eef24110ac4294a14d2ecc107608fb3447710a69766083b0eddbbb25ad92163b0eed878ec120e17c70af3ac0a6127a7eef0f06858342b720ab520f7600a618920a490f38829c53c026871277f6bf26536215ed0fa585c2c12b60a3306198354c525da7c98b24834542ea617e543d86ef26127a1fff05aa85d547ceadec90aed858ec3bb61e3b0be38579d73920d4332c8878342c1a169b055a87a94154a170b057e8353c3e3e1def04ad85a4c2fda1d750fe985d4c12fdb9c98fffba724154a1deef4e4c7ffdfd92097f0fff87a941a9e1f1f0af682fc42f62325b14d89dd7bfd93093d3f77a0523bd934a4b041dbbb263b7608fb0600879242c627d2b202e75b262c6258e7202e79b27b5929e4905eb823dc2b3e3e754d6476b26179e9e48cd64f63253c921e490514827243f1e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5f9869985a6c2e161f9b3291797e611f60cfb62fcc20ec147609e71ddd9fbbcd50599f98b9caac441a2a1f4332c885a6c1336170b054587f2c3e561f9b0595b7be43eca3276ef7cc34cc3ffe8ef90eb78798cca458ef9869982be41772a351065965be63eb60cdb0b8582a2c3f36099b32c89e61bb5f31fff0fe6857fbd5f316e746cc8579b95f30d1504d1ab7a55ad1b2f9f67cae2e4157d92f9bf77bdd643c1a0b5522af856d4a985bcf98524879edfa729a50f67cc79241666ce790632829942cca09c90ee4826cc2f3e98f90b6687b3410be09114d64663e61a2a173972bc8302dc6f20c6f0582a3ae43f1eca09068c87a9526f20b0d6bbc87f341a2a4bb3041d8287c164ad00162bc85bbbaef3093d06a187f35e8a269cb0524be6443c1ae5910aed858ec3bb61e3b04838579c3b7276f576cc64de76252085ef1bcc2be545721f8f6504834643d4a1fcd044292ecc10761ebb0edd878c42c62a319547083123caf30d0b058c9bcdb8af30c01049e876ec2cce08e70b18878c413a228950bed825ec3f8e0a49062487f042ae2391304ae8576c843689090eed879b42d8e6aece73cdb10db37216cd0fe6a59e3acf3a2b97f9c659e62e72f931058cacee43caa1f55066a8342c2c162c010aee8565c3b2e0b970bcb87e5c3bb617db041d828ec3c761e7b053d8761c3b8e0ba70b0b87c5c3fb60a87057db61e4149ea6a9170d9642c168651bf3cbf88a0bb0f31f0940dc9fafc82fe17cd13bb822fcf30eb7a9352387e6c10b6170b0445834ac3eb609cb04558276def7209a36a94bd4a3ef7316490f3782ee58d524a8f58f485ee4e6fe0ac9322987fe410d209d1049c878243da608f50fb66cee7c7720a4f0f52ab663c7730d1556cc82a9413de091f57ec85f34117eedb9bcc3adea4d48e1f9b042d8296c2e16088b0b4587d6c13b60b6b6d48baea410a9d9b9fb5cb3ae41a2a0ca550dc822fc16324d0b6154905fd03727ebed0dcc2c65fd7281b9d7ec8247bfd737ebf20bf8e6bc4eeeb9692975928ab9d731739475ce8ae58171f6b9f35c85d541a32d0b9052779ae7deb20a4f0f52ab6642c2208855c848fa549bd5eab98600824f43ffe17d50fea8767c3fbe0c3f715cc2c64c43da2b9868ab82e57172ccb95a9c9056c3f9aac390605a32e399730b5f5a9c632e789720d150652be2e3a9730d150ab282155e2d2c990e25cca6c43d9a5d8afc5cc7b359b31b8b98f2482ccc193a0a9d058c87f35907283390fee6c2e62eaad0b9846a91d7dca71e0b9866f82bfd6a71c0b9868a83295fe73cf390ecf87f7c80be0911058cb25a39e73a739066f82bfc3ede0b050488a1ce5deb1a739d29c82445967187398baa8e705767308fb041da6ce63fb609e73f779ca3b96731e490599b74e4193a0a9d2e7faf4e49efec839419cc5d9dfa7356693f776f4e63f9a63caee9cfbd642eaa08d51ce0823ec10761fcd25d96d4e61632ef58ea9cdffec2b622b0cf29cc2b54bdd5a5398f2482ccc18ca16650f3282d7c139209b3063782c1482b60d15058c87f3418160a1f1f3aab0e4161ade390bf698fbbbc736591571c98f841335ae39b2c887d0c2d36099b0b8582a2c3f961f2b04b587b6c19960b2b066d82ee5b87216ef055292ecc107608bb0edd8261c182e1e312329826442ea24ddf0ba083163b873da91456c670e6104a60230fe26b0e7b192085ee61cc792416660c9d054e87f7c19fe16ff055f996442d36099b0b8582a2c12b60cdb581cb20e612221fcd0442a00e360730d330676820743cfea0398ba9b00e66e921fd2c01ce24242ece08e70eed820ec2bb6f758d7ecc5fb410021649068a996442d361e9b04cd8566c3b36170b044582a2c2d16098b0f2587b2c12d6161b04ad87b6c18d6081b054d8332c3dd60cdb0ed58286c3d1629b144ec857c417e21ef10ac0830b415921eb13ffd82b05f3b232c9042a7e7661a2a0d33058a87714693e0cb304b987f4b13b308010b24834541a661fff0ac487a24118215810f9082c8535b20b150ff2832cc159209b10f9483214e2d217530ee9875743ee666df067182d8d632208cccd6ce2b646899ead98fe682445a752c0d8c56cc34cccb22169b04cd85c2c1516096b066d8f2041965fcd9b2c887a6c2b36088b0b45831ac3b560c85646c7d366100216497ed4b63642e420c890f788560415920ac119647636610021e892a3482ec44499c8d985f885d4c6cc1f0d985838279c777690d98adc825642ab243b0e06cd08c4b862ff59a547820ec3b7608fb65d47bd663f9a08850488b7925aeb1f7598600bed641279d7598600824f412222381041d87f6df6b30b0704138279cafdd9b598600824f43ffe0d410b4c87a6411ae09770fe787cbc195e09af0bd787e0414821e7d0ebea09641a86a2590f24bdea4cb22162f0b4d8266c2e160a8b0f258332d94b20ced058e87874103a098f05979406c14c21fcd058c822143d720907068382c1c3e0e1ddb0bed820ec3c76177b0ae38565c3d8e1dbb04738289c580216310f18833d4181a1fb50ac6859445ec20c3ce52cc7f3567320b550baa9e96ce3d231610f5c689661a2a0b250ae76096720b20d150ae98302def52162f782ca21643f9ab399055287b3c2b9e1ecd3523adea4f30e085b052d8222c2d1609db05b59e16c7c118859ac6faf663e0b3098f0f5287f35673190598676a2e641a2a0c0b7bd48b874bcbe162f058e82074131e0b2f57e48c96cf3ae89e904ad85c2c3d5615cf43ccc200417e2775f05d885ec42b020c850f90957bb17334c0f7bd4bdec36733c399066a8242c2c16f7a9269f70e67bb320b190442a70637b338e09049777666163208857f0c7b6662e060afcd6ccc2fdd2b31cd998f31b38631b331ddb0f1d879ec2c76590acaccc2215c231e59986888353b4b331ef13d2a716663ffe1f09638c85b34179a1fbf2b799f60c3c2209193cc3965cd4f521f9b042d8296c2e16088b0b4582aac3eb61deb04ed85f2c16d6b0990ad287924110a17c3424ca52642c52ea990f3d99c943bb6159721857aa663c92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b060d87d6c565a09cb0f0d830b41762645f05609a9847b91c0658f66aac4300cbefa50af79c6442d26631b05197be96f3ae095b0b8587aad0f3297a538c8833bb2f4b631b17af79e97dca27eef756c71e96110a09111f3aaae9458024ab739789cebb574bf3a50ac79cbc50561f3a5be51bb944fddec0d90f1282a94171ef25127ee9e75c3b1e345134818256c2e160b1b0400834cc9ebe73af244385d042b02691b0f26ab2c3734b0d15204787b7c137e0abf0b17858dc120ad6a4d8d2c5ec42d260a3304ad8556c2eb6170b04458262c3d5617ab0ba5831142c8a1e892330857c48bddd6a5f67cb1a942d9a17cd5a5271a9619dadaa50aaf9023c173ddaa5868a824141a2a64af0efb87b7c2f3e162f0f5f858dda94a1f09058c83294110a7197160082e5c10761fdb13bb962fc956eb4a5e292822fba94b0d151fba8302d4d51a4a5860087ffc2c821e4105888255c2fae0ab704db85edd0e4a0ced2047834543c6e081d058e85cdc3aae0c0b06529e75c64b6f25157e48256c2eb6170b04c587aac2e96b1191f3aa1e642bad8725fbd4a28943c6dbb25868aa4c94146e15f7049f87cfc3dbeeab9058ebc094189d9325868ab149412620957047b8283c161e0c8f0efba3494163af025043b63497c38aaa090fe682c654ca27ebf0af68203b8a4b1e49362194bad624a1fc90f8782fddb04a0c774492c2c743c22e1c4d892c574d424a0abf6c12a9aa3424bd8257d12bb89419fe16ff6f12c253c163ab2f8f712f389419dab824e712eff154c4a174f068c878443f9ae9c557e2698979cf2e1c50f088233bf44b1e490614856dc3f6e1d57058e878455d898a258fdb824455d89b2258fff832bc187ea224f112c2445c389a225868a8302da23252eb6c9487ffc1a9ecc250f08b4093984b0d1506769bf2c152ad42586999e61d2df2085b06598222c13b66cfedc12e6095b04bf025068a66097104aa6a9058e9cbc4df958825b4998fdd3e04b0ca555886c0974b320d14e812f446415eae0258fff827fc3bfe1f7f576285afb7f8b1fff04af85d7c15befe04d7e2c34542e9eb9090442ab714ade67d8341e2916fc3f36085b052d85c2c1116168b055587fac2d361f5b0ef58276c2f960b6b0f318268c8b5647bec1e2c5dbdb38a083b0abda00a5a00217eed6e2c350ccb22169b0b8587e6dc322176f6ce2bd14410760a4906248209dcb21d9c58edd823ec4525e9c58f12a27143d4a174ec4e2c3454154a17ef064fabf65db71e1c5859987ffd5d8a1fb30fdb85a3c3bfe1fcd058caaa435d8b1fff5d02beb143b4a1dd70beb833dc3b9e1e9f0f2fac2e5deb1fac58f1e87ffd658a0bbd0bde876dc2f6e0a8f705c857fb658b1e3d0fffb73142b7a1dbd0b5b826dc2e1eccb90f7f773161a2a0c0b04428f9d418021e490fffa051416220a910b4887a44105209570fab830dc156e0b810420ba5143c4a17550faa8295412aa8b450618824f4137615bb0edd82eec3bb617db041d828ec2b8e16e7060387a1c160e082706739fbbc2c7a1e0d0b06bb614156a098d067a823e43c86d288c5a2c34dda68a1ea50eab74d161a2a0c3104dd876ec17761ddb041d828ec2b0e16e7050b8209c19ce0a3d3f7782a942c1a1ed70aebb44143d9a0c0569c882b5c536217e56a5c7a517e28abc85041d876ec1861f1458618826ec3b761ddb041d85b9d460ac884c0a2c7ffd3c0aa7850f078243c115e095f041fa041410761dbb047db21141a2a1fff7d229463de851fa458fff87efd548a0d4f67c8a2c63548b0d150fff83294d11e94457a22996442d36099b0b8582a2c3e560ccb0595b2be43e3dec4585f885d4df9b2552338b47d1163ffeda295e40825fb288b29b10fa58332c2d96170b05458262c3f36099b0b6d996456209c845868a87ffc3c4a1755055287a958c0a1def0f8f8353daf0a65910b4d8266c2e160a8b04b587b6c19960cdb7b8275e163ffe96296d14825fb4f0b0c010f24a2414126208b1065882ac42f921e7704fb85e0418821ec90ae4bb2143feec1850f1285d543eaa0a5504aa9461d6b09ed85849eb7ec41076082704f3a05236b0b860932c885a6c13360aa50f5285c2c15161d770bbb831dc3c96095b066585ec42d2617ed14d887a243fa61dc5456c70617bd0a2c0105cb820ed7909de8586998574d1c1265910b4d8266c2e160a8b0f9582cac19b60b195e42820ec3d761dbb04638759c11cedfb10f18858c4147a0bd1246e8264415f216d505dc832cc12ca4c42de42c2c1c104e09e758147b216161a0b19068aba2143c4a1f250652875dc18eec351150a825ec2fb61f3b0523976642ea1e885c44287b35e609c885bf77b6c13110b0d1506a1996442d36099b0b8582a2c12d61edb06658336dae0a1ea50552831dc3aee17777b82ca6c5b522322eeb82e4c141a66db05041d8599c45c2095d0b39832cbb60b093d04e38209c77761e0d0b8187ed3e60b52eb5a82928ac18ed9305d182820ed9a09a305849e82c1c104e09e73f77858343c1a15b90f5a907bb9a0b08bb0edda06443c61b50584248a8543cf6097b0abd8776c2fb6083b055d87cec3b7617510b18aa81417a18905ff02ac2e4e03db1058f6698acba20b093d05998758c2be608430ab1604163fb6e604ff02c23dc179e159f597c678163ffe1e5705eb832ddfcd2b0b92fcdb1a441a86d758f302c209c13ce92f8e302c7ffd65f2095f5b146e8163ffe16cd650287f34121daa058f52af3e3940b0d150ae982415a409b2058fffb8813a40b1fff5102b88163f9a1e5ed102c34543ffedaf90fe687bfc196e0ab70f07822bc12be083f05e68302c3f7e96f928c7834cd3ff2e80532c885a6c2e161edb71a87a0163ffeb7a93cc38216c14b6088b0b458276c16d6bff914d890a05b5221f1edffcc7ffd8b320d4ecffcc7ffc3bde99f906a7824642d4a1fff0442b97e5d5f27eef65fc875bd37f20907504485c1b37f3093d0edc9dbd45d29cbf98f319762debf265912cb99f60cf30e1f9b042d8296c2e16088b0b4582aac3bd609db0be582dad2131) (ReplayFast.packedGroup 6 0xb135840ea9945c38991358400859241a2a87d50b888224417ae083705db828041a021637058c87f34110a0911380f833b4103a0b375c1a87a55586ae2350b4d85c2c3f961f2b04ad9e75cdd061f430f42930a3c46b65912dc182d6c2d161f8b04708bd9419aee7a523516b0d66b3ec7d504eb85ec416b6175b05f885a2c13161f8b0ba5be0d611c27742dc1af40d46b3ec7d504eb85ec42eb60bf104c585d2c3d11d035c7ea99644b7065e5f05ad85a2c3f1608e10ec48bd942f620cd773d285b5b1fab169b0b858762c3c9608e10ac482fc413adc7d585529ba0b0fab093d0599b4f5411fa1fb30edf82c643f9a09115548833b5e4a9d3d5858cb67557baaeab90676b9f955fb21e1edeeafb3e419dae7e54daaabf642d36159b0b8585a2c17561dab2330a1754110af9d4c2eaf71545ebdf9d5848fae7561222e2d4eceac34cc3b3e179f5fe28207419da0a5f73f2a6d541686169b0f4d8266c2b36170b044582a2c2d16084b0f9582eac12d6095b0f6d828ac18d61e6b066582cac19b61dab14d8b4b54190a0a1f7e6c85d4d3872b02577c8832cba5abdc557a6a91983c5abcf55746ab9f9536aa169b0acd85c2c2d160bab0ed5ae35399ab1def0f8fbd3561a2a0d336e1ca2b64162a17e505dc832cc11265090dc6aebf648cc2dc5506777a35610021e3d04ea82f5412021f010f7785ec42d261f2d0b0d8786c2e16088b0fa582e2c129629b13a7173d563ffe1e8569aa8a6c411960ccb044582a2c2e36099b4daa820fc103aeb54cdaad9645cfc9eb558400878f42baa0bd50eefb29442c3dd3558400878f43ffe8d550aea82f54107e081d0fe6b9e943bbe161f720a829bb1aab0d3373f28350ccb22169b0f4d8266c2b361d9b0b858222c1516168b04c58792c3e56096b0b0d87b6c18d60ccb05958336c3b560a1b0f4583215acaa1fcd57ec8e5d43bb615db7ecabb7441a3dd655868a87ffc3e3e9a550eb7bf3642fca0c2d7a6c8215334ab1fff4d9c820eda252caf90fdf7c9561a2a0bb706478237c167e08cf060583295cfcaafd90b4f771561a2a17b11fa17b1563ffe15e97a2a82c643bfdf4558fffa515416321f7eca2ac7ffdc38a0ced7c2a82c6412bdf8558fffa615416321e0ecc2ac7ffd90aa0b190f2f721561a2a1fff058c832dc107e0d4f362187c7d5f2a1def73f2a2b642fca688f5d9c875bb5f2be5f9344773e578b2a1e852d6e8350c113e0d150fe6b9e9416de17e576ca8578d972a1ddb0aedbf654faddcb9584dd8241c3c6216310edc826443ea21d990f3c89a546551fd958600824f5dd92083b786c7b6563f360a5b0b8585a2c3e961eab043582dac53620c8553e47165617de17b10b498227c2ea60bf10fe98256c2eb6170b04c587d2c2e967430c8cac7ffc3e12b6956f4a8208c11fe8c150f7f77a563ffea6950feb85bdc3d3e083f0b1fb24536d2b1fff057f85ffd182a15fed34ac2ccc3ffe82955a4aaea561a2a1fff504ab871419da0b1d0b0e832dc3cbe095f04bf8302d362abfe55c4a60a5616661fff0bd982edc191e08df648a877fb992b0b330fffae255692b08730f5b82c3c3abe09ff058eb0054d88687e4dc4ac34543ffea09570e2833b4163a161d0f2f8257c12fe0c0b28c7bfc53412b1f3705078597d5fc9ff15cb8a996442d36099b0b8582a2c12b60cdb0fff87c7d40720d32cb8ac7ffcf3ae4fdd04ad85c2c3eb6d8e54e58875bb362b0d150fff877bc3e4a16930ab2824654a2a1d6f618a93f75b1c9c3158699996442d36099b0b8582a2c10961f2b0f6d82cac19b60bb9065987a8cd37e5090d28ac7ffc3e3e17530fe98256c2e16169b0fad996453961c915f08a82c75e82aec1570e285f7d2829e115868a8233c129e1f8f06278213c3aae0c7770e28302c19da081d5bd883455d42a1e850f9282c643f9ac7a532c885a6c2e16095b23417a8563b1e0aa55bf29cbc41a661fcd63d2996442d36099b1a2885c2c1516095b066db00e3382b0d110ba77b0563c920c290eaba3056163ae1c4fa0ac28dc2bee1f3f400a650562dfeafe4f20ac34542fca0bf1652882c6c2e361f1b0b858222c13161e4b04b5826ac14d61e89042a9988d91b1a0158b499848b802bc251789460057d5720b1d06276ff9611aae5f967c867f9619aafc6516006bf963ffe160f6f1287dfbefcb1fff72cc6df9611aae5f91ce065f9619dae224f3f2c3454194a8be4e3f2c344418ed87e58f66b3893f7cb1fff0b5f87b7c137e0abf05fb876fdad498be5868a8574c1816f7a92f2f8b8756dcafde50edfae693fbcb093d42f2823f41222e1c5040e85dfd5f92ac713cebbf1c412b6170b0f55a1e642d3d85e5c8f2baae4103a0bdf57e4ab1c4f3aefc7104ad85c2c3d5687990f0f64797d9f2081d058c87f35acca0a5f57e4ab1c4f3aefc7104ad85c2c3d568799050f6db961a661fff0eff8257c187ed1191dcc822141222e0255ab28a90c3c7a1fff0f16ab1c45362fc717a72ab3943eb6170b04ad828cc18660c93043e82d4c3e3dace58fffb8d9571ca097efa72c59241a2a1fff055287c7c3bde17b158d2a04643d11b8e5f472b63973672083b6f327a3961802093d0fff875bc514264ef0b66877bd3eca083b0fed82c1c13ce3bbb3f77a43633ecb0c010f1e876ec2c62d1650aed858ec3bb61e3b048385f1c2bce7eef0adc876e43b421d9932c787c0c3aea087d06068324c15460c3517d478d963ffe17ad573287c758f62155b04339b39c1116083b0fdf822ad2c52e964dab2c7ffc2eaa688f047db97e410761def04f39be6cfdde4a8f0eb77a5963ffede650eb78a2842d9ae16568b2c7ffddd92ee64f0b2c576c2c761ddb0f1d8579cfdde3974ef32c7ffda252ee65bcc387efb5ccb0d330519830cc493e0cb2db32c56dd4949d665868a8302c194a5e5f170eab1c45362fc7105308221500ca1e850552b9e95b8ca79d704ad85c2c3d561f5b43cca72c43f5dfc6585cbb17e42f2ddc65868a878f41a66096f603282c7c2fca84650519830cc19261f1305a989d0b08cb080104ad8556c2e16))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7a905fbb1f95c389834d8fffa55342bfe083f061fb55341a9eb24d0fffb80943c2216beeaa6c7c252499954d8600ba5343c820c370bdba6535ef5289250f1b66537ac9a1d56f4a6c3004127aa14d0f6a85f543faa1d9f0f9fbdea5c571a14d868aaa935bc9afe4d859faf936120a8f8cef26fb935ef521dbef726cf9d51f19ae4d8bab820dc3e6e1eb75526a3fa3ac9b0d150fffa4934186e09f7061785f7c107e163f059f824156919aa4d857ab8893949bf7a90f1b629362dfeb8b951266c93615ead118e926c24158099924d868a824158499a24dfbd482afb849bc04d5626bb134104609b70b87b6233d89bcc4d79066b13619fedf8ce626c3005689a094140266d1361a2ac44d4a26db10c194aafd9064f711361a2a1fff542682adc1816f7a90652b5ad3509b0c01068a8302def520ca50561a44d43c6e1e414512701363d5e9b58c026c7c3def52e22505fb77e363ffe08b70b0787dfc2dfe8f8dfdc68283c2e5e17df0fef823fc15fef7a9590683453f71b080169c68260414ee082f0ad7bdea4145e89254f0687a3ba71b1e3d0699a0a34177a1fe304098284c3b6e088f066f85cfc157af58d7bd4856fbeb1b0d150605b82e419da0b1d040e87d3c16fe0ca50fe98256c2ab61d5b0bad85c2c11160a8b04c582c2c3e96086b0bd58316c2e96501b14d882984a706daf9058c82215c51ada8d5346a7f943fde17b117a169a37551a0d433f778778ddca27edeed46d56fde51a0d435546f03643edec8d9054f7ca36153e0bf1646c8c77cabdde28d855282a7cf3061feec146c2005691a08810540820ddef521637068a8302d10eaa2f4da46c78f5311a15bd0687878fdb11a0b4f7bd4a24943d7dd88dfbd4a7833311b9f0d047b8567c3b3ef20d404687c25ef520d15060582b0c194ad3d4c046c7e3def52179f058eaff133e1bf70d057aadfa5ef520cc355067dc3610021649618687a041a620b310f7b8580416021df77906a2c3410ee0b1d5504b8713161b1739498685c2c2d366590c986c762c3c9697e57c1a70c361a2add0d0f6a8302d18e9dd0dfd068350d7c1a16df767cb14343e121739068a8302c1a2a0ca543ea714361a2a0a4f068c9964418160ac30f5285a6c1336170b054587cac19b616110442a81a458020bdd12ba8565b7c1bee0d623aa7836d8868874f706c3455c44a0ced058e9222c194a0c0b0561ba354163208850552ae753f41bf20d0b6f834541816a00d623a6a8361a2a920d05928587be41ba20d7e066c83618168bf4e906c302d10e9920d868a8302dd6e9a20d8f24830a43eaeb664fe06db10c1a2a1fff4206824c43dee0a0f0f0782c3def521df70fe6a24956dea0ca5043b6103618021e490fffa003412821fc90f2b879dc121e1f0f7bd482fdd124a0c775006c3454194aeb74c006c24f416661fff4dfa82df42efa08730b57827fc1632f7a904df87f356dea1e25068a832942e9e9c150442b325337ebf3f50b9787f7def528bf5c43aaa1d3e7eb0d150fffac7d56dea1e2576fa820bc115ef7a90517a2494194a1e8ef6fac3455f3eae5f5041b93d6c2c6e892506528555bcbebc5f57bd4bef938beb0af5443ab11d3f3eb1fff0eff830fda2320af5443a8353c122208855d4a6c7d63ffe16cd6348abbd57dead11905e6ac8943f7dbef58fe685f35ef52bb25045f6bbd63ffe08af7bd487f34145db6f58fffbabd585ea0a770417822bc2d5ef7a90517a249510ea1e8ef57ac20043ffe0881041b832dc3d6ef7a9443aa3fa545eb89250aab70bd7f9ea1ef775ba7f3d610021649068a87ffdceea0ced32579797d96eaeb75069887cc411ee1e0f05878323c2c020d49589a82c74101e599127ee9e75c3d2a095b0aad85c2c11160d2b0fad8312c11561e1b4bba82c342f22f77505dc9310c7181f77586998798cccd21ee2cbbaf50942fede7758fffbadd411ee1e0f05878323def528d2565ba7add62ba6f374d5bac2bd52fc9cb758ae9adfa5e6eb1fff4aba87b5413ee159f0bef820fc2c7e0b3f56ba82bd43bda09cd2b816b5d62dbe89250fe6ac4d4109edbb10eef655d6127a1fff7bd4a31d52cea0b7d0f87827fc137eb175048885d3c3d4a088548ca6c5d612221fcd7f3a875fc103af1290f66b6093fceb15ed57e48b874bcbeac713ceb9406c12b6170b0f55a1e64193d96758fffbe9d417ee16bf055fa91d3f4eb1fff4d3a8243d98e99a758f24b31d588ea1fc90488b871419da081d170e9797c181eac713ceb9406d5f92095b0b8587aad0f321776e63ae21d508e98c758fff857dc187e093f0f6fa21d5e829a475c43ab72a388eb0911648a611d63ffe0911648a8353c3d4a0885534a6a1d62dfea095055f621d61a2a1fff0f8483295d76a1f370b9787f7c3efe08ff0b7f82afd65f20ced040e879fdb76a2e1d3ceb9797d5f92ac71588c8256c2e161eab43cc85c7bb76b0d43661c85c7bd76b1e3d069987ffdad6a1dbd06118288c3c4616b705af878fc17fe0b3d065e87bfc3d7ed1b50561b59e419da081d0abfa66d453621f4b74da85c2c154a095b05f795a0c113d99b5c4daba6d6163208850488b3e53136b0aa505f79a60c113dd1b5900a9d10cdcfe1f9b062d85c2c15160b0b06a5bdad4e96615ed0fe6ac4d42afdf6b5eb3c82074b5b9d6b58400878f43ffeb7350f8c8226415320b5705e7820bc115e1daf0517af2d5456a29b10fa585c2c1756a014d15af889419da081d6c5a834bb796b16cf0552aa94419da081d0697834cc139e0bf10ba99c5a410d60c6b0b858222c12b608db601c762d62c920d33500a85ec42d260bab0bd587eac2e16088b04c587d2c3eb6094b0aad8346c3d121fd304f887eb415920cb304ce85cb36e6b1fff789a877fc196e095f061f85afc2e72a93532c885a6c13361d9b0b8582a2c1316084b0f2587cac12d61edb066582cac19b61e8b14d8a54d414c2e1c5067682215aa6a0aa5666a754d7d8aae2d4ca9ae94d5926a9da8d29ac7ffc3bde0aa5044282445c38aec550676b4d53526be7e5649ac33b41222e024f89ac5ce52269) (ReplayFast.packedGroup 4 0xb1d040e8755c2e6e0c0b065282b0ccb22169b0f4d8266c2b36d5390b858222c1516168b042587cac1756096b0f6d828ac18d60ccb05958336c3b5629b11f3ab4b54190adbcd0aeb730b61a2a1fff75e68795c13ee090f0b8782a3d379a0b1d040e831dc181e0c0b0652834542e7209057906996442d361e9b04cd8566daa72170b044582a2c2d16084b0f9582eac12d61edb0515831ac19960b2b066d876ac5362d2d5064285dddb79bec45040066f37ef520bf6f5e6c3455e79a0cff0482b7e33e79b0d150fffb0f34187e093f0f9faf933879b0d150fffb2b35db9a17e35f26857fbdb9b1fff70e687bfc3bfe083f0fffac9342d7ec5cd0442aa7338b9b0d150fff878943d4a0d4f060582415d769a9cd868a8302c120a1fff443a8353defcaba94f0e6c3455fc9a0d155f6682edd7c99becd868abbb3415bebe4cf766feb35ef520d151f3aa3e35a41a08ceeb66df28c84625c3177288b004fddeff58fd66c3454163af7a90f5f876fc120ac30ce566c24f43ffe0b7d041187adc2c7e17ff04ffaf334163acccd5cd26f3361a2a174f0482bc835289a0d14e666c2c74198609befa66c24f55c9a90cd0bbe87df4104615b70f87858fc2ffed54d0ba7bdea4137e1e11068a87a94110a0905534a643363ffe9f4d045b8583c3e5e17df0fefa29343efd9f4d868a87ffd969a08d704bb87f3c185e0caf05d7b0135aa9a16050f028263c159e0b190f52858459f62a118e5a6c3005069a094104fb82a3daa9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x89250488abbd416320ced040e87a3dad9a0d2f6c5a8c6db395b1649068a87ffd895a093104648255c2cee1e0f05878323d7c99c4ad8b24834cc3ffeb92d0ed287e943bae17d7067b85f3c3d3e099f0b2f8797c2abe1d5f0faf8237dbe5af7a905cf77cb615ea89250bc782c641a2a0c0b6b96996450659d72d8b4d87a6c2e16088b05d5831ac16320d150652ac814110ab13504888317d465a0aa573d2821bd91b20c1ed196c2bbc2f6274f4c196eadd41a2a7ebf058e820742f1e0c5f0652a14b4154a08850fe682445cf4a086f7c968307b0a5b441f05777e4b64ca6c8d8dc96c3455e99a0ced789685d5c185e0baf69267c4b63c921fff661682c4418520c37055b826dc2b6e17b75252b29341a2a) (ReplayFast.packedGroup 1 0x801068a878f43ffe9cad04c085c643e320a9905ab87d5c14ee1e770ee782f3c105e172f045782abc2d5e15af0ed7bdea4145e8f8d0b0287814172a179504ca8333dc44a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 79, 85, 90, 113, 121, 126, 145, 169, 182, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 126 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h79, h85, h90, h113, h121, h126, h145, h169, h182, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b63 b72 b84 b91 b96 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
