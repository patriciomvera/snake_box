import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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


namespace Packed32Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(0,false,true),(3,false,false),(13,true,true),(35,true,false),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(0,false,false),(3,false,false),(13,true,true),(35,true,false),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0


namespace Packed32Bank.R1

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(51,false,true),(0,false,true),(3,false,false),(13,true,true),(35,true,false),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(51,false,false),(0,false,true),(3,false,false),(13,true,true),(35,true,false),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R1

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939883651)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545476112387))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 90719172731011) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 91818818592899) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 22541129293829) (leaf 22541666230281))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 1138699) (leaf 14844279480323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 111610833232003) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217805837)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)))))) (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 44533509398543) (leaf 44531361882121))) (.fork (leaf 44533509398541) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 1220629) (.fork (leaf 46731190509573) (leaf 46732801187861)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 1253401)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595987)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 12550627475) (.fork (leaf 12550627467) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 52231030431771) (leaf 88521357615255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 125132013540254747425161358) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528088969221) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540137479))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127550160291368085293949090))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 31338833174537)) (.fork (leaf 31338833158153) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104447402149) (.fork (leaf 128104984289445) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124849165))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 65425170161703) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719513) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 112713432342661))) (.fork (leaf 117111747289221) (.fork (leaf 136617030286623793684693124) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 128107668906183)))) (.fork (.fork (leaf 128107668906181) (.fork (leaf 137825513366366805143617672) (leaf 99740291233317385788735498))) (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 59928820162573)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 53331750412305) (leaf 53331750395921))) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 102158438020455122562727954) (leaf 1744981))) (.fork (leaf 64327672045651) (.fork (leaf 64327135158341) (leaf 64327135158293)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327403610133) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470204565) (leaf 141452438435198677238186132))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 52232641470535))))) (.fork (.fork (.fork (leaf 65427317907539) (leaf 52232641470487)) (.fork (leaf 65427317907527) (.fork (leaf 65427317907479) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526963769429)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397308512430458568904) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 128108474425509) (.fork (leaf 61029942616163) (leaf 65427989127267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))) (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057823949) (leaf 139104396091597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))) (.fork (leaf 110621361578709332567638062) (.fork (leaf 132507192058063) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710749391465442230446))) (.fork (leaf 132507192107241) (.fork (leaf 141303419363561) (leaf 132507192074417)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 141303419314385))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 138005152948451) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 140204444672183)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456473)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8523833451) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 141304224768221))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4276501))) (.fork (leaf 4276503) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 4342045) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4211019)) (.fork (leaf 4243789) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4276567) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4456839) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4456863))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4456887) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4522433) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4424137)) (.fork (leaf 4506057) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424149))) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4456927) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4424173))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4456951) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))))) (.fork (.fork (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))))) (.fork (.fork (.fork (leaf 113) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 13087367299) (leaf 10939949187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 7147429601283)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 13745036271623))) (.fork (leaf 13745036271621) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (leaf 43432789811215) (.fork (leaf 87420906365063) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 44531361898509) (leaf 82209907356971112272592904)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 15944596496389) (leaf 1237015))) (.fork (leaf 47832447049751) (.fork (leaf 122713866717090412655427718) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 119309428007063) (leaf 119307817394325))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 3959660571) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 14698111123) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 121506840682651) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 124806583574659))) (.fork (leaf 29140078370853) (.fork (leaf 55528894308389) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127005875298439) (.fork (leaf 57727112224777) (leaf 57727649128457))) (.fork (leaf 97318121824421) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 59926403964965) (.fork (leaf 130304812884139) (leaf 130304812884133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 131403384971431)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 93089501971846011145191444) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702322573461) (leaf 103915996881045)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 1499191))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))))) (.fork (.fork (.fork (.fork (leaf 100617327796375) (leaf 135801968418983)) (.fork (leaf 135801968418967) (.fork (leaf 105015642742935) (leaf 135802505322663)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953443865) (.fork (leaf 106115288719541) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184553) (leaf 138001394393243)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 35738221977645) (leaf 68723839311925))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956063) (leaf 134804600693310393056346270)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953559225)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 54430859288579)))) (.fork (.fork (leaf 1613893) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630687883271) (.fork (leaf 127007083520135) (leaf 119310502125765)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 100344827939107644646129676)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 100949364644900102929465358) (leaf 131406606508239))))) (.fork (.fork (.fork (leaf 131405666967695) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 131405532717199)))) (.fork (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713815582235803861134) (leaf 132505178579089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 51132995625029)) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896930263275028628) (leaf 65426781003847))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 143871470702081848601313436) (leaf 70925010329693)))) (.fork (.fork (leaf 70925010329681) (.fork (leaf 70925010313297) (leaf 70925010280529))) (.fork (leaf 106389051217826615441096736) (.fork (leaf 7181459491) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 16309313731)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029808365639) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 67627146567755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104127590605) (leaf 69826438094895)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 141303419363565) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 66528306044981) (leaf 139104933028069))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 136905775440055) (leaf 140204310323383)))) (.fork (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729562420147570182111414) (leaf 136905775554777))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 141304358985967)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 4309251) (leaf 4276485))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325661) (leaf 4276517)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4292911)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 4276551)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4342103)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4260215))) (.fork (leaf 4325757) (.fork (leaf 4292991) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4505989) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 4505991) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4538769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473241) (.fork (leaf 4538777) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4522399))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4440491) (leaf 4555181)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522421))) (.fork (leaf 4407735) (.fork (leaf 4522423) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4440517)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489677) (leaf 4538829))) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4440533) (leaf 4522457))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4473317) (.fork (leaf 4506085) (leaf 4407783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456935) (leaf 4506087)) (.fork (leaf 4440557) (.fork (leaf 4489713) (leaf 4555249)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4522485) (leaf 4407799))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407807))) (.fork (leaf 286731) (.fork (leaf 11543085067) (leaf 12214951990)))) (.fork (.fork (leaf 1532043) (.fork (leaf 13690830859) (leaf 286739))) (.fork (leaf 1335443) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 11677319203)) (.fork (leaf 12215148598) (.fork (leaf 14228414548) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 11543470124) (leaf 11677425710))) (.fork (leaf 11677491246) (.fork (leaf 11677687854) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 13690830907))) (.fork (leaf 13690953804) (.fork (leaf 13691150412) (leaf 130))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6d07ad41d6a06b41ab582ad00ad43968196b812d022d401683e6b079a039a86cd02cd780cd074d41a680a6b049a009a878d038d7031a0d1a828d008d61c340c35021a041af800d07f541fa80fab0dea05ea80f50775706ea02ea86750275601d41ed5076a036af0d6a056a80b5073560cd404d5046a006ae1f540f5503aa0daac16a806aa1d540d55f81550255402a83cab072a032a869502957012a0e2a831501156085400550fca07caf03ca0dca82e500e561d940d9502ca0ccae099401950f4a074ac0d28352a0a940295f0e4a064a81250225600941f15078a038ae1b140b15018a0e8ac1a280a2a09140115e1e140e15030a0d0ac1428042a1c140c15c0828102a00141fe583f901f9437c817cbf80f9077941bc80bcb0cf204f2807907b970772037286b902b9602e41ce506720272f0472007287d903d9607641b6505b201b2e1d640d6502b20cb2c12c802ca1e640e65f03320d328299009961c640c6502320432e00641fa507d203d2c3748174a03a41da5e0da405a50cd204d2c03483d4a0ea406a5c3548154a02a41ca58329012941148014bf0f92079281c906c960b2403250e920692e0524092500920f12c1c480c4a1a240a25e02241c2506120212c1048004a1fc40fc5c0f88378a0bc403c58771037140b88338be09c401c50f620762c0d88358a0ac402c5c3988198a04c408c5803107d141e880e8bc3688168a03441d458351015141288028b8791039140c88348b05220122871103117f811102114008a1f840f8581e106e141708070b8761036140b08330b04c200c287a103a1781a106a141508050b0e42064281210221700420f8283c101c161b040b0501820e82f8341014141208020b0f020702818106817050201028701030160404080500020ffcf07fc03fc86fe02fe603f81df906fc02fce19f809f900fc0f7cc1df00df21af80af9f80be073e419f009f3047c007c87de03de703bc0dbc82de00de61d780d7902bc0cbcf04bc00bc879e039e606781a79053c013ce1c780c79023c043cc00f03f720fb807b9f0ddc05dc80ee076e60db805b90cdc04dce01b81eb9075c035cc3570157202b81cb9e0cb804b9045c005cc3e701e7207381b39c167006721d380d39814e024e402703c73f838e018e434701473011c0e1c830e010e7041c001c87f603f6607d81bd905ec01ecf0eec06ec81760676609d801d90f6c076ce06d81ad9056c016cc39b019b204d808d9f006c0fac83d601d661b580b5901ac0eace0d58055904ac00acc3cb01cb206581a59e0a5802590e2c062cc08b010b200581f99c1f300f321b980b9980e6076641b300b33f0ccc04cc806607a660e9806990d4c054ce02981c99064c024cc113001321f180f19e07181b19058c018cc3a301a3205180919c02303c320e18061986860286404303833e0c180419040c000cc3fd01fd207e81be9c17d007d21de80de9817a067a413d003d3c3dd01dd206e81ae982ba00ba439d019d3813a023a401d03ed307b403b486da02da7fc06d03ad20d6902b40cb4c12d002d21e680e69c0cd034d20a680269871a031a408d010d3c00d03f520fa807a986ea02ea407503b53836a016a43350135300d40f5483aa01aa7c3550155202a81ca9832a012a41150015387ca03ca40e50365305940194874a034a7814a024a402503c5307140314868a028a701140e14830a010a6082800290fe407e4fc0f9037920bc803c98772037240b9033938272007243d901d9303640d6482b200b278732033240990119300640fa483d201d270da405a480d2075260d48054904a400a4f8792039240c9034930524012487120312702240424801207e260f8807890dc405c4f01c40ec48362016261988098900c40f44e0e8806890d440544c051039120c880489fc111001121f080f0981c206c24161006138742034240a10121300840f0483820182786820282404103813060402048202000270ff807f881fc06fc60bf003f10ef806f8f817c067c413e003e30f78077881bc06bc705780178873c033c604f008f100780fb8f07b803b886dc02dc603701d7106b802b8e1970097100b80f38c1ce00ce21a700a71f809c071c418e008e30438003887ec03ec703d80dd882ec00ec61db00db102d80cd8f04d800d887ac03ac606b01ab105580158e1cb00cb102580458c01603e620f300731f0d98059880cc074c60d30053104980098e1e300e3103180d18c146004621c300c31e0430083100180fe8c1fa00fa21bd00bd1c07a03ba20dd005d186740274403a03da3fc1da00da21ad105680168c39a019a204d008d1c01a03ea20f50075186d402d4406a03aa3c1aa00aa2095001518794039440ca034a382940094438a018a302280428801407e47c1f200f221b900b9180e4076441b200b2386640264403203d230748034886a402a4780a407244192009230448004887c403c4703880d8882c400c461d100d1102880488fc02203c220e10061186840284404203823830401044102000230ff007f081f806f8782f800f843bc01bc302f00cf08278007870f70077081b806b860ae002e10e700670f81380238401c03ec307b003b086d802d8701b00eb0835801586096001610f300730f03300d308298009861c600c6102300430e00601fa107d003d0c3740174203a01da1fc1b400b4219a009a1806807a841d400d4386a802a84054039430650025082280028787c803c840e40364305900190874803487029004908048078860e2006210d100510f808807084184008430410001087f003f0703e00de082f000f061dc00dc102e00ce0f04e000e087b003b0606c01ac105600160e1cc00cc102600460c01803e820f400741f86d002d0406803a8306a002a08250005070f2007208190069060a4002410e200620f02200420801007e060f8007810dc005c0e03801d8106c002c0c3300130201801e81f0740034086a002a0602801c8106400240e088000810f800780c0e0036020b000301e1d000d0102800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7307d5831b415d20f1d06514b7261f9a0c6d10048232a73930e2d0fff8d1c263930e3306c8487264a12092c9f64c360466e20aa29b64c268c18d60ceb07898218a65930e6b06c08334c11a52cc98400838b41eca08e507178207c620120c984a18204a7e9308c1063c4bd2613f60dfb0775827ac15d608db1304821027a930f3f0406899226a930c7106d183314158a0af105b18274413c20e4d070449926125a0da307818220c19060f3f040a820c410ea0879043d8306c18752049846d827ac1e360fb09bc4c24b41b460cfd047e886c267130af107628a22416c52d899b80839ca6b1309e111584962613320ad904b24a62616620eb098c4c356c14312189842682d0c6d6234a09b44c24b41dc20e3107cc83d6c19b60eeb05f5825ec1076377104b64a226109a34a09844c296c1cb60eeb04f58256c11b60a1904cc4ac2613e208709984c26341459230987168268c12060d0304514942612da390984bd82dec1dd60beb04fd8281c50020a029304c28a41dc20f989504cb40416c53209846e825b24413092d05018a00411ba3eb09204c24b417ba096d17c8833ea40130d5306e54ffc6130a0a31063c4dfc61b4628011c484efc67ee20faa95f8c268c151a0a2d046582b2c1aa60cd3063583eac63e30ca3055182b0c5de3098304314dbc617623b6116004ebc6169a091507ba4cbc616360e9b050383ac450020b6307988231415e2098512b84fdc619a60acb14704ddc61e860c7893b8c231412c93b718761833d256e30ca319b8c254c46e30d5306d54f5c61aa60c330465889024ae3097b05bd83bac17d60e3b074d8b9c66a0209649b38c372c1aa608cb14704a9c612120af09938c2f541ded227184c18278a78e30f8306e44b1c6198a0dd89a38c31b41f3a387186e58354c1c55307187168b9441dd13fb186c68278a5f63081106c04dec610020e2d06248f6c25763083107da4cec61c720df691d8c38e414ad3db18400838b410920f69052b4e6c61022269094d8c276c13d60c0690d8c2d8c7d63096d13708281a6d630f07063a82fac1f752ab1841a83d5265630bbd158848ac6189a0e089e58c30641db12cb184578a2c269630801042883704172128b1849683b1c1bce0eef07eb8357c11be0af7062f839743ff208dd17e84b4c63ffe0bbf05fb8e4c61bba0e5e9498c3ef416c5313187e48210242631fff045383a5c1cde0bbf060782b74125a1fff04ff826dc193e0b7f0607834fc16be1ff906ae8bf466882096c9be8c20041b020aa104a98354c17a523d18400838b410a20c330519838cc1aa60f5306698254c1b160dcb05c583aac14e60fab06ca885447ea20c6d06ce82ba419520d8105648dd427ea30e2d0776888426ea3080107168268c1d920f4106368367415d20f1d07918290c11c60d8d06aa485461c5a26511728c894454a1365193f08c9424ca308511df083ba254a30b9d06364c946558208009128c38b41dd20e1d07b44d1461cd630c09228c23441811385186d1833f416c6084d07c28d2825f230eeb04bd4de46145a0c2d16a08da4410e209a307c6820241fe2086305c88344c16260a1105ac835a4462136918538821c24d230801046583b2c1aa60ad304a9824cc1b02249186308214271230b63067e8280a61230d6106044824610a20f9107308c3826e230c7105848222412c92b1185b182fac140d231184a98234c1aa60cd30705839ac6dc1291186bd823ec13d60c1b04ed8206c542208409d08c21f413312a1184ec824841db1221185f6839527823097b047d83bac18360b1b040d82ec41f6208b110204bf86114a37e186a98382a4fc30d5304a94ef861c660cd305394cf8618d627c106a983984186630e107c84e78610e60a7306a98334c18d60d0b1b70cc304114926e185f582dea75c308f905228229265c308b9065c839da79c308bb11808a70269c30fbd07c282e6271c30b9d16504a386171a0a2c9870c20041fc20d8104a98dd861aa60c331a604ed861f620bb10768822c410813d6186388354416a20db092b0c2fd418ad396187168268c17220c3305198354c1ea60af306c58372c17160d95052a8255415da0cbd06368218c1652097d0589833625f430e2d04d18304441420b91051983d4c196608f3064582e2c16d637c106e683334110a08630604832f413c60e9906aa822d413da21209650c367418d934a185a18204a4943088504524e2861ea608f29450c2364138a0a989050c200411960ecb06a982b4c12a6093305c883e441cc20f2106c04d48610e209a3050283814114931218664831b2424308c907f24f88617aa083e9710c2934102536218464836024c43088504b082a625443080107f08bf041aa6095306c082284171a3cc10416824cc15a60eca97e0c232c6f830b8d041649f0610020c6b07358354c19a60c33046982e4410a20fe119604a70611760cbb077583fac15d60c9b044d8e60460812ac187908cb0611420d809160c342c11493cc185b0828e410a134c186b08214249830a8504f14e30612aa094107f24c3061346099306c98218a5e830e2d04d182ab41d5a086295a0c2bdc13ba0cde91a0c295c1bba0bd696a0c268c199a254187c68218a72830b5d062e825b2628309a306358218c131a098313804990656020cb49d20c334c54830e33056588906145a087107f88214268830b7b1f4082fac1d3635009820c3ec440830fd104204fe06134608cb06658354c1ea60c6b05c58218c1f1a0c5496c0c20c41f6135818671896061c2608629cc0c31c417620fb105988a4027d030c7104bd82dec11f60eeb05f58306c16360e9b040d82ec41f620dd107e88c20615e20b3104204fc061dd609fa9780c354c18d537018569821aa4e030cb505168ac061c960f53066548c061dd63d01864d8d4025a030ac504b24d40618e20d8905c482bc252030dd105784c40613460d4b063583dd46c030f4d0431498061b0a0b629d00c3a3410c52a01863883cc41de20af09e00c3ac458030f3105784d006125a0f5d052e825b250030da304298294c16c5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21c9195882dea426b0e3b0775825ec7fa9363586a682a224c6b08851d1ac263418112a35874d82fac16f63fd49e1ac268c55ca291506698218c1a1609451250480d610860cb49feac24b416ba096c9beac21c41346086304898ab5267ab087104d1821cc14e60e7306a98334c15a60c6b068582b2c10d60aa3065183a0c55512ad584048229265ab09a311948d164174630149a6acd804134524d5846a8365271ab095306a98232c661120d586e583f2c5eab0d5306698232c76ab0e6b15aac28b4185a09a307a6895025aab095306a9830cc7629395585de839341ea93155852288c5242ab30c114704f95619a63450972ac20041c5a0e0b04858342c1aa60f53066982bcc11e60a731f8a8e2541b0239c90694892525f2b0b93174a822946fc20dca95cac2e4c114a0e0b06858354c19a60dcb053983eac6d2a307090cac39041b013e9587f0836025d2b38e107164da561c5a242906f682a8a552b0a191a704ca5610020c33043983e4410420ae8924ac207416b138958716833241dd20b6d044c4fc5611920a61078c4dc5618860db4938ac29841d313b1584b082142562b0bd51a604cc5612c20e98918ac24a416b13d159fc0828b25a2b09a3048582eac718a08a4948ac38b418d60e6b06a98334c10e60fcb157282ba41dd20a4705948c482582b0cc907744d0561c5a09a3067183a0c5b91301587168268c10e60e7306a982b4c1b960c6b04358218c15460ca307418370c18d939e587748332410020e2d077482ba411920b2906948f59255cb08d3053983f2c1dd20cc91ab24d396125a3401074e835ec10d209eb062d4fd9610020e2d077482ba411920cc9045483ca47acb3a2906364b59615fa0ed89ab2c38b44c520c6c9cb2c268c440a21291702891946f62087307398354c15a60c6b04358f19619460aa304c18c49248cb08010438838b4478a0e810728825441ae20f0104b8884947e4a0d5307e98302c1b960c6b0675831b45cb20ee9057483c7411520d1d05948328c1f560cd307198342c114a3e85058c83c4c199a0a1106c84fc961c5a09a304398382c1b560ae904528328c190a0f1d1a92c31b41f960cd307358c4961d8608629092c38b41346202506a9821cc1b560ae9065182a8c1e3a091304c1831b410c60fcb0669839aa404b0e2d06a58372c18da2e590574822741e3a0af491e2c20041c5a09a315c282d9411ca0c8104d68be141306098d17228a3141f9a08cb05658354c19a60c6b07d58218c718b091306514a31610e209a305898218c18d60a6b06a983d4c186608730525836ac1f660ae9055a8328c14f209f104d48f91612b20d909722c268c508a0fcd1a228328c1c26086304428bf8418d5344587d58911619a60d0b12504a116139609d30785892827f0b0bbd04094be1615460bab07a98392c66512b858400821c41c5a3a85172c82ba464b20f1d04d08368466f20ca29f42c268c10c60d45064282292750b08010438838b413462329063682ba41b960bcb07e58354c1ea60cd306d583ecc1de60e6b065182a8c1306086304898284c13862fa906d082e84160208d904d44b8161c5a0fad04368329c132e0ead17d4488161c5a09a31c5c8f7e41f5a0903058183cb41d5a2309119482eac1dd20f5306d98392c131a3cd89efcc200410e20e2d107c83a0414a2095107008b5e41756086b07a982b4c1b660c8b0725839cc1dd23d7904da83ad417da0a8d05f2483e61002087112bc826841b420a0116bc8cde61f560cd318e44f5e617063c7096bcc2a8c17063fd892bcc38b44a723a7906a9821cc1b560ae9065183c7451b13a7984d18254c1b960c6b04c68e1e4154634b917784e1e610020e2d05d583eac10d60f53066982b4c1c960e330565839cc1f9a0ee905748eae41b020ca90410831b417060bed06da8ac241b213ab984008268c1a820f4106da8260c6c0134b9865182b0c51b138b984d1836dc6f6208730539839cc1aa60cd30569831ac1596086b065182a8c13062ad8929cc200410e20e2d05b282394153e0d0104568ff641756086b07a982b4c1b660e4b073983ba41b920f8304da82fc419693fd984d18328c1546098307c18c7641b920ee90439829cc1aa60cd3063582b2c55b131d984d1826cc1b660d5307a9831ac19962ad984318384c45b3098d07e64f36610020eb5065a82d0419a20dc8946cc263461b30e2d04d18328c15460b8304c1831b41b960fcb06a98334c11960e6b12c083f3272b30e2d13cc82ab41d5a3259172cc39cc68b20ad304c1821ac15453259871682ba44c520f1d15b84d1661346087307398354c15a60c6b04358218c15860ca293ccc38b413461fff17d483f74107a0a3d06938225c196e086f058f83afc1afe0f7f07d182fe478d20d5304a983f4c18160d4b12b48200442320d811d8c8a004140e0beb05bd8d00412bd3b1986388a7a412be35e91d0c83bc412c20af106c8833141fc208ce908cc232414c20ee9064c8e28418e53a1986388b1a4160a098515388258415320d91047983d4c18e6090b066582ba468d2080104c682584145a0d9106ea82084142135e9874d82fac16f6340094f4c20041c660933066982b4c14e60fab058583b2c1dd20ae90551823241b020a210610834a41e5208cf041782d1412be2c690582822941a8a08cd07e6834d411e9356985ea8f3024ad30b3904678221412c20a99047983d4c14660c7304858364415d2095904524f1a61ee626209634c95c46801346984ac8928248d3095b076d8f2c250d3096106c84c1a610360c1b047d8d0025f53087107168268c46520ee905748232469520d5307058232c1b562309065182a8c18da098307e58334c1cd62aa984318244c1c2608a5040483f326953080107168268c12a60d4b06e58360418da0a2106108340c16060af49994c2634196923298716821cc1ce60d5305698372c10d623090636484a617060cc905518b6241dd1262991148200274530c2b06c08274c1da52229877482ba411920ca906c0490a61c5a0baf04b78d4841c160d0b06a98334c1b96) (ReplayFast.packedGroup 6 0x294313a18a90419a637429fa1c354416a209b09ba1c3be4420527439d2083eaa76870e4104108360266872e951cb248d0e736233089ea1c24cc15a60ecb19844950e750634c09ca1cf5c41b9529439d20829ca62870acb1daa4850e192609649f21c287418d92e4384398e90c14e52643996a8d59274870d530669831ac159621549e21c254c11a60d5306698232c1cd621549821c21145c41204385bd88cd452212f8387168328c1146230907b68290a67070c7106d1832941d4a08c507a282d8c15e20bbd18d64860e1f8a0a25069288df4762926839e608ea0e1866093306a982b4c18d6307c9641c30cc12660d530569831ac1d962b549041c30cc12660d530569831ac1d96083510aa8217a4607096106044f40e11c224509681c370c75e1350384fa8c40a4a0708bd12604e40e1e520d2906a24c40e100a30fc9081c38b45d2a307113de8328c15d20ded10c64c80e19c2088506044f00e18e20bd5042f8a7f410e639e106a9825cc15e60885064783fa410fa2f3510e482bc41cfa0efd07a28253c62aa0fce94fec3ba41e922afd06478bbf67eca39e507e782d14129d2afd843e8872413322589050c4b3f61dfa0ed89a7ec200410a20f9105308fa5261fb0df5062f8fdf66882297c97bec201c120e0eeb060d838ec1b362e7091bec30cc12660d530569831ac161636e094bece5041259317d84268390c7f093e7d843e820d4745a09e1077088cb254fb3e4507b44c9f668fa0ecb0569824cc50f9347d85ea8cf8442a9387d858e8345250fb0bd510484c1f61d962154903ec2a144982085506044def617aa2bbc93dec3f2c1f5623bc95decefc46ce223bd974a82a8a7b7b0c85065e8278a6b7b0bd506b088f42737b0c37071c8917413122add1b1e8b774647a0d57043e8d87416ae0e2d192883c8412a60b53046983b4c1aa60f5306698274c186608cb06d5820cc1de60d730735830ac19460fe90636824746f220f1d044883d626c7b2e9506158274c1da63250991ecb7741c5a0cb119288228412a608d307698354c19a609d30699822cc1b560e6b061582a8c19463ddd9b2e831b25bbb32511aeec268c12a608d306a98334c1c1608cb06d5839ac1546315d06514ab761c5a09a3045c8355c1942325104508254c11a60ed306a98334c13a60d3304598382c11960dab0735830ac5d2a0aa306518d97418da315d87418218c6faa0e1307e64d97613460ac317a082b8c13060d8306718258415a20c08922ece67417b208b9059c8355c16ae098911f68c5b419a62e950719833cc185609d3076989676110a236c9ccec9fb41c32087d1b0e82d5c1fb2098904ce8aa72753b0be11e864aa7610020e2d04d18f7e47c3a32d5077482ba416520d2906368372c18560d5304e9822cc15560dab076982a8c1b020ac906a08390414860ae30671830227c3b0801140e838b26c3b0efd12f68280c13f60dfb0775827ac1db608db076c832941331281d99ea83ba415d20ded0764834a47d9127ed86ab830e41d1233ed99b68b7b247db0fcb174a8ab925bdb2e6d04ce8c7b24bdb09a514008a6c41db131ed8438838b413462ae5196a8fd9419a6325905058342c1cd60c6d04428372c179608a506a983d4c1b562d1505518218c7d0a0d091a0a4cdb6133a316c91b6c20045f2a2d6d84b0836441fc20a591f8a8360262db0e8917368cb5473c92e6d85ce8f2d26cdb09a307c58352c18d60f7504318260c1c692c6d862e884d268db3f010501491b6177a36749c36c2c6c1dd6097b1556481b61c6a08f49fd6c231412ca0985057883cc47a1a0eb105e888ab27b5b08630561831b26b5b088507d58334c1d1222c098d6c2b841c9a0e0906608aac26d5b0dc3065149ab618e20a0906f04aab6125a0e5d190448ab618e20b7b047d82fac18360e9b040d8acb2615b0c7105038241c17d60c1b06f58366c565b0841070882bc2465b0c71077e898b413f60eeb05758326c1db608410578838441b522c709316c397444113a2d9fe68d134509a0a03077582dec1dfa08dd07ad82fac6f120d5b154a4ff36125a09fb06fd83bac13d60aeb064d8256c1db60f3b04dd825ec100e08db10a68bd341dfa2acd07cc820a41cba096c9566c31c41b460ca505c283e141bb20af105b1836a417520acd064a82b525e9b092d06d18286446ea34e106cc82d8c1f920829067e82b341082096d044a82b52429b3a4d050c88dd41b320e1118984e93618e2091106888210415e20fc9133a4d13612f6080714008a136125a0a03054e8c8227f1b0ac115584be3612222f489bc6c86d41b45278d86388368c198a0ac505788326c1b360eeb060d827ec120e29310501486361e3a0c6c9f46c2734129a0de107aa49a36100209a316468218c11a232c89e46c2af41d312c8d84008268c581a0f4d07b08cb2410c5208d87e68232c1aa60dcb06358db2418da097d043148c361c520b209e86c3cc45a692d0d864683f326a1b0801046582b2c1aa60cd304a9829cc1b0208c90674498361c760d3b077583fac100e0bfb1bf84b03613460f4d0431831ac1aa608b306044803618e2092d109a8fbd26feb092d05de836f46f120c5d165a825b4118a082306bd895c413d60c871a7a487d618ba2a349f7ac2d7412da333504bd836141dd60965068383d14616a0af09a7ac31c4194a0985054982b3415e120f5864d8366c1dd60c1b04fd8341c120e28891bf848dd618e209fb06fd83bac13d60c9b04ad8236c15e20a1905c282e626ceb0d851444499d6170a0f989d3ac3d6c11b60eeb04f5825ec1bf63fd5047e8280a70eb28b505784a1d61ea20c08983ac31c41af60b7b04f582fac18b60a3b074d831a415e20f3105bc4b6d6110a08d107b083022736b0e8d07e6829d4406921b5862983e4c16c52eb59efc884a472b126b58438837c4131a0a8507828dc52796b33d5160a4b2d6125a0da306de82ef4436128b585b18c2d6177a094307268204a5e6b087d04f082e6443920efd050c4ccd66f1221c8919ac2fac1ab60c18969ac2b341511353584968368c12da))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc191eed8273c168a0efd04ec8a14c58d13ddb86388258445b6095306a9830cc11960d9105f083bc4131a0af107e683d141e623634916dc200418e23d5b06c882f841fc20d8107788263411a20c41046482bc47d560841067483cc446193d5b8638828cc1ea60cb3077882bc41e620eb104c68258450e9365b9af48d4024cb7225b073283a94174a2c68912dc90ac68013c5b9e558916c68b72dcb053b4916e60b60f9f142dc3b741ddd305b908d825fc174e0cef057f8315c2ffe0cdf05fc8966c14ca314a96cdc3f14144a281a92cdc26741eba0a5d1a008ab9412f60b7b066983bac17d60e3306b9833cc1a160e6b04fd8281c6ad230c1041f828d446360b3904e78e79410e60d5304a98b86a463724a106228b84c58d2081906c289884167a3334908dc986c1dba0e5e970dcd06c138a2a1a930dc906c1dba0ec6950dc200463d60c7307a9823cc5ad9341b844288faa483736eb1c0dc3b74115d281b98608e78446220c6b05358a4541aa60f5307b983bcc68d523eb84528e78446220e0b1cf28354c15e623aa98f5c2004675608c905308a9f26dd70c7106d183b7411be0d5f06f38267452fa2ae506bd82dec19a609eb05f5838cc1cd6085b074d8281c61823501113582a941672094f1cf28221473c20a4507e78f0d41de2096107b182bc41b223a9d05b1489ae64960dd51a818a90268d70801071689aac16520d2904b48e7241b020b6d138a49eae131a3bab84008b6d467573e95143448eae100208a5135588df45caa0d29062c8360414c20d909f55c31cc1ea60cb3118149aae100231c307b483f846c4122ab86a688b6279571fff04ff8229c1d2e09b707378327c177e0b7f06ff82d7c2ff20a0d1b158ccae18e20e651bc68201c140e0907077582fac18360b1b06f58366c5795362b9d15898ae48563c2a9d15c3a94174a0c6512b88f0ae125a095d066e825b248570c7104bd82dec11f60eeb05f58306c16360e9b040d8af2e17620fb104e882f4461012dcb876e83f5a6b970c7106fc8dbc273970e19043e83fa472120e7d077e8c554139d26cb9bb0831aa75970c4d04f083d526597087d1c288872279970f051d1a4b32e11460f6d06514932e1c5a0dcb1f2183e2c1c6a31009fa5c2f5478852f4b87168268c1d860dc3043183a0c18d9234b84968357415ba096c9aa5c268c145a358106164a52e1eba3e4a98a5c3d7418063e4b85fe87ff414ba21c89325ce58410593a4b87c8892445f61324b87778379c11be0e5f1b458217c6b160cdf040082f546a063c431d418b90c10a20f910730836041042099d05744d62e17263e8b174a8372c1aa60c33158a4fa2e52a635bc9745cd1b41935368b841a8d82c1d2609a507d28394c50020cdf04038301c1dd609eb07ad8276c58160e19043e826747816094f077e82fd45c160ee9057483d241c520f9906ec827841dc230ac9705ccf5465a9360b98a98388c17263333180583a1458153c0b85fa8aa7258170c8f04ce82fd47017316d17368c7b260173873064788fb419a60e3306798342c1cd6092d04ce8a54c18be0bf912b9837f41b7a0bbd120483a745efa09a306d182d8c182608630642822946ee6350104b2838ec1a760eeb07f5891a417f631729bb9c2a6c133609eb07f58276c16b60bf5060c8c5b474c5257390b98259441ea350098b9cb84c129d21738496824ec1a76260d04f583fac109a0b0705fd8204c14060d43054e8902270e70e19043e8a34c133a34d314a98317c5ba609fb06fd82fec1dd609eb07f58256c1db608db069d8b9c4125a34b3077e8be341bb20e29074e82ba448120d6d05fa8cb526967094f050c8e8441e920bf5154e83674173a232907b4837e412520fce9999c3114194a0ea512a9821f451a60da304ce8a54c18be34d316e9827ec1bf60eeb04f58256c1f3608db075d82c1c57a60a19077e82b144f1a0b6304f08d62472aa0bb518214af4e18e20da305cc8278467112dd384968280c6fe20efd054e8213448120fed06a18204c1a0e0887077583fac12b60adb050c8e84269a7092d04038fd4c1c0d28d384968326c13363f53877583fac1eb609fb05ad8280c1dfa0a9d050c890241fda3a1092a9c323c488a23ec94a9c3fd472c93153866f887d458da2c13064788e4c70a6245304ce8bbf244a70c7106d1823141e8a38749229c5fe45ce1385386528814a50a70d1104c282bc240a7099d14be82ba473ca0d7b05bd838a442c6094e91c9c21cc18e60a730bfc8354c1ea60cd30635823cc1c660d0b18608267452fa0b5d062e825ec1af60b7b0775827ac17d60f5b04fd8316c13b60d5b0503830646a023b15110982c14194a39e117098253c1dfa0ed915088e4246fea0a689709c268c128a086307b18aa8c167a37f09109c2594188a3c029609c21f474ea30e30439829cc1aa60cd3063582b2c618217f91a808268c133a297d05ae8317412f60b7b1c848de241dd60beb077e83d8c1f0a0d0706ad8253c10c6257118be825141e9a0c5f04c68f00c105930e39bb1827ec1dd6097b14be4dd8e14060b5d19b183e146f11336384ce8a5f41dd20b7b1c8483d2417d60efd18c48e84242c709eb05f58276c1ab60c19167e4e98e59fa094e9531c2b8415e13263851c820e4191e3e7d04a74d18e1a220af09231c38b413ca0f6d065a4c18e57e230d89031c3594118e0ae706eb834bc103e0c1f048f8347c1d3e26230577826741dba340106ee82e7c11ee396505f78203475470bf91a204aa8e110a096113108b08c11492ca386388368c1ec6342304c183a3416c60d4d065a833f41c960f5305d58228c1de20cc3057883b14152525238746832d272470bef04d18cc2411960d53191182e8c6281262385c982e7c1dba0aee9911c268c18d6312516644b08e14b20d909a11c3a341306264107e64a08e1c5a09a304a98234c1da60d5306698274c1b560e6b06158ba5415460ca305c18260c7b5929c385c1831b263870f6906ac834641232237d06c849b0e64fa0bd513418343a65870ef707fb8283c64e22683073b4930e7286) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf10420830a47fe135cf84008268c3ffe278f05ea8943c6f1e0e891b388efc4628628e106698232c19960a8b042583d2c12560d5307a9838d41b160b8b18a78328c1146384f042e8932c171a2d0305d18238c1b2a38c11e8a4c53e1c5a09a307618370c5e960863063682a8c1b1a0b6d04768935418a9344f86e18a13c18d9384f9665838b2509f09a307618bd2c10c60f3d1fd84de3e1d123b7693c7c2a3417aa2e8e95c7c7ffc5d2a0ca90474832741fb20f7c92c7c38b4149608cb06d58efdc1f993e8f90fb8ba525d1f0e2d04d187ffc4a1e0e891b388efc4628628e11ebb8334c11960ccb07a58354c1ea60b8b05958f43c5e960f6d04c18e03c18d93d0f845183b0c1b86210e9287c31ac1aa608cb07448a382421f09a3043183a241c5a36711df88a3847aee0c6d066582db41ea60b6b12604e03e10c60a1d07a68c4045bee0b35075e835841aa93bf7845182a8c183a0e751231831b25bef0fcd07ba8332c1e6a0f5306598c80a43ef09a306e583f2c1aa60cd30465836ac1cd60fcd07a68218c150a0983163b8228a51ef373705468e75c4f7a0cd3055983dac40f93b77906a8ba54706d337787d482c8246ef09891c5b4f5de151a306296bbc3fd4786d35778fff8895c1bfd39779ccb82bfa52ef0da304498850a42ef0b1b0775825ec680136779fa58c9424cef399705d34e9de1bea2277045f4c9de101a22779a208d00278ef32511ba14b1de1d1a24769a3bce65c2ffd24778400838b411160a4b0465835ac66120fcd04f1839d4196a0eb505a082bb41f2a0be49adbc24b43ffe094905a482adc136e08771d5b8dade17ea345a935bc2b145ac93ab7915b8f2dc186a0fd6915bc2e4c68b53cb787eb8c2dc1df239bd1c5bc2f547e962c36985bc3b7414ed20b787168268c1b8635249b9bc2a34130639d69d9bc3d8c1d1a37f1059e893027a6f293705c983f5c4a6f1fff121b82d7a526f0bd5109b4c4de1b1a24c0909bc7ffc4c6e0b5e971bc7ffc66ae0f26931bc3f5c158e09e71e218b0dc486d3c3785468df5a586f0e3919288930a486f3997066f4e0de77e22bbd14708328c11962f0117a54df5e145a08cb05658354c19a60dcb07d58ba5460c535d784f983fcc692d39d784d18b35c10c621d7876183d341f9a08cb05658354c19a60dcb07d58ba5419452cd78635839ac1aa60cd306d583f2c6eae2e951b564bd5e1ce208709babc38b41f9629c313de4ad5e1df2235699abce65c1b4d2357871c82e4418660e3304998354c19a60ad306e5831ac1f5627bd07658ba5454af354b06514c95e13123996912bc7ffc732e0c9f142b4d15e1912371105908210250af1fff040282d7c68823c2a97cbc20145b2e3597075282e944ae21fff1e1582d7a5b2f0c651acbc7ffc4c560b5e9ccbc394c50b6219698cbc30e4592d2197924383b74762d2e97875a82ad410860be49d4bc38b419ea387d047a48a5e17aa0be69e4bc2f544a852c97870c8eb1a692f0eb906bc4925e19960ecb07a982b4c196609331b8b4bc5e17aa08369b8bcd2c47a0637d09d8bc845c462d2b1787228218a662f0e6b10e348c5e1cbe08af06f38237c1d8e0c5f0402830347ef92117846f8277418ba0b5d14be825ec1af60b7b047d83bac13d60beb060d82c6c1c760d07064383a6c140e081b079783d7c1cbe09e705638257c4bce0e3915a04979e15ee0df5052f85fe415de08af06f383b1c17ae392715b38fb1c64a230e707e2828941a4a237d18e38c92a61cf3d4307c88d3046a02085f11a1820d46b4d2b6784d18368c1daa0dd505ea8217c6a0235a719288254c11a60d5306698232c1cd630c113d38329468ce086306098980268cf0da307b183a3416c6378907e68353415260ea3121549e9e12ca0c451ad38c94411a60cd307358a69a6b4f324b047c8f3ec1f9d29a784d18368c714e0b63199a8304c118a087d043183f3c191e0c85047c8eb1c462232509c53c268c1b460c6307b182ef46a6a0863073e83d346a4e0d53046583f34191a20c89a93cdb241f8639c69c93c31c418ca0aa5045c82ce4191e094f1d638c94412a608d31f638354c19a60a9104598382c1cd6088518608eb841f9e35cb075183bc4131a0c0905788c1d41ea229889ae3c218c1e9a22d89ce3c894c1f9d29c7873e83c4a638f3a4b04004871e618231429f63c234c7caa38d49b63cb5547a8634fc9d63c39a4518d2ac784d183d3410c6268d063583f841aa60c3306c84a31e3ffe0bf917a38d16c136d2f478fff893ec668e09ff076e8237a668f2d471e5548d1e141a332a9ea3c7ffc16bd2d47872982584588e0ed5061a83bbc1cbe08af10c182144548e09f516414a91e1abe0de707638c3f441052c479e4383b741dde0e5f06af822bc18ba0b5d14be825ec16f60eeb05f582c6c15f60e9b12c38f58465f52587967d8f16c129e0ec7047c82ce41f9e0b45077e895c443920d851bfa829f2790f08591c0d8e21c490f0edd06af4e21e125a099d076e8317416ba0eef04b6825ec1af60b7b0775827ac17d6091b058d82cec15760c5b051d836ec1d360e5f07888d3ec640e2cfb1eb04c81e65f609f5060683a8c4d863c5b07638217c11f2350107e78f3ec154a08030bfe8ebec16f20e2906348270417020d21049083ac46a1a0e15056a89ab455620d4d16864ebee11620ef1183a4cbee1d8e350112154f3ee6fea200c967dc28341bcd34fb86928b66a49f708010fff83e7c12fe0ba706ff833bc15fe0c570bff8f16c19be0d250412823e4145e3d3b063282ce4139e3dbb05ea8d5a416c226cb193e830cc1466093317d08354c1ea60ad306c5832cc17160ecb06ca88eec61c22a2106e68302416820a5491ddc2e344c953dbb841f828d412c2099d1a008896c152a17fd04bd835ec16f608fb04fa820341dd609eb05f58306c117e0b1b070d836ec1d36081b116d8254c1aa60c3304658364417c222ab056a4f4ee6cb6225b04fa82034117e314b06388d7a4133a3401054a825ec1af60b7b047d83bac13d60beb060d82c6c1c36085b04ed8356c1036) (ReplayFast.packedGroup 6 0xa41131a51a86e142099d389082bdc6802365b04bd83bac163658a104fb8cc5c66120cd3046583eac1aa60c6b1b3f56286101a2f1eb450ceadc1cad48a185658cc22e1430e693de05428613160b4b05f283454a6425b20b790c20041c5a0b95181f8efc45c860e491aff56c86134608a306da83b0c7401532184d18260c1246086307a683bd2da4309a306d18330c1d86086307b182d8c118a0cfd1a7a8b1a2e2430e3924608b0dc12a608d307698354c19a609d30465839ac18562e9528e056886103e7bc0b510c33e41b9e722184e68e1b41bba2aad04bd82dec11f60eeb05f58306c18f60e9b040d8d404ab8235caa410c7ffc7ebe0a96a810c827c53856021843e83bf472117fc186c382d1c118e0c27069391f04138d67c1946f9ef028f830bf5181f5ef065a6263c0ade0c3a3449816bc186ee894da97830f79071282094d48163c1ad209f70287830ddd042f5f7061bba1ff93a60953041ebe49c0aae0c93bc1c1965c184d187ffc19320f19077182af293832537071198702a3832a57055158706133a2aad04bd82dec1dd60beb063d83a6c6a025cc1062f8c50c19a60fab3160833e4f98162c1865182f0cf98324ef07e757306126a09cd0706890aae9830b93129b5530613ea253707fa8b2c2f183095317aa8234ad183395906c7523061b56365113a15430610023d431c6a8c94452860f91042882ba476860ee8b3a0c26741945474184c482fd4f4820ef904af826746802097b05bd823ec1dd60beb060d82c6c1d36081b071c82f546a023bf1065182f0c105e35cb0406838fc151a0a2d1ea18232c1aa6095319288d302f4830ff72d20c377412bd6a41865887ffc8f0209f53e208dadc136d7c418fff99104b0820e6f05fa95106732e0ceeb220c7ffc114e0bf5133b561063ffe4041054b836fcee020e2320c05010617ea34771cbb8e65c1f3e0c5704bf8e9dc19bd47818400821c43ffe6581054083a0416e20f7107d382a5c132e758126c0ce65c10ad758187119560617aa303eb2c0c7ffcc3020d3706df8ba7c1df20df728c0c377414bd618185ea92a0283031fff077f83c9c114e0e97075b826dc14de0e6f044f8327c177e309ea540c24b4e402379f19ff9c404fa0277012840825241a920b4904c383b5c1bae0b37055b83edc10ee3ab6a840cb8dc6d3e39971e2182e7c9e016f019b3b8f25a9e0332511e4b5dc063ffe09ff074b826dc1cde0c9f05df82dfc1bfe0b5f050688d1c5f2d7d018fff994041dfe0f27044f8c4bca2016501a3008b8dc6d3e3997288082e7c625d71018fff8817aa2031fff3300827fc1d2e09b7073782efc16fe2b9f06ff59806b4024601853b827741cad5a019ccb9a8064a6e0ddd04875c80610020e2d071183be4c8020e49046b836dc77e22e431aff590063ffe2fff28008c0fc1dfe0a0f06ee83d7aa0031fff044f82bbc1bba08f697ffc7ffc14de0b7706ee83cba57ff399705cf4cffe3ffe0f89075b8e65c18ed35ff8400838b43ffe098107c48212418920a4906c38219c19ae09d7049b822dc1d6e0bb7048082204195a0dad14708943c662e0ccb066983d4c16660f3305f98202c10960f4b0495826ac196608f319df824d44cfe099d1b3fcf1941345267f877c833e414ae0f5706ee82734555a097b05bd823ec1dd60beb060d82c6c18f60e9b040d838346a0235ca99dfc28dc1c6a0cb11f5f83de41df20cf9052b83d5c1972239e9f5fcc4fc527e0a570ffc882fc787e0f0504388268c1b720d8305388218c1a620f4d1db8482fe15a2333f139f88e7c1ead273f85e18be0c1b1a3090999fc268c3ffe2a3f07618218c15c6085d05514a4fe1cd23a3e989fc2f641172095705b083c64138a28449d1fc2674507d2a3f84d18228c15c62f829e1fc268c178608a3073c8360c562d283f91d8823a2607f1fff1def826dc1fae26ef06ee8395a77bf1fff10ef83c9c114e0a97074b839bc193e0bbf13778c77e7e3e0c0e90efc9b7c1d8e26ef06ee8211a4dbf2f5f07348fd7c79be22df86ee8379a79bf24df06ee83bba69bf3501178f4937e5a6230df146fc3774115d30df86ee82b1c7e3d3f5f86ee8279a5ebf2d5f13778299c101e0bf7070783ddc19ee355e96afcf4dc15ed355f962f8997c1ef20e250412827e41df20cf906338adba4cbf35cf06338b5dc102e225f840682fe444ed2c5f8400821c413420da115ab83e1a60bf098304514817e15ae0a6f1ccb823ba6f3f1fff07c0899dc114d2b9f8fff8e67c1a7d239f9277839941d4a0ba512b88aab2733f0c0d1abb4a67e17ea0bd513774867e151a3e8f168f4ba7e732e0e7e9b4fce65c17fd269f9ccb833fa753f325704bf4aa7e732e097e994fce65c1972090e9e4fc2fdc1eee0cf71b8f4927e46ee08469c4fc3bac12f6234a984fc3de46e3d209f98f88268a7e3f1ff91b8f4bc7e17f22d809b8fc7ffc19623aef05bf82fd41abe0bd517774b47e10020e2d04d182a3451ee2823166b8dcdc73ae21f710eb82a8c4f7a258f180a82eac19a60d5307a982acc15960cab07b5828ac1b660e4b07e68c4dc7b7a0ee307ca83cf469de0cb506368f40c19a20a7506c083724571d2eef937783774101d26ef877c8de3a75df322f071282494104a0ef9067c8adba69df344f0716493be10622aad06388368c12f60b7b161783bac17d60b4319784adbe17ea080112978f1bc197232e1045c82f547e9632c305b08ea0c51c234b10665836041ea60a4106598d6ba78df25af070782bdc1aee340104bd82dec11f60eeb05f58306c16360e9b040d8d4046b96080d1897827da6b5f0b8d0604496be535e39af86ee8237a535f0c7106d1827341bba0fcf1556825ec16f608fb077582fac18360b1b071d831ec1d360a07040d8d4046b9628010706820c41d622c2f079882d0c15e20b6304c289dc24a5f1fff05af8b8bc625f0a8d05ea8e8bc51c12e2f8fff834fc4c5f080d10984e8be792e0d61124b4c8be17ea35ce9117c328c5e960aa29617c31c412f60b7b047d83bac17d60c1b058d82f6c1d36081b075883cc41162)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c705738307c8d120aef18348d96c133a340118a5825ec1af60b7b1af483bac13d60beb058d8321c140e6f8925c482a546b960bcf2c9891e2417dd6f89840a83a5417de35cb05e791e2617862ca3065188dc462014b89a34482bbc60d2099d1a008c52c12f60d7b05bd8d7a41dd609eb05f5822ec190e0a0704ca820346cb60bef16518c88c1aa60dab065182f0c179e0bf93c0451a261ef20ef9067c823dce4420bceb944c24b4b4120ce5057283b94198e0ee7070f83bbcf1120ddd077c833daf1130bf904ce8377419ee457107f7820341c72099524f0822ec64a20eeb1e8083fbc101a7d0904ce8e02c111e2a9d043e8393c1dfa7108be84ca0041062099d1c058223c553a0e4f06d1821f41d0a218913068a822e2130c7104038301c120e0eeb04f58306c15760dbb06cd8eb2c68c60cd4bd04c3a3444e15a09baf883de41df20cf92e048e4c4c5627c09916f8a6bab8130847053382fdc1aee0af73204cc1a46cb6780986388368c6802314b04bd835ec16f635e90775827ac17d60b1b05cd838ec1576085b0503937c416c60d8512b883d1467060af104208274411620eb0a6f8cfeb418e175f1bcf89e9c2abe30e75065a597c613460b13116c5e7c691e20e5f2b785a7c61c5a0953046983b4c1aa60cd304e9836ac1cd60c2b281082a8aade3697104ce9ebc28de30e4b06da5ebc615ee4d7106d582eac1f560d5307a98334c18d60b6b05658268c555a097b05bd83bac17d609fb0503975c291e309a304ce837746802097b05bd83bac17d609fb0503915c417ee4d7106d582eac1f560d5307a98334c18d60b6b0565975c66b8e09831d9b535c619460aa306e182e0c82e1457194119e5c61c72325114a95a5c61cd249719411838e464a24de0b0b8c26347d1d417187169fa4418da0dcb07e58354c19a60dab07358d9faf4e30c7106d1951c41e1a088d051f8397c102a080d2e38cd00412f60eeb05dd8aec2a8e342b129589aac415ee0de7062f826741cba2aad04bd835ec16f60eeb04f582fac143609fb06838276c1d360d5b05038a00464c661b1060c8323c18e241b1165a837f4cb627eb104a7596c63ff249b11ad682914e4420fcea4d8c328c1786239f07e7586c610fa41b192368dfc2fd630ac5135b82764408609e906888285415e20c31057083b02d5630ddd04fb8299cb26152b1842398ac61bba0ec6a158c31c41cd2099d2f9883e8410c20bc707638d004102a097b077582aec16aa087d0623830e4f262380aaf98c38e48a6249e119288c92c68020f5d052e8c52c12f60b7b077582fac1a0e0a071c058aa74aa62593119658399aaa630e8f301082d3a8a630dd532b05e4c693c23250ac98cd96c6802097b077582c6cb141613184069e8c282630bd5056f5f8c61c72352117ca8ae546ca20e0aab18ce65c18ad66318496829b468ed7a3185fc8996ab463092d04a483524169208773450588c612a608d307698354c19a609d306d5839ac1856222ea218c232c15960d5306698372c18d60fab1bab8ba54413d7fd185ea83754f7a2098f07a782fdc1df247d1a4f094382f7a30e2d35f08cb8412ee0e0f053382bdcf7220dc5041282be419f2327706bb827dcaaa20d2d05c1826341c5a60d1356883b0c1e9a0fcd066582b2c1ea60cd3047983eac16460b6d06768cc52d5a3080104d187ffc10c60c6b0535839ac1aa60f530669830cc116608cb0779822ac11a60fcd1dd5835f49aa2268cb068c200413461fff05d1822f413c60d6b05b5823ac1aa60f5304e98254c15e60f2b051983acc1afa2db51dd5836049aa3089105e083362aaa30e2d04c6945441a460dc3105b831b440122476a8a8d114413065e5104ce82c8abca30c7106d582eac1f560d5307a98334c12a60cb33df082a441de20c0907a88d00412f60b7b077582fac16360e9b1e00591461e120eb0a228c200413461fff33c883d344d1a086304b08300418d60d5304d983dcc1a5609c91e4659e461c5a208d04d15ee46ed220953046983b4c1aa60cd304e98292c11960dab0735830accb22327704fb596461c5a09a31b3f826341f9a641107a6831b410c60dc3182f5fa461c5a1fff06368e1c410b9769186588c9dc13ee099d3d48da4441522080107169ac4419460dab05d583eac1aa60f530669828ac19660db3047982cac1596098d07e68b6d41e9a37d129888d6b4110a0fc105e0834b418120c9d066883964139265c0b588c3b0c1b86098d2988c38b4134630d910fb836ac17560c6d06a983d4c17060c6b05b58940c10c56911bdf08334c1296092b07d59d84415460ca305c18260c416d7611871687ffc131a6411042e8370c143a081d04518260cb822088504b08ab1ab8230fcd04658354c6cda09451b64590461c5a09a31c2782e0c11da0b6d0761832d41cea0fcd04658332c1aa60f53063582dac10c60c8504f15ef861c660ab313d55af861df249e1192891784bbc2084f287083b3abbc355e12cf0937866686098d10fb5578667da0e67193b51786191e50e104a7567861d1e50e105a75278612a608d307698354c19a609d306d5839ac18562e95111755b861c5a0f7705878293c1df250e104a98234c1da60d5306698274c1a6608b306d5839ac18562e951c058d77415460ca30650822847bb950e199288e02c47da0cd30719833cc4b394f61a3b096d84a882656107bb51d86553e656105fb56d8686c23997194f8313c632e78c1192850d861c466561070791584607e0ef6bab0c39945d163500b2b0c3be4e2414561a9d083de41c4a0dc5077c833e487425a610632832e4167232e104bb9e98413ee0af704068896af4c338d538d056986e1420d77057b8d96c662e0cd307d592e8413ee330904658354c18d60ceb04d1826746296340107ae829746bd20d7b05bd827ac17d60c8705039b4841646098304318304c1e9a29c71a9a52e86101a3c111a0054e86fb42712121d0c8b7c14cd7da1a35082f6410ca0cb9059c9c48465c209773c6082bdc64ee09f738d0cf50c6d8e3309066583d4c1966096104008d2c41b02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ef9853b83be4dc520e56ab7cc388c5b963996a37ccc944632d7af984c48200410e21fff30bc82a041d020a510728825441f4e0b17054b8265c1c020f0126c0915e4452e0b95307c8fd7c18cd60f986ea8b35ca6f2367f06d582eac1aa60f5307458352c19160e4b1d4b82f345d2e39d6a9bcc36745d2a0b9d06e582f2c1aa60f5304458292c1b5650a0a2bcd65e4f2f348210633565e688620a2d061683a3459ae34d4b0bcc38b413461fff3ce4996e41f5a086d04818340c16060ca7075382e5c1f6e0b6f04cf823fc1e5a0ead077f8da7c46120dab05d583eac1aa60f5306698254c1d160d4b06458392cd77257b927dc832e4ef714fb9b8509dee664a20a0eabdcd6ee4e1420a0f071c8a902b7730bd913a15aee617aa080106ea9f6e418020be519945f6e610020d81068a83dd4179a08d1075a596e610020e2d0fff99ae41f12084906248361c10ce0cd704eb824dc1e6e08b7075b9352467fd66b98fff947646f3e42b906ff82014ee0172b984c689ad4181162b985068f51a8573345b2a208aa7c4a6e0c35225c5d2e6653e67c10487592e6130e2e36a25cc2fe468b6269f1cbb8b8dc732e2bff2b1883e7cd782090f3b9c9c764107d773984d1827344a6e6c3905ec831941b4a0ab9045c82ce4189e09cf18cb8c9449ec20953046982a441aa60cd30459839ac1eba340104018896c12f60e9507758246c17b60abb053d85fec9bb209c504a28218c1ec60ef11d1a8fa34129a08c307a8904a418f16c399834838e4529635e907ae829746802097b06bd82dec1dd609eb05f582e6c1eb60e3b070d87fec190e0d5b05038d96c44b67809054a8288cd6b2096506229d764189e3197192893766110a2310baecc31c45e6a3549157e82bc469ca0a291a2b5276613ba5a30b8ecc38e4de0151d987168268c3ffe0e23312c82eb41fba083d061e828f41c4e0d27044b832dc10de0b1f075f835fc165a474104ef969041fee5b5905ec822e416720d8f046782674d182325128608254c16a60a9104488354c1ea60f7307798a282ceb30eb107dc822c413715b5985fc98d62d6b30da306c282d8c19fa34f4b1acc257c60d20a35071c8d96c133a314b07ae829746802097b05bd83bac17d60f5b071d8356cf012082f05e18328c1b56086b06a982b4c12a60e73192883ba4d1820f4907428abf2c4b30cb117ab820041c5a1fff2c4c82d941eca08e5046382b9c1bae0d2f060f8347c113e08ad294c8e48c1daa6a9905e182f3cf5320a8304c18c88c1aa60f730525834ac8732639985ea9ca62873308710fff82f6418ca0da5045c8818c1e1e0bd5054882af4131a0ab506f883d441d320f49063c82f6c1fb60eeb04f58326c1e362a0107585ea668532099d05515aa661bf20bc305e75ca66ae9209eea94cd52641146429986d582eac1aa60f5319118392c4a45549984c18c4041aa60dab33a0562663ffe48a9045383a5c136e0e6f064f82efc16fe471905ca9bc8413aa219f18ef51c663ffe44a9060787fe4863248a1066983eacd7d1431984d183754855241e905e283094132208390648828e4d7d20dab05d583eac1aa60f5306698254c1ba60bb304f983fcc1b960c6b06598392c16560b6b068582b2c9fd235c70400838b43ffe098307469e8241f9a09bd069682bb41b6a0cb51cda9332411a20975075c8360412f20ea9071053fa613460dc305e183b0c5e96417125f48218ad7d3099d26b852fa610020e8d163b83f341aa60b7506ba8254c1ba60bb306359faa41d52367f071082eac1b020f5306f2823448de141e987168268c133a69f126b8836ac17560fab06a983d4c19a6097305798302c1b960f2b0635832cc1be60c8b072582cac16d60e33068582b2c9ed20dc307618bd2c82e20863074696f041f9a0aed2af853da61c5a09a30fff9fea41a5a0b83373482164c9520f8f07f48d71c10020e2d04d187ffc17460e8d2de0835f4167a0aed06da823441b020e8505e483f8461120f59071482fa2dcd308010438838b413461fff05be9c1a417460e8d2de083f341dc60aed0466822941b6a0cb506a28334413e208d104ba836046bae082105e083642e0d309a3043183d34cbe236c8bfd4c268c82e265a91ae38200413461fff05d18260c1d1a5bc107e683b8c137a08cd04528b6d41a8a0d81049882aa4ad9235d6b2d4c7ffcc95209bd24d48260cb78149a984d18218c1e9a65f104be8db22fd530e2d04d1830741d867e910431823b416da0e8d07e6839d4196a24c104a58334c1ed542a98fff82f641e720d3907c782b3c133a64a9b4f89ea4289532823071c8c944c2e22eb4a454da8a4ed925e29339495ca4de524971077b5bca6106a728924b883ddaae534971040759ca61cd25b293d94c37741abd5b298638954a48652452906789d7c4138d4329876a820d41dbe0caf04e383f9cc78155298597924a41bdd4529b894831c411e20fe72494c20d4ae917129b3e083b5451be7e28a094c23047f197e29baf890f02bc534e293714c37741fad4e298496825241a920b49076b82cdc156e68a0b514c2f6418ca0865065c822e4167240292a148395c16ae45c906ab550a6f0520cf704239bf22f053282328149bf241c8e50e10623540a6111e50e10727500a614ce096722e48399adf935bc923e482a3c1a9e45c9077b51f26793e37371bde56f26a792080f05c791724199d53c9b6e483ddcbb927dc9851a82bdabb937fd127b05b726504645e1051a93d84adc27fd0a2e4ca08ca1c179c9849687ffc14da0e03055382edc1d3e0f7f04ff8d1dc8992322f07ef5db2617aa6f20ab64c38b413464cc904e28391410c6098d0668893041f9a0bb906da8eae41dda0be4a664c3c1419a208a507488f32a8993099d1cd78383c17f20e39046f92784f2e232511c058213c1d0a3d48a7a4c3be4735e0e0eaba4c20041c5a7e490424831241b0e086704eb824dc9a920f79077c833e4f8120a56a6a4c2f5c133a2341071c823a410e60e7306a982b4c18d6086b2c988d9fc146d7e498400838b4e5120d6505b283d9411ca) (ReplayFast.packedGroup 6 0x489504575d4d68bca4055057b8211c1eee0a67112f827da926b0da30fff8298c1cc609a704ff978d6125a463506a49d8d61fae0ddd1adb8395a8c6b6655261a970d411be0ddd280a82e4c1c1e0ef905fa91322b86b5015374a83f7a986b092d06d191794a02a7ed5071e824f41a7a093f32ea900d4dd2a0ddea01ac357ca02a0b93040683774146a080f3ab0826741df20bf53118838e464a22e0b1c0583ba4171e0f4905fc820c41d0a20491d0859756a02a0bd9065c822e41672080f05c78333c1df20bf52eaa5fb5689aa45e5280a8388c17264055356a8fc7c15be225f042f5ab56a02a62d505fa8b57c10bd62d5a2f2940541c460b93202a8897c15be0bf520988ef7a89ab45e5280a82e4c80aa6755112f8377413ee0ef9071c98454f02a49e1045c82ce4b3c16755a6aa82f64197208b9059c82bdca02a0ef906478253cc22a5d55a80a82e4c8fa14d55a80a985541df2501505c9925541daa6115389052556a02a0e2305c995952c2ab5015071182e4c80aa0af7385083b54acab0bf52ba4599568bca0c9707cb8305c87425015202a83be41bce080d382a828d4c8aa0c650432885dcd7c96455a2f2940541c460b93202a8958485617055a80a82e4c533e0fe6a02ac24b43ffe0d65073683d1c19ce09d704978287c163e0f1f064f8267c1b3e0989280a9a65417b20cb9045c82ce419ee0ef905fa94054172649e128145a6561dde519506ee833daa32b5015071182e4cc22a23772a945ba5617ea4914a74ac7ffc8bca0c51074383e9c16ce0ce7070b83c5c152e0d97040b9d25410ca6c94ae4ac2e5492296c95993b8279a992b0cb93a4ad84c413cd5495a24a834bc44bd4495ac4a836bc44bd5895a44a82dbcc2614895a04a82034f4620ddd07bb50256a02a0ef904c4831c41b4650152c98824141a0a0e3905fa94054172649e11928940541726099d1a008b82c70160d7b05748aa7413d60e2905278276c59f94915a80a8388c17265580b08ac2fd4a029411586388368c8bca090d078682234126e0b3704d78307c1c3e0ebf04df831fc14fe0a3f072f820341bba0bf72a0a82054b8e15415a80a82e4c533e0edebc0ad1794a02a0e2305c9828d4f4e150158fff9179497ca09ff045383a5c136e0e6f05df82dfc1a7e0dff04c48e67ad7cb3f43063852f9668b63a9f22f28c95c117e17ff057f833bc1f3e0c57066f82e9c44bd45e5849a837d43ffe65a5074982e4c1f8a0a25069282c941e4a379f19ff992e4e2025ce507d383b5c1bae0d37059b832dc156e09b707db9276414ed5ce58fff99994a9ca269f06bf55396daca7365331893604732e2e9f2b188da7c57fe3ec707cf8e78446fa30c13a5c831ac1aa60801192882144133a0ee9194a88652e6cb1fff04ff83a5c1cde0c9f05df9a992dacb1fff076a945941dfe09ff054b83a5c1cde089f064f82efcf4c95165b31893604732e2a9f2b188da7c57fe544107cf9c992cccb1fff1cbb82dfaf4cb1fff39329a9961bfe62b917cb5c996732e2e9f1cf088c4461820a6b04b583d4c15a60ef305b99a194121e0ddd066f5a19619be3e212032822e48df20c4ea032cc944632e099d1a0083d7414ba0c4f0774825ec16f6365b1ce5821f41e920eeb05f5828bc666a0f5b071d8356c1bf20f85157e5969610e209a30fff95294180a0a0507028251c168e0d6707b38235c15ae0e2f0497826bc175e0faf0537825bc1ade74a5071182624f94a7e3117ff5f2961ef20ef905bb832e4d44174a584c49c402a94b087104d187ffcba4a0d0d058683f1c142e0e37069b8207c197e0dbf07df826245d3e0fcd046582b2c1aa60cd304a98372c14e60fab28c0837dc67623c76ae92c7ffcf5f20f790712824941b8a08252122827fc114e0e9704db839bc193e0bbf06bf82dfc8b0a0bdf3b8087ffc1c460ef9067c8303c185e4dc50632836947a8e6bc506f488d2c12f60d7b05bd83dec11f6242b0775827ac17d60feb060d8286c17b60e1b074d8376c103667c525e299d64108167c586388305417a20c2924e25af16713e0b1aa5e2c31c4156209d105e882bc410820e11078a8cdda9b8b1fff078882d7c1faa7b4504d283e941cca61c4a4e2c3ac41d820f311531587161b46234b056e8357412f60d7b05bd823ec48560eeb04f582fac18360e9505ed838ec157617fb051d87fec140e081b386282d8c1186297733a28210417a20c29063c5c3161b460c6306f182f8c1fc60c2307aa99d1410820bd11fa459d1611620fa905bc5ed1618e20da304e688d2c1aba097b06bd82dec11f60eeb04f582fac18360b1b071d8346c10b60dbb073d83bec1d360a07040d8d4046b964df1054a82d8c1b0a096505a283d1413fa0af107668274415aa0eb1045882c42848b092d2622829b49e923476a622c368cf70a0d6304138289c1c2e0d17059b8387c1d7e09bf063f8aa7c8b0a0e23077c83b7c17ee0cb933e083b54ae917b85ab7c9bbe49b0a0fdd0693821bc163e0cff077c833e4e80a0ff6a6c2d561410ae7984aac2c3be4f2f27984a2c2c2e5497817985b8c2951041df228df07bb5c616f40a0bff1bcf8cffcc9720aff05cf83e7c18ae6a010734823e4145e2537061a9b81418ca08b9059c8313c139e24fb19288d9dc11420f2106b482da4b6c2095305a982a4411220d5307a9822cc1ee6088b05258232c15560ef3074c833641cfa0c711a008896c12f60d7b05bd82a541dd609eb05f582c6c1b760e9b04c683f341a9a0f4d134682b54117a0be507789cae415e20f5132285b8168c0a3ec719288f25cc812083ea302d90247c417a05877c833e4840a0ea704cf823fce80a0a0ea102d50141d420f473602c249c1f0e7405865c9f022a80b44053d948203a880b5bf9076a98014197208f737909f7241ded6005a7fc83594118e0ae72d10823da9ff36f21041a9ff041bde0ef707f39f702b7f36df93cfc8361c10ce09d7052b832e4c7825749178b5b7e61aca08c70573823dc1972639931e05e7e683f20c65065c822e416720cf704239772283f35749352090f041ded))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xef9067c91614b7ea0f81075083a1c164e084704e3832e4106a7288adfad40541c4640552afa9b0148bca40552f1a831441e2e0817264a8319aabeb092d06a48261c1f4e7634acfac26243ffe45e5274a96bd41d420a8704c38351c104e0927079382a9c1b8e0ac73d7ad015444bd5af58fff924d4f9ea0b87076b82cdcbc6a09b6be7ac7ffc8bca4eb5045383a5c1cde0bbf05bf834fc16be4d7505ec975d4181e1fff280a82e4c133a7b7507c7824e4159e49e119288aa72f6eb501505c99278464a223ed17368334c14160d0b2b3a575d61cd245e51317535d68bca65750734898bacaeb1fff280a82e4c181e507507c7830e493c2325111f68b9b419a60a0b068582674aceb0801043891794a02a0b93170582ba41dd22643046482f2c1056088506c083d4c15a608a5168a8308472060a2105a58312c1a12206ca83ac7ffc101a5fb52e4a82f7abf6b501505c9820541c72712124f083b5464a251b539da82674a76973b5a02a8ea8aa76b501505c98b82c1dd20f4905fc824b480aa3ce104ca82c541e2a096d042083a1418fa3688a8dac2bac1bd60eeb05f582c6c1d3634dea75ac368c822a7ab504b182c9cbc697ab5ab9a839a48bca501505c990154896a5e35047383abc115e4895071c822e4167256e0a25ac31c480aa0cf107639bcd4f02a0bd9045c82ce4188e5d5507235bcd6a02a0b93124f8271aae6b0c71202a9d4d419726335067883b1cf02a5c9504e358cd68bca40552f1a8239c1d5e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x498d07c48361c10ce0cd7049b822dc1d6e0bb7051b9ebd417ad498d8fff91794f51a08c705738375c1a5e0c1f068f8227c1d3e0bef3d7a82bbaf51b1fff22f299234180a0b4707b382b5c135e0faf0537835bc155e4055112f83cbac91b1fff22f294054fe1a0eff06df835fcb3ea0ef9171782d7afe1b45e5208a92c341fba0d27044b832dc10de0f7f071f9ebd412bd4b0da2f2954341c060ea705cb83edc16de08ff059f9ebd41ebd550da2f290434184e0917069b836bc157e087f061f9ebd414bd410dba0691794a02a7c0d06a382d9c11ce0ed7063783dbc1d5e59f5077c83ddc197240552a4a822baf81b440d05538365c13125e34ba06c31c419e209a72206d40541c460b932cfa83de4124a) (ReplayFast.packedGroup 0 0x501505fa87ffc8bca)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 116)) (b8 : f 8 = true) (b14 : f 14 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b116 : f 116 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 29, 65, 72, 87, 97, 131, 136, 153, 181, 193, 207, 214, 233] := by
    by_contra hno
    have : (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 29 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 131 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214 ||| 2 ^ 233).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h29 : (2 ^ 29 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h233 : (2 ^ 233 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h29, h65, h72, h87, h97, h131, h136, h153, h181, h193, h207, h214, h233]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 29/2=14 by decide, show 29%2=1 by decide] at ek; simp [b14] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek

end Packed32Bank.L0Data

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
theorem Packed32Bank.L0Proof : Packed32Bank.R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b116 : CertH5.Sinz.extAssign p w 116 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b14 b32 b36 b43 b48 b65 b68 b76 b90 b96 b103 b107 b116


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3683d6a0eb5035a0d5a82ad602b41cb5065a812d022d7005a0f9a83cd40e68366a0b3580cd074d41a6a05340935e01341e35071a818d068d4146b011a0e1a830d40868106b800d03ff43faa0fd407d50deac0ff817aa03d50eea06eaf81750675413aa01d41ed5076ac0da835aa0ad5016a0e6ae0cd404d5046a803507d541eab03aa0daa82d5406a83aabc1aa80aaa095500aa0f2a8395606541a55052a809507157062a022a8215400a83f2b07ca03ca86e541728072bf0eca06ca8165437f8332a0995806507a541d2a06941a95c17f8152a03fd014a0efe837f605fc19fd0e4a827f03257807f01254112a00941efd0f8ac1e280e2a1b15077e058ae03141d15068a81bf0145435fb048a008a878541c280c2be1a140afd050a808507054182b020a040a80bf439f8002b87f903f940fca1be40be501f2c3bc81bca05e50cf204f2f00f20f7283b940dc835ca0ae580b90739419ca04e408e5c01c83eca0f6503b20db2c16c806ca1d6506b202b2fe19640965067e8059079941ccb03320d328299404c838cb83190119410ca04fc00650fd2c11f81f4a07a50dd205d2f01d20ed2836940b48334a09a5806907a941d4a06a41aa5c1548054a1ca5065202528229600a41f25079281c906c97c1648064a1d25007e069281496092401250fbe83df0789707120312868940ef8144a022586df07094184a04240825e00241fc507e281f106f14178b01e20ee2837140b88338b8271007143d8a0ec40b7d81b106b14158a02c41cc5f80df03314098a08c41d7d0062c3e881e8a0d7d03a20da2e0b4403450ea2815f035140a8b0cbe0722819143488148bc0488388a0c4504be00be879f60e7c067d0222869f029f7013e0422871f4008818fa1f8583e1011f4370a087c007df0fde07de81ef43778177a03858761036140b0a198403bdc13083b7a0dbd02de00c2866f60e84068504de86a1006f787af03af40d7a0a8402850d5ec1578390a0c85015e0e5ee04840cbd025e82210021608bc1f050782802f01c17f86c107cf41e7a0b04073d0182c36783a0a0d0502820482e0b3c033d00828781074f40c0b0d0205028081438081a7bc18080a7a093d009e02028201600041e3d071e818f068f7051e0ffc808f438781ff207f986fe02fe407f21df80df9f061e02fc810f433f013f2083d800f07f741fba07dc01f9c37b817ba1ef901ee0eee83be60ddc05dd0cee827701be786be02be405f201dc1cf9067cc09f03dba08f9007c076ee1f780f79036e81de06de60b7803790ebc835e015e7e1978097900bc879e06b741cf3033c0d3c829e404f038f382b700b7418f204780879003cc3f701f721bb905dc01dcf0edc06dc816e4337013721cdd806e07ae41d7206b81ab9c157039720cb9066e026e812e608dc00dd045c87d7002e7c3e701e7207390d9c059c80ce61d380d39029c824e004e707ae0f1c81d741c700c721a3986d702d7406ba0a381d5de02381c3906ae8157030e40873041c001c87f641fb00fb386f602f6407b21dd80dd982570176433b209d8015dfc03b03db20ed90f2e036c839761ad8065d056c80b607367066c026c8236401b03eb20f59869701d6436b20b580a5de03581d5906ac81560256402b30f2c072c8196434b014b380960716418b204580859012ec38b800b20c5d022e042ef87e603e640f321b980b9901ccc3b301b320599002e0fcee0f9c079d0dce82e7006643d33074c034c86a6415300533c39301932049901ce044c802661d9c0d9d02ce86670267700ce0f8c83c640e303633058c018c87a741d380d3bf0d4e068c81464123002321e1983860186434320a9c0a19c053804321c9d064e0e0c81276089c0419040c800607fa783fa01fa437d20be803e9004ec3e381e3a071d06f402f4e1b1c19e904f4807a07ba4163b0774037486ba415d005d3e1ce80ce9018e813a023a401d30fb407b4874741a380ed3814702474023a1e1c0e1d030ec343812d201690f34050ef0734010e819a434d014d21c1d809a071a418d204680c1dc10d000d21fa9020e07d4c10380f521ba905d401d4ff876a036a40b5219a8001d04d4c03503d521fed03540d54e0d2805290494804a03fb40fdb0df605f680fb43bd81bdbc3450145202290e140614817b604280829001487f203f270cf604f6807b43dd81dda06ed86bb02bb437920bc803c9f0ee406e480bb40b90339209c9807207b241d921ac81cedc19d809da08ed0076056487db602c81cc907b68332013278232003243e920f4807490da4c169006921d4906a402a4e094801490f2481db06db60b6c036d0eb6839201927e1a480a490124871203124089304240024835b43f101f1386e202e2407121d880d8902c4c33101312018902b60f44f0cb60744825b402d80d121a8982a200a2439120c880489c3cd81cda08890336004487c260f0807090d8482c200c27c3a101a1205090d360484804261e08060905368682009b705040e36831b408d804121c09830201024101200081ff1e0ff007f1043686fc001b417e30fd601f8877c41be00be3867c027c403e21ef00ef183eb01bc40f5a1bac0badfc07583b5a0dad02d60cd6826b601ac1ead075686bc02bc70356017886ab41558055a1cad832b012b439e208ac0cf1e04f008f1007887dc03dc40ee300560db887cb41e580e5b86cb02cb4065a1d2c0d7102b8c1a5832e2097100b80296f879c024b4025a0e701e2d0716c0c58345a1a7105160538e02701c710638811c008b410e300380fd883ec438580f63c3760176203b10ed806d8816c60c2c042d0cd8826c006c70f58041683ac40d6035630016055880ac439601963f02580458802c43e601e62073186cc02cc406621d301fcdc1a600a62093100980f18838c606300fcd0d18828c01f37808c070c41862043008310018c3fa01fa207d10de805e8e1bcc03d105e6877403744079b02e80ee68674413a003a3e1ed00dcd076881b406b440b9b0ce605688273405a039a38073033443d9a04d008d10068c3ea01d9a06cd0d660566f01660e66833340998119a00cd87d303d341ea207501b51c0e9816a21b4d01a805a6c3aa0069a0d510ea606a6ff02a604a6805343c980aa20951839301934349a0a4c0151c04983ca20e5103280e26869460a5002510e28811402147801407e441f2207901b9105c8c18980722044d042606c8e0590199104c8806407a441d2303480d488013415200523e1c900c91024887e303e34112300480f8883c440e20362381e302c4406221d100d110288c122002221b8d05c601c6f0ec606c6878440b1834220a11870403044331a098c0411c102000221fe107f003f0c03183d1a0e8d03460d46fc151817c203e10ef001468378605e019e104f0807807b870770037086b8415c0391a0c8d81230223405c2008c1f0de1ce00ce102708238003843ec307b0078681d8436c016c381c300d84361a1d600d6102b0c12c002c21e6107300330f82c306984061a0a6002610e30c18c03a1a0d0d02300286e086000610486804307e841f430f0603d086e841c180c1bc341817420a0d01d00ed08368605a019a104d0806807a8701060e0683a8418180d4302060406800343fe81febf81fd06fd417ea03f41df50d50c154005421ca106fa0650e04a008a1005087c803c840e430d9002fa82c8433e813ebc064003ea1ef50e90077a83486052009210090878801bd70d7a071082884044038420c2181080208400421fc00fc1f057a03e080bd439e837820bc180f0077041b8205c00cf5c09e8338209c100e0047a87b060ec006c10d6082b000b07803d07304198204c008c10060c3ee81eea1f4107a003bae07401b4105a080d0075060d4005410dba82dd02507e01401e410720819006904148301200e2080dd418803aeb835d01104108200401f8107c0c0f0037020b8102ba01c0f0cba0ec08360412e802ea0581879d06604130201801e81c1ce81d020681033a0d40c150005021c8106400d3af829d0120404ea1c7408810040c3e001e020701063a023ae1b000875058080c0001d43f6b07da0e8081ed43768176bc07683b6a0db502da068081406090001010f00866d026d70700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3de994b48cba463d20a9b0aed8a7a616621d7098f4c326c3a821d310eb885f6c17361f071f1887a7a65d33d69054d820ec76d217db05cd87c1c7ed21e9e9874c294c41d309d305894fda6153a08b5065a878d45fa13b698bb8855c43ae216b115484f5a62bb60d070ab887684116a1e9e94b4c5dc4198e16c704e382a6c2b361f9b0aed828ec2f3615710eb8824c43a622469844485ac43a812869854e826ec3c4e35a89fd4c331c138e0a9b0fcd8576c1376179b0eb8829645b5308210ea04d6a615860cc31cd4ceaa414b2093d053e82b727d5315db04dd855c42b423aa98ebc8316255530869056e4caa62c261fff0ae48cca42d1a159f0b368e1c47f62089d0ed582ecc11560b6b05268314c140533299ce48d8a4198e16c71a94c2a6c2b3615db0683828ec116a39510ed0855c26c530a9d1fe48265472a2083b054d8341c3c4e3429845a832d419860ac3063e878f415b93fc98bb88e5c42b360a3b0b1a822d43e0e0b9b0bed855c43ae216b114c04e7263c2639891bc48b22468920b430661825e43af209950f8a8b1c46ee2159f048182c0c3f262f111b2482a6c2bb60cbb067d8341c2e4e15710eb8832d417460c210ea0855a43b36160518d882e6c3d6208fb047c4d92619361d41056a832d43e0e0b9b0bed854c43ae134498f138549c1536159b064d820ec17b6170719444de26198e16c704e382a6c2b361f9b0aed8341c1476179b19444e626174e1fa7063382a6c2b361f9b0aed8341c13361e3b1944c32d43a82395112b84b22651120bfd19208fec42b3d288993848265472a20ac31784c20ec6e130a9b0f1349c26153a1e13062187e0c3f260add17f882a6c19361d4119c082754196a0b070b8387c1c3d36159b05cd85a1c3b8e15270bed82b0c3ae22c7104108567c2e7a0b53047a4bfc61a0e1e27065a82b0c19aa3c7099f8c584c166617330f9982c4c15be081b060d856cc17661f2b0b558e3c43b4e1f9b0fed855c43ae21f310be8820b4143a164c9c78c284c182608230bd182934143a1fcc9bb8c5a9c2b4e1da7054d82e6c3f360c9b0f8387f6c4f0125718610875c272e30bdb0b838c5c62ae21da1045a4f9c63c4e1527054d8566c198e0ba704d38ee4244e31ded05894f1c62b3e2c7184bc87b3c2b9238718b3682f84113a27b10bda4fec62cda089d05da89ec64c821daa9dd8c56cc10352bb1863987faa67630a4d044e8f6c611560bb30ed54d6c611560a1505d985b2a53631fb305d54c6c62ee215310f188ad425d631e2d16e88b8c4656225509558c2a6c174d32b18a9682b7c3d3e0a8d10588769c61a21f9b19888e602416333311988855c42bb60a9b066382e9c6fa133319b688d4c463a2215105a14d4c6198e09c7054d87e6c2bb6179b1da84f8c63daa0cb49718c265472a2083b051d878ec1536159b0fcd8789c2d8e0c6710208a0c6151a1e9e9818c228c15a520318fc987c8c15b92fd18b6a82b726fa30a9d0f098284c182608a305518f74656221f9296e8c7acc2a5a0ade92e8c771c2e7939d1854d820ec72a131d1854e8284c18260aa314484db463c4e1527054d8566c1936083b05ed8750472a22d509268c33342d9a0b5305764c3462d4e1da7054d87e6c19361fdb1da8cb5443a812b518444875041476159b04cd4b5463ae21d3112a8c24b4173d39518bb8877242f92088890a8c2a743c260a1306098bc443aa6163d0fc982b74174e1fa70b3e82a6c2b360d0704cd824b43a821e9f05cf87b543e693b9199488784a57231e130f138549c1536159b066382e9c134e309094c8c240c15b931918bb882e9c18ce0a9b0fcd8576c3c7626109548c24c41111329186098b24479230c330fc94b246153a0a13060987c8c5123087d056e4c2461426209197888754c3f252f11854e8284c1826163d1588c258c15b933118bb885ac43b42092d0f4f82e7c116a0d070f8382a6c1736083b0bed89846111209310eb84a8462c260aab040d87f34582309ed05894d046153a1e130f8687a7c2b3e163515b08878418861f830fc982c0c15861e270a9382a6c2b360cc70b8382b7463c30cd50b9a487862ee21e1306618789c2a4e1d27054d8566c1736083b0ac382f6c140e0a710f18822241322090d0b6482fb4172a3b6184d287e4a56c30a9d0f0987a84136216b10ad08e18419861e270a9382a6c2b3615870ba38331c3f8e170704868f5042e6a0a33066a855f415b938618bb88784c188616430fc982c0c15861e270e9382a6c1736083b0bfd8281c111208e505d282e5253430a9d05d385e9c3f4e0c67054d87a6c2b361f9b0aed826ec1a0e1e270b9d8761c3e8e16c70f1d8bf0415861f430e9987acc162a0adf189087c343d3e159f0b1a85cd43f062921866a82b72624316430e978ff043e6209b10ad0821bc18b21d450b3187e942a5a178f051682da4135616850b3987d2a7f8332c10bb84bf0652820cc30e99832cc3d660b15056f8eb042ee21fed0f8687a7c2b3e16350b9a879d4181a160d056485fb2758317711ea08cb062ae20a710f16878c41112164904c887b242dda1f1d0ad5856cc13e60aab041687f342cc60ab091a0c79b416253d418ff687a842d621da10bf68243252830a9d0fc182b743c7a1e9f1b20c58d42e69264185d9824aa74831f83056e4a906153615da9920c2a743c26090305818d402688317711220c7ac470830c8904444a10615863c810661481061586318106614be0614e237818f58822224f031d410eb8830841969338185e087f043ae20cb51ac0c5f6c4b030b9b0f834e6063fb6157094c0c78c4111131818fc182a743c260add0f0189a0618861f929d40c310c16061f929940c7e9416d208b89e40c2a743c260843052182b743c061f929840c2a7415860cc306818dc0610860adc9380c2ee472013b01854e8784c15860cc3068185c0c6a030add0bc187e4a72031fa505b4874e262030a9d05d485ea470012e018fcd8271a6c031e13065985acc3f252a01854e8296418b20ba90bd4877a417d23801856e8a0063a8209c71000c7e6c2f35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15db0bed82a6c17360c9b05dd8eaa414b220b58bf487fa443b12f358acd85b1a6e6b1fc505e287d3a766b17710f0985894124a2ec49e9ac2a743c261dc312f28284a726b1ea305094a4d62a8a1fa5050a484d6100208a904ec8762c17160c730b398202c2a561d8904e0829d2686b09790ebc87a3a706b09bb0bcd8fd62606b0b690fd287c127fab0d071ce88d5e26fab17030ed287f6277ab0b7d1dc24af563d361dda99eac2f6c47ab159b0a934f7563ada089c96eac25a41a0935d5840085c44130209b318eac56cc2ee63f389f6ac5dc4153a1e1312aa87eb418da27250a9685dfc76aa0c1305098c74415460add0b3e82a34720a0c0d125c8341a76ab15a705cd87c1c4a0923558fd985d2a7aab0a9d06098af94142525559dca897147caa31558496854b4177d3e558571824b42e2e09371c2a4e9563ae215710b18826c43a813c5585468de64116a16351a244e156420a3951041d878ec15361f9b0f138319c6f313b95984a854b47b2a169e91cacc74419853d95994a894125b2b1fed0b6a82a8c142616a70f5382a6c3d361f8705238751c2b1a0aed04664ca562e0e1f070acd82e6c2a4e15a718e88a256151a0cc2984acac541a0e3679054d88594107635a51d324ac562ee223e5052085e042c12152d0b2b88c6445ca3799054e82e9c482a0a9b04b885a9c18260a13055187d3415ba167d0f9a49056153a0ba70bd382a6c3d3616a704ed8304c142615b115f2c2a8c3ac60adc91f2c2a3451c93de585248776c3d36153a92f2c5a9c3b4e0a9b0fcd8326c10761fdb1ca88b9e24dcb177104e88574412e132e584b1854ca45cb1e270a9382a6c2b360ba704d38df4251cb0a9d1fb4832d4116a16d50f6a82b7418fa0cc30f138549c1536159b064d82e9c134e1d411be8885962a5a1fb69f32c24b42e2d2e658496858fa6ccb0c671be8499963a6222189d32ce5446af12a6585618330c12063a409e32c5dc43b72167904bc875e416f209950aca87c54152a25a5058485c24125a171705468e4146cf235a58a968595a4b4b17710f0988f143d5a17ad0fd6821b418da08970e9b87fdc103e085f043f855fc18121e4f0fe782abc2b923125049f85a34764a2725849682afa764b08d5148282c1c3d36175b0b438291c16ea0ccd05e083442624b1f0d05f08b3e45db239450546824b42a5a0abf0bbf8ef14103a22c505888e4141a0e1f07054d82e6c2b0e15a718e887832778b25f912c28f3e2678b0b91050648f162ee21e131b8282494538925c5849687fba738b0b9b0ad34a716125a152d0ff785a7c5d8b1ea305988284c3c0a2ac58f5387a6c15f522c5864e8584c3aa217730fb9856cc1766178b0515821ac125616b50bda821d42fba08030aae82c4c3ed21e8305e9822e2728b0c9d0b09832444b0a1d510fb982ecc2fe6098b05e5824ac12363cf9040e877b4114a0b130ec48200c12a609d9053a83134107a38849dc2c75f42ab92b85854d8799a670b15a3056948e16114a0a149ec2c2ecc13152d858f4d8599c15a525858400856ac2f5615b30639826cc19e61d5105a88278410c209809942c2dc42c260c25051282852690b0ca90aae4921654820c9a9c42c22a43ea928858f86822fa610b17290b4c48216115209809f82c22942bc21ed89b82c5dc46a0a09d10496854b4126e1fb7118c875c26a0b152d108249416151a390599bc82a72520b168d1dec4c4164c0a1e129082c784c125a277905df89816151a24051a248e6246ee20a131dc888244168524058b1a8e5c4116a159b0f8382e1c118e15270fd382e6c2fb615a70ab88ee447a822f1105a1497e610021711117c856cc136609810530875b46172171d157cc33cc18e617aa917cc56ac79f31d6d0b8e4b3e61002081b050d856cc3f6617730bd9875442ea217111fdc49de6153a0a8d1abc8cde6196a08b50b6a8b5e6146a0adc9abcc341c3e0e0a9b05cd8326c107617db173cceda471313679868387c1c15360b9b05d38569c6fa13c798b09828ac3a56081b055a82c4c13060af4903cc21847f730a6104c04bee64b3223191ddc49ee64b0215a69ddcc826471312bb98f6582852677324b90f1348ee63e7a0adc9edcc2e9c2a4e3b009adcc7ffc2ad617eb1f5c4a6e63ffe096b0ef58fae63efa09e2975cc5ea415b936b98e9e82b724d730a9d05068783412fa3241056e833542ee934b98f4d879ea49730a9b0ac34e2e6755228b99d6c8296261730be1043c85d427e731de10ba84bce6447215269b9cc2a9412a52739856a8750276730d070b838cce61536159b05d38549c78713539865a8fda472731ed50ea04a4e610ea16c10faa484e613221d409f1cc341c2e0e0a9b0acd82e9c2a4e2040991cc566c2e0d22398acd876ea78730ac319208330a68730a9d1d548296457b239d9053e8ff662e6a0b3d056e4df663f920a1104684ef6611aa0cb495ecceaa414b239d90b9a82434144209a10ea04e766153a0a350b1a8876615ba0c690ea04bb662c260b330b9982c4a75b30a9d0bd482ea445b30add040c8750259b317730679856cc18e6081b0bd58c56411393f599d54829642fd21fa90ea04ed663e5a239895acc20042ea20b51066087c8413013559864e8584c173a179d05894c5662c261ded1f2cc2db416252e59864d8266c2f360a9b0acd87e6c3c4e1fa704e38810268b320010ea0491663c920ab09c2cc584c10360b1304b68288c67612f999ed8829326f330a8d102049e663f663b99847982eac67332d99044e48e662f362e0112cc4b66616e209890ba8496661936099b054d8566c2d4e1fa71be84ba66506238189b4cc5b1c52d23a998acd828ec72a13299841d828ec1536159b0aed8266c71331d71144cc74c43a813099854d820ea413323190ab88eda42d62083b18c882a6c2d4e37d0918cc576c3fb60a9b0fcd82e9c3b4e37d0948cc584c2b561dab0ad982ecc1036092b058982db4176932198fd4829624433168d0f6a856343c261fed12684e0667bd209951ca8820ec14761e3b054d8566c3f361e270b638319c4081) (ReplayFast.packedGroup 6 0x1e6d156682c4a5a071e2704938549c15361e9b0acd85dec15f609a70f028204c3ac608f89501c5dc43c26161505b285d9411121f930fb68c0c250072003056e4c00e14d208389001c331c2d8e0a9b0acd8789c3f4e360104614cff62bf60ac50f224f7f614d21e11041c4d7f62b7225fd8ac88750273fb0c9d04af8237c2ab921fd8bb88784c172a391d05b287e4c111208ed0f9182b4a79fb0a9b067d8341269fb0a9b127ec7eec3af628fd84ac826e261fb177105e487f2411112f7d8aac87f626efb0cdb056d82a6c17360ba70503895f27afb1fbb0ebd8d8b26afb16430adc495f66c020b949cbec56cc10d5297d8fbc87be262fb36bd0bf5485f62c26166d044e856ac175615b30fd98206c2fd63c7d85f185f8c3f46247d851182c4a70fb15711d2a8de0260fb36011020481f63dda1fd50fe64bef6198e09c7054d87e6c70692bbd854e8784c3dfa09fd0fa14b6f61936099b0bcd82a6c2b361f9b0f1387e9c138e3b009b5ec7ecc17563dd49d5ec768c1a092abd92b68326a657b36010b218fb742e852cbd84a982c4a697b08630616492f62c26086b0535856cc3f6615ab050d8ccf26e7b15b30fd98206c1756333d844e87c742ada2c10969ec2f8c1366253d8ad9877aa727b09b3149ec56cc2ee615ab19cc4f8f6198e16c7054d8566c3ff60a3b191ece5441729223d8b5a856ac2b660a2a9a1ec2a743c26163d0ea982e8a607b086b0ad9856ac7ba92fdd854d85dea6fbb2c2d056e49f763ffe0b0b04b585a64133216a90bbe4b7762c9208889aeec7c343dbd25dd8a9987e141a3129dd8fe28284a63bb1e130fe28c2427dbb17710f0985c0c3f26176505ca856942bb208890ec8826e269bb152d051f493763e1a1e3e9c6ec7c34189d28dd99b68789a61bb0a9d05d387e9c1536159b0f1385b1c6e020cc299aec266c46bb224d1b004f5763ee62641043a4d5761446095292aec548c2b51395d8b1e82b7252bb0c7306798fce242bb2c5d064e4f9761616096b131685df42b313a5d8aae85df464bb086b0ad9825aa78bb0b25056c4b17670ba1f549a2ec3274515a15989c2ec28f42bba1598982ec2a242aa1205d8ab68254a7f3b0a9b06638de76174e379893cec7c4413013b9d84008327414523e9c91cec3274133216990eee856a24b3b0b3106664e67618f2164e94cec31e410ed319d8fd5859cc2b953e9d84008327418521699043b4ea763e2239cc954ec590c191a1f42914ec5dc43c26176106708565c18ae1e170fc985a3411aa0ba70bba82a6c150d3b1d85bd87a6c2f4d331d8fc982b745e6a1fa6968ec8b342ee9351d854d8326a4a3b159b0b234e476148617650ba182e543a4e0b9b05034d876191a08f4930ec5dc413a215d10b1b824dc186e201d1ac08a412483b1f9b06334e0763eda0a48940ec2a6c198e3b38900ec25c42d2a167097f6c2a743c261efd04fe87afc3a7e29050b4685c1c47aa1f4292f6c341c15360cc705d38d80476713eed96c28249a5ddb3fd512824dbb614060a749376c20042ea209210ea84cbb62e860cb905ec4f3b62e862ced8b8187e4a69db0a9d1d548296417d22eb89876c2fa415b920ed844387e6c2f752f6d84228a5b42bb5276d85d48750276db0a9b15b6c326c3a81336d854d875ea46db0a8d1eb6cff546d3239049ab6c7a6c3bf5256d854d826ea72db09bb14b6c2a6c2bf5316d8400826043cc209b30ad9855ca4cdb0801064e85d442ee61f730479856cc17661fb304d9828ac10d6092b0f7587c2c2fd616b512568e6b42aba1d7d04cc82ba413020aa918d64e6b6193a1fdd1dc64c6b610020c9d0b0987aa42b82155d0ebe82664177a15e30b918314c2ada0a749256c3274415a28ad93168bcb2615b248d1996482b62ea2310d0acc4bcb616fa155c9b96c200c194a1ed89d96c308414420d049996c81e41001232d8400821842d32352d845082d424a5b0c9b04cd82a6c2b3615db051d8e5442ae1362d84ac82ae24c5b2a2d064e4e8b610360b129516c56642d7a16989116c286c5db13c2d841887622585b0a9b06634d0b6556236009216c22743e3a315912e682dc42c260b6d0ac48262416261d510ee982f4c15220b390f8c8f1324b9b1f7105b84e736100215ab0bd5856cc18e609b3067989b3613023acd8b7085d42559b09ed0f8e4cb3611ea22cd85618f3362d0e1e9b04934d336556216a69266c77843b1138cd8ba882d4413c235d49066c56cc10362ed897a6c590c5129374d863c821e43d1d3b4d8bb8855243e920b9491a6ca6c411393d4d854e8784c154608a31a804e5362ee20b89062482e52429b1e1305098304c63a208a3061985b1c3f26224d8acd87e9a789b09b30bd9856cc3f660acb050d8a3d2609b0cc70edd8e2e27f1b1f0305ec4be36647215269bc6c26e4134216b89dc6c28f43f692b8d90068f63418ae3d349ec6cc6342b2e358d92f28e4d24b1b1f7904fc4e636142a298d8ad982b2a631b177118da85e042c12270d1c4688c642ae224151be885a9c15361edb0ad8492362b6609b29c46c331c158e308d854d87a6c2bb609db0ad8855c24e1b1e1316068a434198e0a9b0b538284c182608a31c86c558c3f25290d918c8a7a2621b08f31086c7ecc3e153e0d84a9876ac1766091a9306c206c59f215b304f085dcc6baa0b509606c2e9c3f4e0a9b0acd85a9c2d8e3d549006c265461ea1597062b8f7d24feb0a591d548afd63fd22aa899fac2c4c776215aa9eface7d45beb0cc7054d85a9c726939f591728e4d42d4e0a9b05d38de643c2d36f585b487e94164a1f290b4c88bd616161f0b0ad987ecc10361ecb147acbb64142930f5854e8784c7a6a25e51ca8820ec14761e3b054d8566c3f361e270b638319c6fa21efd04fe85d0a42eb1fff0aff82e5c163e08ff12f28f1d4636a33b51ca84f1d63c261d95045982acc3f260ba70fd38319c1536159b0fcd8576c13361e3b173c4ced614761e3b0acd87e6c2d8e366492dac331c7f520a9b1f544c6d652d22fb890dac5dc42ae21d7104d887ac41262329904444cad6153a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36410bb887fb41a0e0b07054d87a6c10760b3b0ea38222419da16b10eba8264454370bf50f644c86e2d0e1e9b05838d902583709111c0d878c43c09381b867d8c02c15361fba900dc784c3fda0b5306764dfae153a1e130ff6857f43bfa1d9304498aef4124e1e9b0f3d85a1c3a8e1fd90eba8244419d936eb8bb882a743c261d8d14b587d7413fa15fd0efe8764c156e2bbd0f138249c15361e9b064d820ec2b0e1e7b0fec8784412221d410444858d41322160c94b5c2a7452561e110488894ac58d61e55066f8814c1a0e27530b834f1ae3b520d049635c571460d5346b851a85cd248d70b2b0555826341859306b9c5985dc451561e2704938549c15361e9b0acd8326c10761fbb0ac38331c3cf60afb0b8389aac3a8208891f798f1ca4d571771054e827443ba20a050b3482b74115a0a35059a4e2ae146a157c9455cce0c3e86360105d387e9c10ce0a9b0acd82e6c2cf616c7053d8ae4a5a570add063e82cd24a570a5f0ebf8e1ca525717710f098a8ac2f5a1737052f8b60c3d2a29b29515c5dc4469638cb04e887744176e15c513e58a0ae2cf61e7b1015c2a6c3d360ba7049388d4a4f9708390b348e72c15360cfb0f13878143e8615a317c94e72e153a1fbb066382e9c62e60add1b0087d0c7b063b39049387a6c146a0afb059a875343c0938cb96c58a52c3d2a33830f138249c15361e9b064d879ec60061d4091a5c2a7412aa0cdf17118b474685a0a8694a5c892c10720a690ea08326c13360a9b0acd8789c18f625729125c2a743c26167b0f3d825ec15361e9b0acd8326c174e09270b7d875046706173105348d8043b860d0496c5c31044616388b13998ce0c124e34b90f1382a6c1936083b0fdd8561c198e0ba70f338d80446e60d151d794e22e3d2a1e1519c18b6f43c4e0927054d87a6c3f760cc70f3d887ca46170a9d0f098770c3f862e0b0f4a8ce0c621715270acd85c1c6c812e0b93f98bfcc15361fbb1805878144ae61e7b0abd87a6c3f360b0704c38a7ca601716fb12b98566c12f52ff3867d897cc3c0927f384938549c3d36159b057d85a1c2e0e29f30f02497ce1a0e0a8714f9ca414169a08f490f9cc5cc7b253ef38ea482d245726163504864ebce2ee20a9d0f0987f6410723d830aac85db43eda1f9304448590c17da1d4904868b84c2c6a0add0f348750246e71e131ec18bd8c2eda1f9292b9cc08c3fb139738f34820e252e71e110ea04c5ce153a1fd9041c855642cd237009339c244414913a738f098244411da2f630fc94f1ce2ee21e1313998bb8c670538738bb88784c2f5a0c6d055f823546f671d75054385a1c130e0a9b0f4d87e6c3f760cc70493855ec626529b38bb88784c716634b3165985eb410da0c6d055f82354166208ad1ea94b2ce416630b29a59c7afc115a2fec9c59c76fc115a25529859cbd4c6e6520b38eca8e5445e1233829b99c84cc4e67360105d387e9c10ce0a9b0acd82e6c2cf61e270b63829ec62672b930fa1484ce2ee20a9d0f098ce0c5b7a1e2704938549c3a4e0a9b0f4d8566c1736083b0fdd8331c174e153b0f3d8599c2e0e0a0705ca8f34c2ab21fd905ec87844122216690ea08222415ba16b10fb2878d414e21f930b9a830142aea0ad29e69c5dc43c260b650bb2822243f261e3104888fd4e11da0a4897a9c576c17b62753854d8566c174e152711a9cd80467053d538eba833344a3a1e8692a9c2a743c261dc30be187f0c3b7e08d5059885b343c0a1e470fcd827ea44a71fa70acd8e5c4731134539cb88d12248a70b311c29c22b450a729051ac0875c240a708ad059a4fe4e2b8a299297c9c2a743c260c430fc18cc7257270a9d0fc18590c4bc53d938fec820e4612615590534897f2532726a30af78785c6d253e938fec8fa0c158536938f7b8267c186e1edf0f8185a942fbe31e3068a830fc3bbe221304ef4c24e153a17430f138249c15361e9b064d87eec3af60cc70f3d87f64107215590b34829a42b720add0b0c875025c271771054e875241692090d0b3e854ca44270a9d0f098e5447c7a083b0b1d878ec15360b9b0fcd859ec3c4e0a67053d8319c2e8630430fc98290c2f0625e38aac82b742cd20bd898f1c30fc3bbe336304ef4bb8e3c4e09270e9382a6c3d360b9b041d82e9c2cce0a07182182e543f261f6517b18244411112f639c8e8e68c3d36087b0f3d8bdf266c70b3116b18e18c54c52d638bb88e68c40c61e9b0ba1830ec2a761d271f6182e6c11120a071b514a98e3c261f9318218599c191a1e9b049382b0a70c728c305d34a18e174e1f929831c968c11f12063854e8784c734609330bc187a6c7c7a0add057d859a475792da38fd985fac2fc525a38ab28222273471e1304038249c172a09330ba14ba8e5762088a9b51c7d94172926a3864a85acc196617df165187c0c3dbd2ca38bb88784c40462d2304928549411ee1eef0ff782fbc5f860bd904bd8566c2df60b3105024b48e3dbe1e1304cf87bdc187e1ddf1d114848e2e1a37430ba84b88e153a165504aa85dd274471f9305d38219c15360b9b0b3d8789c14f62fc305ec8c08e553a15589011c5dc4161226c297e1c57bc187e0a9d0b348bb0c15361e270eef8d8043f4e159b0b6382b7463870c8d0fc187d0a7d8709111c0e4bb0e174e1ddf1b0049b0e2ee21761047085c2418ae3cc38fec8d80469872ab10b3d4930e3e7e1f0316a14a30e15361e27064682b0a7e87374305a84bd0e2d620a709ba1c33cc18e617ab166c87c7266872b850f1348d0e124e34b905ec4b50e153a1e130ee187f0c18ae16a50ed48581419f60afb0b7d82a6c3d36159b0fdd856ec124e097b0bcc82f6465da15589821c5db46709204384dd856ec15361e9b0fdd879ec2ab20bd899c1c7c0c2d1a0ac29ec1c5a345b0708d50f818cb324b071fd10bd84e60e15120b7094c1c5dc411121e9111414fa0e697209269741c200416e217b105d887c8460b9328384b68227245071771054e8326c10761d7b06638222475b20add05b28210c2b713703864e8584c3d8609c30ef14cc0e113a) (ReplayFast.packedGroup 6 0xa2c96c7c2004193a16131cfb87e5414aa1f010fce8f7dc1446096d13078823c163a15ab05d5856cc3f66081b0bf582c4c611f15d305f14823e16e2161305e982c4c10360c1b0ad982ecc2ee60b0b0f95877ac1a1609990b2682f8c2e0a0a8904f48d83e2a7209509307c584c401e0b1d1c0782f8c13a60b1304528e6341035380f8bf58a03e3f661ecb11c24803e3f5616730ae588e126fef0b710b09825242cca33f5058e48fde57aa0afa9efbc5f8c17d60bb304558f41a73ef080105b88327449ee3c1704cc8a05c177a15610eb08a4dc17c522f78b0982c4c3cca0ca5050a493de10020b71064e8584c5a0e155d04cc821ac18d60a6b0ad982ecc3f661deb068587e2c14360be30bf18288c162615d30f698318c6f0e1d6105b0834043e7209e89e3bc32742cba1e5d0bcb826dc2f3a3786983bc32742c26275710db859743d8615c304ce85e746e062d0705f5856641766160b0455825b4412d21b7840082dc4193a33370b4082b443da216011f1b82fac3fd60bb306398582c179608ab044585664426e094d0f26828f42cda1754999bc200416e236370ab08758414023e37149bc5fac3f6620fa909bc788c4ab93e378bf18788c472d3637864e8d95c486e15b30585877ac13320be305de8ec5a486f161304d9821ac1036096d13eb85f8c5eae247c93ebc2004193a0beb0bf587fac17661fb30639822ac11e60bab044582c742b320999126b8260415d208a10aae8788c147a154d1cc18254249af08010b0987b042b82154d05118b0425eaf0be30fd18ec5a4eaf16130b878ee7416161f0b0445856cc3f660c73040d82eac3fd60be30bf18288c712d3657840082dc4193a1f95052a85d7c1202159d11cb82fac3fd60bb306398582c1156088b0acc856a42a46094d0f4482932472f161305f185f8c14461523154b856a42b320b0b0f85856cc3f66081b05d58e25a552f161305058582c2b660bb3040d876ac712f0b1304e98c25e12da0b1c904bc20043c9a0a4d04e0830c42b513b1784b68ac5e193a161305f185f8c3c460a230aae821ac14d615b30fd9856ac143620e9058e4985e193a35e705ce85e74502e3c1784458bf9c18e60a230ff585f8a502f0c9d04cc8a81c177a2d3c97f3c584c1616088b0ad9831cc10361feb058987e8c17c535e7864e8584c3ffe3787047e833f415fa16fd04cb832dc3c1e1e1f04af821fc3efe0cff0689857146a8e15b304d9875cc11960aab14638a59c7d8e0c8d0a9f4cd9e182216910ea04f59e2ed208e90b57825943add39678621854ca52cf08011f63854fc5d4e09810f1088e9c192a360105d387e9c1536159b067d8341c2e4e099b0b63875042a620bdf056a85cd46f76343d1e5d83412474f177113138ac9c654e0c890af08222412a20b650b8885aba5d4f08a90f70856642db23d850b854ca9e2ee221c70e9287a945bba15e10f6c8254413160bb30b8585b2c3b560999132388c9a564f083b1b848c49a464f080104b685784113a09510b868228415213127851d878ec2b361f9b0b638931a4c4f08010479833cc3f660c730f8585fac139617ab0acc826642fc608a904c082a8419421769047485abc3ade096510e387494142a1e650af682c742f1a082c90e3cf8f4758d3ec78b3682f843e1a3d5d1c634eb1e4a8e3951041d878ec15361f9b0f138931e18ce3c389c63c7c34617128c78b3c85abc114a15e10f6c8262c17661f730b8585b2c12a209990a9c828526a8f1e8b1f824951e7c7a0b950ffd8281c15360b9b05d38749c787126478a9c88e12748f0c951b0082e9c3f4e0a9b0acd833ec13360d051423c54c43a8130478af082542408f0c9b054d8789c1585378785b8832742c262d070acc82664115224870ad982b2c2b561deb1b8182f8c2fc6155d0511829ac3f660a1b1943c2c4c2ba609d3050a85624163924878400832742c2609b30555821ac1302155d055083284138615c3051648c1e2d361d409e83c25b414992d07864e82c2c111615b30639821ac3fd637030aae4b81e3c460ca90bf18ba8c2b312a07960382002640f166b04c0859cc14e52c078acc8266411520ae904c04a01e193a0a1f0b8f8ca1415961ecb0ad987ecc10d61f0b0bf5855746df609989afdc2dc42c2609ad0ad6832fc163a1e2316d182eaa6df70bbd05f149bee16e20c9d0b09826b42b5a17bf0f3f8d3ee163a155d1cbe856aa51f70c9d0fff8e97241f708f304a84fdee153a0ad304d18e9024ef70c8d062182d0a56f72803054e4cdee3e86237b8afa8c5ea7af715b30ef58778a6af71613040d87c6c2fa60b1298bdc5dc43fda1d750bba8212419d9267b850d826043f6617b2993dc2ecc2fe5227b853282c4a78f70801123d8327268f71fff1f2e491ee10aa0a55067787e7c5421207b84f68d5627f7716430f5c4beee3aca1f929bddc2a74174e1fa7054d8566c150e15470ae38789c2d8e1f43063e82b7412d2173d0afa8daee2ee21d750bba82124403532bb84fa8238c2a653cbb854e825a47f3534bb854e825e42d4a3b3b0494874a4181e090f06478a0ac17b13b3b8bb88784c6dd637eb149d85eb418da0a5f0ebf8deca52770a9d1b4d8ef6c3caa0955066f88d2c1222223b054d8c0ea44771fed05438551c3c4e1d7519c185acc19d9303b85d38d804670615270acd85c1c2e693bdb854e8784c2b8a38db0ee187f0c176e1f1312cd87d0c58362edb13cd878125db71fed0a988750419360a9b068382a1c2a8e0ced0eba857d42e6938db97cd8956c4b3633831b0082e9c3f4e0867054d8566c1736167b04cd829ec52e6257292adc5dc413a21dd10f02828142cd23c5b0f5985acc6c020ba305d382a6c2e4d3c5b854e8ce0c3c4e1527054d8566c198e17071fcdcd1ac15b92f9b867d880ac15f5279b867d8e06c15361e1115b648e6e153a1e130ee187f0c3c09259b8f138249c15361e9b064d879ec7bfa1d409b4dc7e042b8a2a9a9d4dca67477392a9b98858ce0c3e860b150eca85acc7e36360105d382a6c1a0e36409f8dc2a743c261dc30fe18b06c6436)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9d05098304caf8217070acd8549cb1430cc305619228610fa395cb850c2a74198e0ac704e382a6c3d361f9b067d8341c2d4e1dfb055385e6c196a08b50609859f4aa421faf26908750417421da1042253486144275218a9882812aa430b0506715948675520a590fd49648617421d40b490c784cf4427121866385b1c1536159b0f1385a9c3f4e4e21866182b0c14260c132310c754c79217a21854e9a70415360ba7261094886134e15a70acd82e6c2a4e1f071a145308614260c131dc895f045f1a0cc2bc10def04d3820a9b041d82e9c72a25dc105098304c63ba377f2be053f06155a7bc125e055f06153a0cb52f60822d2f7830cc70b638d4a46f114bc1b4e082a6c10760ba71ca89e704bb8315a70ed38ddc417361f9b0f8387f6c62e179c1854e93b043c2569c1854e8341c2d4e0cb5045a8284c18265ec18a9e859f415b94ec185098304c2d460ca31ee851b06153a1e130ab18758c40614ac18fff87634c1820b970f5b82c7c2cfe1dff0f968771476b21ea3050985a9c2b4e0a9b05cd8331c3e0e3538b060dbd042dde085f228082b7ade836b4104128207c153e1f2d2da051d06197a16bd044256d063f8a7900b5a0df5043c3e087f1fff85bfac6830cc31def82b0afa834541066887b5c3a6e17b70f96995063f8a2b8ca2a0d1204d8821657052b85a7c2efe1fb7054782ffc789a08ad1eb682f14665a1f4eab20c20043f426480a320c26ec1a0e0c59065a822d417423938a920c326c2f360a9b0fcd8271c50d16c418f0987cb4f7020897054b85cdc3fee157f06499d204789a0cc3056187f14ef020a9b3d408ccb43c9d7781864d8331c63a227b91a9c5ee0610020b712cc0825843ac20b6104b382f9c2f2e7481176c8206c183615b305d987a2c3f1631feacc0c784c5ffe1fe70aeb85ddc113e0a931e269d2043f8a5681199682e3aad030cc3056199804f5030a9d04dd8341c144e0a59062c8a414116a093d053e82e8462020a82ba40c789c6a3a24feb240c3184130144818bb89340413a20bd10484834242fe21fb70f9687714be031e130ff68e87c19860ac310a685a9c3d4e0a9b0f4d8331c174e0a470ea38f0e47a9a0acd0fa982bb29a037a01044f855fc17fe45018f969f802f2033a1f0661885342d4e15a7054d82e6c198e3e7ebf00c7714743e0cc30ee2885342d4e6601854d8331c56fd7a018bb88bb6445ea3c4d040d8306c1436161b0ad982ecc3f660c730bb987a2c3b961e2b0fc5829ac2d16162b16ff82c242e1216571fffc7cb45fff1dc51d0f89ffe1986214d0b5382a6c198e0ba710204b7fe10020b7117bf855843ac2095098ffc784c19860ac30b4182ff43e722f6f0f7382b9c1486170306818c3743f2524ff8f138549c1536159b066385c1c6a712f7f8ae28cdfa6eff170711ea82b0a76ff0cb10b424adfe52fe0cc299bfc32245cfe177f0f968e1fc19862df514bfcc7442b4e0b9b1f3fc7c1c72092e7f8bb88784c61be353f0f968ccfc3c4a09250bbb82a4c40fe387f8a938566c134e3934903fc330c1586168305fe8b7d463a216a70f538569c15361e9b05cd8326c2bf6162705dd87c1c4e7e0bef0eb68cafc171e38b919774cafe153a33df0b67859641a063081056e854bc10fa0a7d059c8311416d21fae939fc2a7411aa090316954ccfe743e0cc310a68fe742d4d353f8f0985a7c151e3cdf066182b0c17fa343f0b638566c3f4e1f93058185c0c117e38c70f174d0fe6f320ba7054d8a1a447de31df045f875b467be1e2f1defc5c0c1a062f9299efc3274793e36af040885ad413b20c750eee8e21263bf0c9d16778ce0c3e7a1e2f0aae832a455bf15e104ec4cb7e1606090317c94f37e3c4e1527054d8566c1076395113cf4c37e3c261e930b898857c67de1e270a9382a6c2b360c9b06638b57e3b76355f862c8957e14b2395f854e87ea410d222d890afcee7447de3a5f19f78e7443c4d3a5f934f85964773e1e2f19f785dc43c4e1d27054d82e6c10760a07044487d942d4a0b9493cfc22b468a53b9f8f968e87c198616830521885342d4e0a9b066382e9c76022def04678333c6d3f0b69059c49a7e3ab2289f110f8ed647e3d229f984c82222793f1d6d040882c3414ea213510ae4a27e174e0a9b0f138cfba7e3f0a9d110f87cb45bde3a1f066185e0c429a16a70f5382a6c3d36177b066382bec11f23d4d056e85b74455e347a9d0fcae4445ca3e7110014887e115a3fee9e0fc327416d236f50b4c85de43bba0885100fc32f42ab93fef9c63822fc67de15270acd85c1c520933ef86218330a47df1f4f0f968ae325bdf1563060985a9c3d4e09a7054d87a6c2b360cc70b138549c78720ac31977cb654150522ef948c8227279df1f2d16064b3be153a0ba70fd382a6c2b361e270b638a64415852f6f840082dc42ac20b610f6c4adbe2c2616cb05f58c23c14292d6f864e8206c143615b30fd982c2c14d636af04cc856643dce1f691a424a9be195215989937c32742c260a5306118d3ea68df0c9d0b0982c2c111615b30639821ac10361feb058985f8c17c60c2311d7c298c2ab93daf8b868fd0a5b5f1599065482004193a159904cc822a43ed2176919974dabe2f661f0b05358566419523d2e9157c20042e5208a90482826042e621e210ea04c2be10020c9d0acc8266411520ca90674823a4665f32070aae48cbe148616b89e97c3274540e155c9a97c7e0c2af9252f865d833ec2ad20d049897c584c60ee2e071e3b8a0bc773a0b0b0445856cc18e6081b0ff58d0be17c617e305118f93a505f080105b8832745b1e16810b6887b442de20b0105788b93c6e9e15b30eb98232c10d6081b0f8d85574782e159904cc82ef419d215bd0fb482f8c2fd61fb3047987b2c142a22f7046c85f4c3bda0a9104a84dd3e193a1613058582b2c3bd60999050a82f8c194a0bbd1ca7c557414d61fb3050d8f93e10c60b129727c32742c262f8f0ad982c2c3bd6099905f185f8c177a15d305118557416260a6b0fd98286a5f1f0c9d0555821ac2aba3c1704cc85ef4177a) (ReplayFast.packedGroup 6 0xa870aa3907c4dfe170098bb88784c10760ba72e7891f4411116ff18f0987fb416b60cfb0b0382a1c2a8e1e270b538344419da71f1397887dd49ca2160505a191d444ef617f50afa856143f2617a10bd387a6c12b571f1a3a88558c3ac648b0a0f8c5a8c17f21dd517c99cbc4dae21d630f0c824d42afa1e45061382e6c17f572f18ff6833b41a2208f4a178c2004c9e21612ae78c784c174e1e670fc98558c72cd64f1b47882c4c1062267aac78c300c13b168f184008584ce6e209ed0bf0899ec16257f71858e856ac2b66086b040d8d5ec2aba1e8305895edc617fa09d8adb8c7cf42ab96b718f9e8d21296e31eb137e85cdc62c2609ed05898206c2b660bf30ec45b5c6153a48b1056e875942ac60ac71ab682912b2e373d134b8c5dc4153a1e1324b08b3bc3c4e09270a9382a6c3d36159b06638599c134e0add0b518204c2ac61f9304d2964c44b460b94be38c784c3ac649610f138749c15360b9b05d38799c140e1f930eb282e54a0e317710b0a87a942a660bed04445bec6100209b30bc5826042ed21738a3d8c5dc43c4e0927054d87a6c10761fbb0f3d822242ab215a50fec5b6c62b4a0838a6d8c79ec3d36092724b0596c6f2620888a2d8c310c121979b1865282762b36317d10ec45a6c62ee20ac70b6387a6c2b361ebb0efd828ec123208890f5887912ad630ca3040959ac6164a0a14a358c2294106217e10ec45aac63cda0b1d0f669b742a5630ab3045987e4a85631d8d10db8b81c4c2d6cb18b02878c460c574b18f58823e2a9630b710b44825b4154a17253a885a2c68ba22a6ea458c2a743c26090305818cc7281632ab10f135fcc6188615633798c9dec66861532bb98c34142e5209d8b398c208c12a547318f098789c5a060a9b06518a18ae663091113398d874107216312728574c62ee21e130f528269411121f932298c2fb465c979318fc9964c616060ca3047682b4ae2630a330486544c62ee21e130f528269411121f930ba4823241886090d0ed0854d2f46317710f0987fb418920cd30676548c6153a1e27049382a6c3d360cc70ee382b74120616a31ca885dc4172a1ea504d285fe41112173d27e88575442715fd19ca8829c2dfa30bed0f6453f463c260b3b05d387b248fa30bed0fc95ef4619f61e04ade8c7aec3bf6091904225cf46140e0b9b0e939258287a308a53ee8c25b43b115dd1beb0820eadba31d2305265374616e2161305898574ccda145d185b88584c16161f0b0445856cc3f660c73040d87b2c17561feb0bf182f8c18463286b368c5624142946d18b098b41c5fce09131a3752b4617a60b12b968cb0442c2552d18bb8832b43d460b3111cc8284c2d4e1ea70ed382a6c3d361f9b041d87e1c15f60a470fed8e5443ce21eb104d8822242b1a1d410f528ecb42d9947518fe28204af6a316ab051656d466e060bfeb5a8ce73411394b51867a85ad2e6a30a132cd08304ac6a309b30ad99f5462b563282aea8c206cdaa30bab2ca85354610d60a6b2aa8c56cc3f6615ab3ca8c286cb2a3089d0f8e925462c2609ed1f2c5454614260acd0f5387a6c148d5e518f948f172dca31eb50f0653946f4a20a9cbb28c5f64107215590b0a8d5f2f4a30b3d0eea569463f8a4390b528c26cc2b66177322d054946160608ed047a509465db23dd4be28c29ac607a6c518fd9888b298a32ed9044e8bb6462b21f1ca228c2dc42c2609ad0ad68347290a31de10eb6821d2a0a30cf105b85814610020c9d056585b2c3d9615b305d987ecc2f16098b0f8599c44de220981147d85da4b12163919a7e8789a87230cad1d0f95e84198678911e1c5d646155a6920aac8c7ccc95220a1514c6821aab32308ad065a5a646503a0d06a4c8c5e6c5c0240e0a8c8c331c15b961918f998285415961ecb0ad987ecc10d61f0b0bf59ca4468b97a918b8882602b52369213de08f19295233bd5064e5ca46193a2807061e85f8a852316b50bda5f2468e820c9cae48c2854633a089ca648c20042ee60b0b3248c2d4411420998bc48cd33442995891845e82ce2d1230a9d0f138249c15361e9b06638771ca9c20adcb788c3274195215990f6e82b62ce2308a90f7083362f6232b272c708336c2db60a9b0fcd8331c174e0b271e1c57446b2c26511055685bfaea230b230aa655446a5c22868b288c2ab42cae169f0fdb82a3c17fe22f51e268bb6410360c1b050d856cc17661fb30bb985aac14d615c5172c930443c4e1527054d8566c198e1dbb320898d843e9d4c11866182b0c65be72e0b208c789c2a4e0a9b0acd8796c10760cc705d382f6c2e0e39513cd0822fc10021771064e82a74b3c2155d0b6e82b74146a1735056a875043c422b6104c0829c43d521e310b4c822243ad209910bd056786193a0a9d0f9e82b7412060cd51a5d85cd43c5e17d50b1a8dabc8b421d41065e858742a62162d0f98829c2e5c379a1045f54b861536379cb170c789c2a4e0a9b0acd8331ca6c14ce191ce832a42d3154e1866a8240c2d466560bc70c7b8413b158e18bb88c3f46fb208d10fa88cd9c111140e1864d8266c1536159b0f1387e9c78715761a1b099d86a4822869054d82e9c787215270acd94d863b76636192af8eaa286c30cc73eb0c2a6c3c4e4960b6b0c335418d259210b9a55586416a0a9cb2b0c5b742e7a17291a3d56586155a17b6b4b0c571494c1496186618cb7c15855161854e8789c2a4e0a9b0acd8326c198e1707065a822d419aa0ad5056e878d43a814a61b3508595c153e169f0fdb82ffc2dfe2ed9040d856cc2ee61e133cd0822fc564e3951112990184a0c30cc31d4082b0a80c31e270a9382a6c2b360cc70b838f152af4371210f0959e8616063c90a3d0d3684b7417ba18b8691682b7430ac30f138549c7ce20a9b0acd8800c174e09a73ce05b6862dc20980a6d0cae4412060b0317c98330a8b4315e10ba85e6863e1a3f38acd0d6284153969a1854e8326c2f362047054d87e6c3c4e16a704e38330c142648a1060959a862ee20a9d0f099a4842c4a1e25049287f9c2bae1e93385094884d943)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb104749fb64e5b21f0abf6cc32742d3209990eee85574197a0a85057c85de2f5b30b710f449ad42d5b315b30fd997542e5b31fb336a854b6617b21d65167650b662f0608132e6cc5a8c15b96cd98f86925843dbd74d9aa4c832343dbd64d98aa294b4414dd78d9840085d4416a21ee13d485c366125a2b8d04ef583662d4e09a7054d8566c10760c07191e5dd662e227558abacc5dcc19e615b306398206c139628f4a5acc8cbc3f2573599d399ccc2a6b3210d1d4d58d663ada17b4a1acc2a7418b20a5905f4877a443b175598400826ccdb41655985098304c3cfa36b8acacc5dcc19e615b306398206c2f56333ca0acc584c113a1f1d0f36889c29cb309e504a95d966bb325a5931cc971644ffd7a599d9a8ae32b4b31ddf3a408330cef020a9b068390966196a1ed53a8c571662ee21e130f12824943d260a9d0af798e6456fe0cc3066382b1c15361e9b068385a9c3bf60aa7065a822d418261ed5063e8750417421da13ccc52e661496154b12c654e662c860cc2b1ccce87c49fe15eebeccc79f419c55d99864d85e6c15361f9b0f1385a9c138e2394bcccc211419c559998bb8877445d8949998bb88784c2f5a086d0f5194542fd330a9d0b2a87954166a1ea30f838e714142546999b0785a62f5330bd50f4d8781ad5331ea305098ab14120952998fe29d642c5336c990bd5831cc19e65498b64cc7c344c1a4250ba4cc76f4186954998f868e332c9331f0d2c4c8e332f13317ab21285626655f2089cb44cc2a946e721db50ec4542663e1a4b18b04cc29ac2fd65318bf8cc20ec14761e3b054d8566c3f361e270b638319c60f95b1984cd88d745cb14b1998be8c0f4a6334a910bf158c661336235d16de5f466490a3538ae8cc7ffc3a7249190b9c5d466116a25050b1a8a0028a332b510bb85e466153a16550f2a85cd292330a650ac15c466194a080304a9584663ae223f705025f8663e1a1de113365b8662bee0c79330c9b5a43ded66198ae49cba4b7d27ee929f4859dc3e06626904bb83274665a086104d9876cc2f660a730ad982ecc3f6616730bb9856ac3bd60b730fc582a2c1436166b05f1859642aba1ebd121682ef410a21738adf4d2a442cd6167305398ccb2a7d37ee9064e876c4665a0a6104d985ecc14e615b30fd9859cc15e60bf30ef58286c2cd617e305f1907a6b6d2155cbf74cccb4bdd3161304d985ecc2b661fb30565856ac3bd60a1b0bf195da417c572e9864e8584c12f216770b308ccb414c209b30bd9829cc2b661fb30b3982bcc17e60acb0ad5877ac1436166b254885f8c17c65b690aae95da618460b1326e88274c16395b698b0987e8c6ab2165305118588c14a615e1051887622dad34e690edc825e42cf2167704bb85724d75269290fd992a4411e6158b0b35859cc14e66e698452922a29cd358690f81929a4158609270f4d879ec2d4a0bd8a534c32546c0234c305ec589a62c8675a904618789c124e0a9b0f4d875ec3cf616b90b0a82f62b0d316770fdc827242b8a67a90eca8e54410761e3b054d87e6c3c4e0c672e1459ea6855209770b219d6a4e7516ba9853592a446d5d73a9a894916a45e9a1e27054d875ecda5216150b5c5d6a6162a36011d8e85ae28b530b71064e8584c6d5e46d1185787ecc502e0ccb0f658286c2aba08a50435831ac142a15b305d9877ac56de17e3058988bdc1292326ea154da4a49522086b0b35856cc2ce617730f45829cc139248a90e929bca2915308012ac8942a62bc209510b88878e4ce220980b794d0ca4162a0cb31b0085e9c3d361dfb055382294ab221fa50ebb85d8c18894329b69482a6c3ff64528b694c2e9cb8521d2705cd8281c8a530b950bd282294ab21692984e4944a48da22daea894c2df4d1616129853887a143c097e2984d482762bc53343d06825b8a63c265c290fc98249c16061e9b3d14c5a1c3ae95a298b0982cac1556081b0fe682c4c1446098cbe14c7fe410255c29a8308784ad8531fa52de4530a62ee216150ab282b4c11da0888bc14c576c17b60a9b0acd8331c174e60298a938c1f28053177105ca829143d4a3780a7e4c7acc102577c9858987e8c2ab967c98ea28fd643edd7bc9845296f262fd61fb304e48aee2e7931d4106888568454361f74bee4c2a1c9b121686b6e4c584411da0a4906108d872cb930a6305f1517262ee217890688567262ee216c704e38566c3f360a3b0bcd91b22fd9317710fd38319c2b361f9b04cd878ec8d931d413d64c264411115ac9a06482c54192a360132c482e9c2f4e1fa706338590c15361e9b0acd87e6c4006167b05bd8266c3c7608392bc48eb642b7140c985618784c3c4e0927054d87a6c1936083b0fdd875ec120e1587066382e9c2a761e7b0f0385a1c2cce4b893fc49b1242c866649041c82ea42f523ad90ea08a60c2b721e150bb28e9cc3f2608f50569899cc3e9a1dd4b324c5dc43c2616150ad2876942b7208890fc9877a417d20bed0a9a82432d8930a9d0f09855648f6237d50bec87e4c175217a9062182fb43a820add049a82432ff1357890aac91ec42fb2099113b655e262ee215910ec88750411120ba936d852e261a2a08950fec820e42ab20ba91d6c8590c6bf94d89854d87a6c124e4988b2c4cd804a31208670aac82e6c14f5498985d38d80415855189864a8f30ac3130a211b0e506262ee21e130ad28769411121f9327e882fb48a6215a112ee56a262ee20a9d0f09856943b4a08890fc993f4417da4b710b58854cc121a167d068c51226153a0c19050c8750415ba0c831cb954226a5621e12b044c5dc43c260b650bb28222410761e3b054d87e6c3c4e0c6716768230ad6130bbd0aae52c263d621ec8b984c5dc43c2616150ab28759411126d09841d878ec15361f9b067d8319c2c0a0ca30fc95a426153a69b1056e5c4262da60b12a884c2a7419460b03290482a6c198e4a09056e825a42baa0d050b9e87bec173617c6a504c7e0c5a060b42a904c576c14e162098f368f83416397c098b55857ac3cc6162ca604c78c416627009054d82d6c2c0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39512ea285afc92c209270e9387a6c173616870ea38281c858a0b510ba882b842b8a33990ad5856cceeb245a10b5793e94105d70e5846c82852a1cb080105a885d443e227784afb2c76dc91496f65bd02916829ecb1771233285d843ec20ce138928595ca2ca1717216282d442ea2496505e28eaa44d7216ed0f8e856ac8b4215b30b739dd6469da09e6a4b2c339c9cca4124a8b2c2a74115a08d5059a8b474146a2990a732c2514118a165705569e7028ccb42251ca897514a5327a0505a885d4416220ae13a5295e94128a706504628ca0c2b5615b33bac91684175e4fa50f175c196650615ab0ad99dd648b42098f0f4793e962c861f033ed255e96e34a32830ad5856cceeb245a104c787a3c2c861f030ae29f696100269a504c08788419121d41304482b54172a7a311b0e5a696954a0800a4d2c78c4bfa171a5840090494870a32830fd9856ac3e1615b33bac91684175e1e2f0b2187c0ce54a4aa586008e732e54b080104c088cb4191217293044820e4b5127650ba52c2efc149e08c521c287ecc3e1617eb34dc522962ee209d105e88342492c21e2704938549c15361e9b0acd8331c148e0bdb0edd9e81416a217513b1285d5cfc4a6925045682354b4a20ccd0b6687edc14da082311a698262d24b093730929c4963f8a0aad3d10584963f6e4125a5488c4bafc4b0945046287edc155a47a0bb12c2f144dca08ad049b8ca0c2b5615b33bac9168411ae34ed0fab5089616324fc505e285dc43c2674c50b12878942a4a0a8d376282fbcd20a0b51058890092c04b3a9d1941500969d8a72c505f78e3342a5d4fc5864e8584c3d8609c3044f826742f3a09c522e282ffc151a2e5932229a4842e7e1f2d0adf859b4c93268c50ad7517164f3235b8bce2c2f7c3d3e09c50af78777cd98951c599dc87832c38b0ac31e6687dd2fd8b0abf06569d962dd8b7a052762c2d442ea20b1105709cb142a5e78d90b6787c0c7d2572c58b21826e451ba0cc2a162c33cc18e617ab19415b316888a083f3a62d23142dee0a8d172c99114f28a09f6b462d8b845e9948c5a2a29e514f40a0b510ba89f514151a45a10ee794d142c7e32830ad5856cceeb21f2f17a68bce45401534584568ff54f7822504bea2c5a34aec15d45846a96642da8b338326a2c789c2a4e0a9b0acd8c1328a8b59453ca2da4147e715945bd0285d4415c2614537c287b7ac28b15cf0f6f9e364191a172f172c9891492c156458f1382a6c198e6760bd22c584c145a162d0fc6827b46e720b12b122c789c2a4e0a9b0acd8331c3b764358ba22c578442455445864695d82c88b62e124b0511166c020ba70fd382a6c2b3609bb04cd981162d8e6360a022ca4f410d57f85841795e142d5d6f85864687c0cb59177858f7082602af0b6a513c6c87dcc1766098b1f825ae164f321f0aa5c2de3649a0a7a04a9c2c206c98a163858f4696382870b0bab3ca85f61610d60a6b0ad987ecc2b560a1b20ac596163b520a04a2c2c2a6c2b8d7985854e8784c186642d8a4c2c2a74fb324fc8a8c2c5d0c153a093d0eec82a0abd0b163305ca5ba16137633390edd5da162d4a1da905ec59a162d4e09a73d42c2a6c2b360ba70a93970a2e50b0abd0aae54a163f721698b142c2c2c3e1615b30fd98206c17564250ba42c26ec18b1548584d985ecc2b661fb30ad58286c84a148859616826eae10b17a7043387a6c17360b7b053d8a3f2de0b0c9d05f18778c6e0609dd0b9151c162ee21e130b0a834543aca15650fc98222416066dc8be82c784c2c2a52d8b682c2d8c2af94d058f72877943fca575922d0514164b062e8304c056416617269058bb9833cc2b660c73040d9e262820b16f705ef87b7c2e5e48051c665d8163b76159b3014598162bd209650b5c5e8162ee60cf30ad9831cc103617ab2ca858816136617b30ad987ecc2b560a1b2ffc5d016153a17430adc8340c61d978058bb28590c79d968058bdc9d362900b17730679856cc18e6081b0bd597fe6191a42510f6f53fe62b660a651d1655fe6125a09deb3fcc7f84785947f98531881f2f7f31e2d253c56fe63c265cf9048a82a542cf209790b978573cd4a278d90bb9823cc19e615b30fd9831cc10366ba90bd58bb64147e52f90429832943f2657590fd2829bc19120b6d0ab1822743c5a0c130b5382a6ce01152f98b0982c4c14ca7cf9845295d62b9f30801064e959e43e661ee50ef28bb64147e22f52bac8f13410360c1b0ad982ecc14160b4b373c85ca47e721edf0ba882d442bc20ae105608573c13021f03353c85c443e424c91064488e742e5e27dd154e8590c191a4db1065e8789cc11208390b4282a6c3b4a700905375b9e62d320801353c89b32acf372790f16929e469b97a798ffe8dce2b4f30a390f2c5a9e66a5a0800a53cc7f14e1b17279949e820041366097306258752c11960b2b0555821ac10363b990fd98782c3e1617cb0655827ac2fd669b9051f87f14ab7249d93d6c83004eb72089d0bd5831cc19e62b59040083274ce72155d1196832a42d52352d11ce5d6e63d120b70aadcc2004b0720a6f3a9c97ae4130169b9864e92a4468ba609905f182664187a6b08af5cc327494720801064e952e492a21f1d0bd5831cc19e674b9215c855743bba6490a15cc327415d2083504cc832f42c5974b9b05c82002a9730801064e822742f560c73067997ce42aba6739305cc7c8416a140b98408822943b115f39864e830f4147a154d29688277ace730c9d0b0982ba4106a09990b50832f42c5a15ed04f682c4c154a5c910b8887992ea7308010f09930e4147e6a390ae087aa4155208a90ae794b442d4a09df04b68553410460b23042987e4c3aca1563306c91d42d4730c9d251cc56644c5a155d04ee85774a5a209df361cc25b42a994c39864e92a4468ba0be304cc87aa4d6115839abec8e734113a425104b687b7c13be0c8d2d28828fcd7523f930ae755f6610020c9d0600823a42d3209990eee85574157a0cbd0658828b42c5a0a8504c6925442ef216f9044e855342f56295d0baa52766f5b2) (ReplayFast.packedGroup 6 0x48b119bd53736ca9a0915054a859e412f21d2f0f6794d14173e61cd27e082b7ac39b5a8d0f0987c342b3e674d04299243414461e6d065285bb4149a08ab065582ecc3f6616cb05f587fcc1a360a150ef18254c2bc21fa50bd182ff43b12086f0be8903343f260c43379850336174e0c67054d87e6c2bb61e3b1a2097f42ce9b1fff25a651d3616063eed05a156d363f260b0305a152d36811a15b30bb987a2c15961d6b06019b536114a15e11f829ec341429654da94c82b7c2b8a764caca6c7c342b3e7f1924b08789c15360ba70f339ae342cc63d7b20465d936ed1a1f0d0acf8b964fe32496134c89751472a21e270a9399114173e0a9b0acd85e3c174e1e6705ed8c4bce31a6b8d2046856cc3e56096d0b0982934163a164d0b71827b42fa20b1305388306c3e620bb33da85ae362ee21e1304299243414461e6d0fc985bb4149a0c43045582ecc17d61de3064485e8c11121f650a995c6362b561dab0ad982ecc811a08ab051193a363cda0a4cbb46de5142b3e6991399a9ea36173e5a8d8b098ca0c2b5615b3204698a3612263858a146c74cc3e661ee50ef282b7caeb21fc53c4693f043d3d788dad869e6842b3d688d8bb982b2c68f670e504a85823616f2530ca046c584c10363e4f1e3d5bc362fe6098b0ec4827642fa2172906825ec363c720950ad86c5a343d3d6b0d8f869a41416a1730d8b868ca0aa61b690d058a832543d2a1d951b008ddf43f4e0c670acd87e6c13361e3b31c25a43693227b10a486c79b414462f99058e58436193a161304d985ecc14e615b30fd9859cc3bd60a1b0b3592a442fc60be30f118288cef91620d8f1185572841b3f530fc95f0362d321d390bac82d64aeb20950aa06d8a643e1a590504675e03619a20cb70edb858dcc53208d6a806ce31c3e1a6904a006c313c129e0b4f1c6e964143d1d77f58f4a8d804174e1fa7054d8566c13364640a5fac57142ee21e132bba85eb43f5a0c6d0b9b821fc2afe0c930b498793cddea1d33058a832542b2a1d950f5985dfc2a5a4045299a5bbd6c9ea4af50bbf87ccccdeb404535c297b9477321fb32baa52bd615c66cf5280a9f8543dca1de50ff295d62d9eb167904bc82abc970a1fceb27ac78b44e4a152d0bbf983d4ba8948f5858387a6c148e259cb07ac341c3e0e0a9b05cd8331c2b4e3c65365055dd694ea1e2d3f3a915d4132a637539ba52dd674820b42b9bac8594a68a3154b1bac5dc49f8209d10ae8879c49aeb15db054d985d4198e2318a2bad2584cd0a1e27054d8331c174e4c2120ba585d6125a0936a0bac8594a2c17e758bb8876546c020ba7054d8576c44a6467584e8857443ce15a758eca8894c6c014a75b03a874cc3e661ee50ef287f94e8ea7bb52e889a582e8eb507504bc921d4b0ea78758edb93f02b0eb4d050fab93f0290eb0bff2682878baa0eb651134b0581d6808a6b852f728ee643f664fb5b15a9aad4bb2a51b535da9eed62cf209792a5a5aed6b6327f1929a285afc858a5db534c89db92bb6b0b151b00902c416a21751058882b84936a1f03154e99622936b54b50b219c212a36b7a0505a885d4416220ae12d5a97254162a0c950eca91ad6196616b3381a56ad62b2a4cb4b55ac32dc3b6e17572baa87edac56b1eb327e0832dc3b6e5f65265ac59e412f258b4aa5ac32742c260cfd0b7e9fe12b16b70b5046b929543ead70b5a7e09e814de6a575505d79e3643c5d6f3584c79e3643d1d7735bde08c412ae6b1fed399a833b43eea1543245892cd6146a160cb99ac22b452095335bd0282d442ea20b1105709c0d43c2671350fc996c648a6b0ba70fd382a6c2b3609bb30225c4d62ee21e130bd687eb418da6c35054d826ec150e3aa90fba82dd43e061543056a87f3c3c1a78d90ec382abc3d361de911835b0d63f7615870f068590c155e15593c6c9c3543f9d68358bbf94d14177d70358f0992b54b5aa1f932d8c82e9c2f4e1fa7054d87a6c2b36167b0f1382dec2d8e55d53aea8ca0c2b5615b33bac91684175e71d50f175d756a3aa4124aaeacca0c2b5615b33bac91684131e1e8f38eac7c0c553951d58462875142b1e32830ad5856cceeb245a104c787a3c2c8644890adc56b562efe75950f2752b562ee21e13346a82a6c1936158705d38d8043f5a0c6d055f82834115a28530b1a8a262d1ab0d072ea29d292e1ab1f030fec859ec3cf60a9b0f4d8326c198e15bb1c5c55d56118a69b8b3aac5dc43c2643550b12878942a4a089f0af785a34dd89435586469f556153a1e13392a833742d861dc305e1830fcf40a46550a938566c2e0e09a72ea291d443b7e17ff22d0858bcccaa75950ba759956178a24c2a32acbd3467061daf3c6c858ba94ab7a053c6c5c956153a77950494854a43a52088f0f7b9e81416a21751058882b84bf2a16773c6c9215612ee2f4d146e8feeac0ab0bc50bcc5015613767a850edd57e563e0617d91f418ce0aef2b0a9d2aca8595414be08df25ca56e561a0e7a850b8352e56f40a1751057088d2c3e0645a104e757656169e0bff04628dc0aeb2b08c5209255656b92a1ddf3f8c92584cd0a1e270e9382a6c17360ba705038785c186e39513ce2820fc109e5cf904a2823142a8a0a3f05379a5c43f061d633e388328c8ea15c958bb897d94fa2a1709042b9a64493227f1924b099a143c4e09270a938749c15361e9b0acd82e6c167616bb0fdd875ec2b0e0cc705d38799c3cf616870ea3876ec140e4f64be8ac5dc43c2667e50bd687eb418da157f260a9e8543c9e7e15047987eccd372177f0fe294052fc2b0b510ba882c4415c261c50f8187f3cf1b27c14bd0ac2f14a4826d450fe79e81416a278d905889f056155e164328e28bd32982b0a9d04a294054118a1d450f27855bc5f7a524131708a992a02b177f05569fb14a2c242c517a68ce0c155e78d90fe759f96d32249913f8c92584a53242250f138249c3a4e0a9b0f4d82e6c167616bb0fdd875ec2b0e0ba70f33879ec2d0e1d47050391994ddca0b4f046282ffabdcb27990bf55bb96a5325b5123325db96196e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79c0aa01dc00c2c6e47a10b3c8235cd4a250033c6c5c00e718e5003b0ba90b12c0072ec50f8a97c02fffb0a8d3abe57ff62ee20a9d0f098770c53ba16a70ed382a6c3f360c9b041d87f6c72a27b7cb1fec2a349af943fd854693f02fbfb1fff0aff82e5c3d6e0b0f058f82d7c2cfe08ff0eff87f7c3b8a0aad2f7e94bf49f820d0d268257bf62ee21d95284482e9c3f4e0c67054d8566c3f3615db04cd878ecf6f952fd8fff93f041a1a217504df824b4dec94cfd868a82254132a39511f1e983643c76241d3ce0523f6125a6351216294392c1fb1771066385b1c138e0a9b0acd87e6c2bb60a3b0bcd9edf62ae21d710f18854c448d1737d844682cfaa6fb0aad3abe58df6155a5dc0a1bec2a2c2b161ecb2e36828529afb1eb3294c5d5f6153a1e130f7e827f4156e1eff0f5987f14a0fa0b42a8bec78b4d70a393d202297b9477321fb32baa82ab4115a6ab5045f87bfcf40a0bbf05a885d4465060b110570856ac2b66775922d082ebc3c5e167910599f554162a0c950f4a91ad2a0fb1e270a9382a6c2b36083b1ca88d14a9f7b1e952d3a5def63d666540abded8c646d323fd51a9c5eef62ee216c51c3e5aef663aa081aa5dec569c182573bd91a182b0aa77b17253ee858ef6153a0cb5045a833545af16dbd840083274130217110bb49bec4117a5d18acdec7b14182646c105095c6f6121a0a350471586f63c261d7b05d392d62bd7b153319a18330a9d7b0a8d3b2c5daf6718e5499046759af63d461dc505095eaf63bc65abd84ee82f8ad57b1f1d0ad5856cc48d552bdacac8584ac57b4d4531a050af6403e17e2be5ec327410d67285059582634542154bd8f8695212c97b156d062982ed2f17b0c9d0b098218c14c60b13061185572c17b0d0716168f8e2fe7b0b950f0983414140a15a317dd823e2ce7b1613044e8c3a43e395b3d8fff8343c10ee733da29a8d802a67b22c50b8e58cf611f20904a19ec7e6c3b4d7d3d85a88eb344f396d3d8acd87cea9a7b099f061b830fc3bbe623d0f6f918f4147e1eb33f1e87b943bca57593cd05f8f63e1a7bf93482951b4617215cf287696fe28c7b1f33291e92a4410d615b30bb99e682a47b585d3f0c588f6191a6add0e9982c54192a1e950f59832cc6c020a3f05d385e9c3f4e0867063382a6c3d36159b05cd87e6c2cf60cfb0f1382dec3ef616c7053d878ecb5ba15cf04ac9aea43f6608f30ac59a3742ee24a910435859ac2b6616730585829ccdcd2172f0b218aa742d7209b92458875a43b220a1929428222411f217293d6ec78c414095add8f818c4cad5bb685d0f999ad749eba1d250b528573cd7521fb304798562cfe3249610f1382a6ca1ba68dd8a9692376d252512922d4543769522166b0b39829cca23a48a90b9753d76fe3249611ca88749c17360a070ae282e52d6bb17710bd2858543c2a0d15222e87c0cfe3249610f138249c15361e9b0fdd82e9c2a761e7b0f0385a1c2cce5a5d0aac87f641222088924b682c2c2b66086b25489617463c55a5d854e8784c2c861765304487e4c1222525136e48e9cc15a60839059e8568c3ba9445d8ae78a03cd751585d85968c4bad0bb0a3f2ee89cf44bfda15cf370e95274e93a1e1524b08789c124e0a9b0f4d85dec198e0ba70bad82bec3c0e16870ea38599c153a17912d289f2742e5e2daf3f4e829bced3a0b69048194a1415ba0ca90f9e8a3eafd3b17710f09875942aca65b0bb4ec29bc11f20b69294285ca4140a16050a98878c4194616a30eea9cbc2f93b17710f0985d9416ca65b0ba4ec77146479549d8b8a85854b63249610f138249c15361e9b0bbd8241c2b0e0cc705d38799c15f6511d0b97964742ee21e1304d287a943f26088938048310c8a620a6f047c8adec16d216a3289894a14a4621729048256476153a31810481974c415b9511d8bb88590c49fa7e1d8ec887a9411116e1d858585c2c3e161dc50ad982ecc3f6609b30bf9823cc92c21e27054d87eec12b239512d288277cf03a0b95045285e9445e9781d84008585412da3047235882c44130272c50b8885cbabfdb1e130eac87c0c9b627f6d058587c2c2b661fb3064585e2c10360bab0b2c8bb643b8a50ed1ca892584b4a21e2704938277c15361e9b049685aec3af61e670a9d8781c2d0e52ed0e92858542b4a1da5117a87e4ce0120c430537999b43f4a172ea976c5dc42c260b9539ac85e94111222f50ab282d9414de172f04b682a946d3e0b1d0ee982c4aa1db0ba7054d8789cc6817f6db1a08789c124e0a9b0f4d87eec174e153b0f0385a1c2cce1dc50bb89b9b42c2a0d1524b68222474e609111339820e48f62361d0410887f454061dd4a4b6c559416ca0a6f0b978556416d230851fc65b9b62d4a323ca736c58542b4a1da53804599b62ee20b950ad2822243b2241890adc5c9b62c220888a936c200417561fb30ef991412b8db0c9d0eee9bc44b4f21698aa36c3434151a6daca236c576c188e15470eb88e5442f921dc9051d914642b36084713325beb616624bad31b08326c13360a9b0acd8576c14765daca5d6c26ec17760a9b05cd820ec2fb65dad9ca8875c2db5b099f2f56536b62d8e3a9912da556b613761dbb05dd82a6c2b360b9b066382e9c2a4e15a71dc88c7742e855ead864695ab2dd5b393d35c297b94cea956adae5692014c40a1ef70f6f9b4b4f8a26285365654ab6193a1d5504ee82932f95b217d158b572b62cf24104b656c2004193a0a9d0b7b9e7142ea20b51185c90414109e09e10ae796fe42c86098105d387e9c465a08a1054d8566c13321e270b63877742e86155d068188ee2c65b1fa5335850cb6153a1e7d2b58574b610323aa8b696c56543d660a3f0f6f9f144a90a317d314285bdc773279c50fd995d54109d412d8400832742f2a1f95042a82954182e17d7057b85bbc3f3e085f0b2f8797c2ebe1f5f0f80856743b62428d141887a7c9b9a1e950aca876543d660cb30b598d80415be0ba70fd38894c1536159b04568341c150e15470f138266c173e5a8d14d087c343a82159f056a85cd4146a) (ReplayFast.packedGroup 6 0xaad21e982afccb661ee536e9596ced16609b30ad985dcc17e60b0b0f4582b2c718e093f0b4693acc99856eb3a8b08330a9d670ce53b698b6bcf6c6632304b69cb0c2bc26d4d0f9e8762417fa68910be882b0c132a0a9d0eb8977042bb60a13054d85a8ca32168b3bf99902cc155e7293067291a4a816716793ee95fcce2ee61f730479833cc2b660bb30fd9831cc12e60c8b0bc5821ac103617f304c58246c3e1636af0bd5998cc2cf20aaf394982004193a0ce52e3698c8c2aba096d0b4c822f4157a15e1045487624130217d137e9598ce10020c9d3e7c83394b8da155d131685af4117a0abd04b6822a413021e2105468584cd3421d410a989bf4c155e1e592e09824fc3e1a0be11b9692b442e396fd38b09829942e220b130b9c85a843eb21f3104a9825c410461fdb219e8a77287a70b3124cc5f74e718e7213049f5b74e3bca2ed926828f13445ea081b060d8286c1a1a1f0d0ad982ecc3f66093f0f4587e2c6d5e42633b69c2abcada716792e0959b4e2ee26d130fb08238416121597062b8785c155a6203294995d4c3dca1de5176c93414123a22f5040d8306c14360d0d0ad982ecc3f6650750f4587e2c6d5e167921318279aaea77f9335a98e31c1a2e168d23d05ad4e2ee61f730479856cc17661fb3064585e2c10d6081b0b7985fcc1316091b0f858dabcfca6729304f382a34c2a75ba115c88bd32fca70801064e83394b8da155d131685af4117a08a904c09094c3cb23f0505fe82a34b74142538b09829942e220b130b9c8578416da1f590ec48254c1462082306268a774c5320a8d33428345aff270801064e8584c132a167904f39ca4c19ca0a65234985dcc3ee608f30ad982ecc3f6609730645821ac103617f304c587c2c6d5e0b133191971b42bc20b6d0b4c855743b1208a9055e85f4413021e710b8887cc42d414693840099d8c2e160bb304c5942a2e52708a533f154a4e136617b30ad987ecc2ee60b0b0f4582b2c143638c7176c8345c2d1a4cc30b098784c2f4a0ce52e898279c5b5e0a6521be8a3ec16261f3d36a68214cd1220bfd05a189dec5f261f932a7091614174d5d138b3c9cb12da2717710f099358c2c4a1e2504928575c123e0c9f0af782ab4766a1fef3609854bc2cf26a130f729684ce4260bef0f86824b485895a139c639284ad4277cf929095284e17de72138b469704aa42738c722d082fbc1a1a5c13a8b08bd32d8270c3904529ff8c3dca6413976c88bd4789a081b060d8b5bc2b660bb30f4587e2c84c57fe3b3f18971491866299068694f8c17dd67e3850a88bd4789a0acb16d7856cc2f1664a2a9f1c7e943f5e096d12e29230cd6c62daf2d71826cc2f6615b30fd985dcc17e6437d18238d1ec3f2217290ec485f44140a0cfb057d82a6c3d360cc7058398ef2b5c70801064e99d8c2ee61f730ad982ecc12e60c8b0bf98262c8d625c6d319182604ea4628fb0b4c878842e2217d10f9e82af42e5216a1050287cc415f61e9b2de859d8e10024da33db1c22a43dc24698b5b1c2c2c2e161f0b0ad982ecc3f6609b30bf9823ccbb454d63ba81830fc2fbe0c373061878b4195a09df3c3187b943bca2ed92bac8f13445ea081b060d8286c2b660bb30fd987a2c3f1636af3dd09098c9a7a16790b975098e10020c9d389187da42ed21719147d826043dba78e0bc31d51b42f2250c3269e82654122a1f150b3c85cbca81a1edf22119f88c14de75a3058585c2c3e1615b305d987ecc136617f304799f68e12da5da3840091ac49b477a9118235d68e2c261e1316d79028c2b6609b30bc58206c114a64a30532825b416260c8904299c0243f260a9b0ab18310c3c4e16a705a191d4417fa08231b9c8246c16360bb3063987dcc2d961d8b36a65928e10020a15389195d64c0a217690b1c826043dc20950a051c5dcc3d160acb0ad59330c19ca0a6504b682c742dda4b230b888c11a96471e1321788214cba4563238fb4828e4de2228faae91c7e4cfe620bfd36a65d48e100209b304c085c442bc209510ec48c9ec3ee5712384009f0342d32171110425f88e10020b690fd29088c1802171106589c88c2b660a0b058593384d119722386258752c2ef21f04a111c2004998615b304d98260411521699045288bd28847177105d385e9c3f4e0c67054d87a6c2b361f9b05ad833ec150e1e270b538256c2e76099b0b63878eccd861e310a98917243f6208893f64875043d9216ed3ce1829bc3f4a200f184b5e70e153a4c0905818328c168647510fc187fd417ea0add0bd085dd42b0a0b3d0b0259b0e2ee24ac30fd2829bc48825208a561df30ca41172c3850582c2c99c228fb16d75f30e3e6254c30ad99330e15962384ba61c5844149154c38bb88312c3a961779181a8910414dd48c3bd028e4f4f1b150c38b86923f2c18762033cc19f60c3dbe77832a3693e0ce88a4d3d04ca824543e2a16790b979190c153a0c1305098328c2d462f93332185e9c3f4e1e9b0acd8761c2d8e0add0eb1859f414de1fa50eb8878c42a627ec904868803c2dda3096b321d83f4f38146438bb88584c2d4e1ea7054d87a6c1936083b059d8599c3ae21e310a98822243a8209910b5893f443d92085305818328c2dda0ad3053682c742b564ff9100753e0e6b1a09debbc1dd60cb7f2170d269e87c54125a09df335e8bb14a5a216a717ee823e2fb071f0d1c6396fe4d20a758385d382a6c2d4e66bd2bfc5e60e166617330f72877945db222f51e2695d6410360c1b050d856cc17661fb30ee587cac2dd60b4b041585aac14960a6b1b5793414718e7ba1048e858743c3a4d3d04ca859e42e5e3c1f053794b4413be5f030be8879c43e625b02af81c3274ce06347b0aee827742a9967038654822a42eaa7510ad81c2004193a7d030654822a42aba42b904c05f40e2d32262d0bb4830d4f811750385569fff4f2060bb72ffe5e40e2ee243fd04e885744c4061e71044a82654b33209373d0187b943bca4d05048e83434a0e97a0385469500cb7421f0d15c8925842c6d62038aed87f6c15361f9b066382e9c3b4e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7306798e5142b660bb30639828ac2fe6092b0bd585ad499b635d512fc820743b1209c10bda5336e3ada533cba6dc22fc2d1a15e1040082a743ffe683529a2824b41912579b04a885dcc3ee60cf30ad982ecc18e609b30bc58206c2fe6098b05b585eacecb60a9b0aed8789cd5d60a3b0acd8266c2d8e615b04c0822a48d6209d90f3682ff49e360c02b0adc78842ed21d41045c854c42d06719abb2dc20042c261e13064d820ec198e0ba735758776c17b617db0f4d8566c1736096d0ec482bec3e4e15270f8382c748d6217d104f68260416261e210429875043f260ad51e5d978a44ef5579b840085dc43c260b110b88825b4dd36098104d9856cc17e61e8b0ad59efac3b120b1d0be8827b485e208530fc98310ce0e6719b867d8789c2e4e0b4305fe8d0f4ee616e9b85a0822a410621d890bf987fcc10160bb30fd9831cc3b561e730ec582c743b8209d90b769cdc42aaa0bfd04299c26cf1370a9b2c4dc2d6c150e154739785c26e3c260c9b0ac382e9c3a821f930b1a916c29e3716dd25ba5dc6e153a0add24588331c6e120b42ad8dc784c1936099b054d8566c3c4e1fa72da65f46ed1d60d0d14429e3acbed608ad05df92fac162a0c951b0082e9c2f4e1fa704339fc644bda5b19054d87a6c2b360b9b042d8576c19f61e270b938256c16f616c7053d8256480960baf3c0d87e448bd609b30ad985dcc608d781b840085dc4153a7beb0ad9826ccd5d60951058885c4413020c8905a0822243a821eb126f55efae17e65beb8644825b4a0954beb9593925843c4e1527054d8566c198e0bdb3f75537ae2c6a17a10b9a87864524145eb840082b843dc209810f10875042a620ad51e5d85882fdd76aeb182385dc416220c890444855943d624fd104d28eb1ad5d717710fb982ecc2fe60c89044487ac414e2096d0af0966c2e9d7177104b28eb1c89d77e1d39625e3ae3b2a58eb95938e542d1d77f6b0546983acfe323950b075d5dacbed608bebfb5c78b4dec95f6ba7de8894cc1fa51611e1c55dae718e69050f1693ef4c1fa3ed4b5b5c5eac18e60cf322d054dae3ffe0b0f0f5985a3afad7177104a08550413a215d13101879c2cad70a9d0f099f7f48a5609290a94874a416521f670eab823dc181e090f0647821042d1e1ef70ae287acc155a59ab068a82254132a3951306c902ac18761e3b060987a6c3f360b7b063387e4c465e15633995875dae0d71771044487a94f755406b8f5891eac2bf60a9b0aed87fec2d4e672b0f3851eae3d620844bdd5c5dc43c2608890f188281419f60afb054d87a6c3db60ba70eed87a9c3ce20c13050998aac2b6159ab8bb88784cda567b2b365587c542cf209773c7990aac1112632b041d878ec15361f9b067d85a9c18ce72ab8b028304cc5570ca31c8650aaeea561d770fd29ca4ad9571771379582a6c107608893a95875dc815661bd04bb82294f1e61fa533f1502ae134a0ca3306c8a772de5715db0ffd85a9c3ae2672b85ca8201414257b2bb984875dcc6560b653995c25dcf1e67e22b195c5dc41112083b1846830eada571e310f5298462ea571eb117b6855c2ca5708bd045c514ae153a66cb0b2a8795412aa0a170feb87bbc14be155f066f85b7c133e1fc50f5982ab43c26682b1c638767c2d1a0b35068387c1c15360b9b0ac382e9c2b4e0c1305098328c3f260a33061983032d0571771064e85dcc3ee608f30ad982ecc3f660c8b06258752c10d617f304c587c2c6d5e1779045295d64b8da39fd0b5e832f4191215e105469fa64166a179f068387c1c12da0a9b05cd87624107617db0be88e54411121e710f5887cc4150a0c6eb365d6ecc2efe16570b4f87bfc3f6e17ff051f85714cf161d33058a832542b2a1d951b0082e9c2f4e1fa7043382a6c3d36159b05cd833ec1a0e1e270b9382dec13361f7b0b63829ec12b27a4b0bb987dcc11e60cf30ad982ecc3f660c7304d98322c10d6098b0f858dabc1396238504008327419ca5c6d0aae898b42e5208a904c0878843a8215310502823e48c970c893fd95e92e718e08bf0b469ccd49f7a0bbf28be9012c175e7e2304779ca4c19ca469304b6826cc2b660bf3182387e441912504b8ec485f44ff65404b8b218aa746f1a343d0ea08e91c765a3cbab3c5dbfcce3167cf91c63822fc2d1a2b271ca89762c9a0a091d23d95762e2ee2798b064482294111267e305b282ebaf31725470e9299f8cee160baeb8c5c5e9419ca1ee53f455062e2d1a4990bf45c2004b6160baf3b8585dcc3ee615b305d9826cc1916098b0f2c99c4413021e2106448fc1417fa0a8d0bb88811c15861d410f138549c2a620a9b0acd820ec3f760bdb1ca88222412b20a710ba49cb12ee1715e104a882c445e9a164331c856c2e14ca1fa504779e42c718e4693045f9a9442d1a2b2712f68e544e66a0bbf04b69b9caf2170801064e8584c2ee61f730479856cc17661fb304d9825cc1916086b040d85bcc2fe6098b0f858dabcb8da0b133191857842aba0b6d0b4c87624157a08a90be8828c4130217110b5087cc4125a7a0505468a214fe32496119ea97f42dfe7161304ca824543e2a167905d79e3cce5260ce5053287e9411de46f30bb987dcc11e615b305d987ecc103616f30bf98262c3e1636af058998c8c2bc20b6d0b4c8762411520a312861824b4f40a70f3144251bce2c2638c72349822fc136617b3352885a342b661fb30b8682c2c14362daf05899a0d416da70f2bc79c7b943bca6412b479c78c47bca0a70b879c2004193a1613373985dcc3ee615b305d9826cc12e60c8b0bc5821ac11d6081b0bf98262c12365c6d058991ac4c64615e10aae9d48cdb7a09810b4c82af42fa21e390fac85a8412a61f310411829c447ee6f0cb739c5dc42c261e132349826cc2f6615b30fd982fcc3d160acb050d8c11c16260b110fc883224da9a08530ec482ff42fa27fb30fc989dec3c4e7073854d820ec16764b7104445fece2ee20ba7063382a6c3f3615db0f1d8be028f671ee50ef2941d2b7671fc50f5999b4c152e1737063f875fc3bbe) (ReplayFast.packedGroup 6 0x1dbb05dd82a6c2b360b9b06638549c2b4e7350bbf3c5dc412120d0931f351f9e3bbe15ef31f38785c97cf55ad1d549e79c14b163e79372956b42bb61fdb1d548296415361f9b06638769cedcd79e7a6d69db9c2d4e1da7054d87e6c1936083b0fed8e5443ae270670ab85db9ecab20a9cab73c7cac2d5660d91c785eb9e99ce092d0b0b87a7c13de084f0b7b82f7cf9cf332d2e73c5eccd8a26350a673d139c2bde0c370eef9efe289cf1e9f05ef857bc2c2e50513873c2004109e1e170b7b831e4f6ce1ee50ef287f94789a57593e9e934f2f6cf635121629ae14808a5ee51f9c90d543dbd4367b33685854b4b95d678fd4877a43a814d678fff82de42af21d4eb2b3c5dc4c40660fd3d33875c4dcce1e310a988d57c3a8209bb0b5888a7adccf0c9b04cd82a6c2b3616a70fd39e702f4cf4cfd0ab85699e6d326facb533c7f948f654a6785d387e9c1536159b04dd8266c2d8e355eb633ce31c3e1a7a04ba33c2a74cc0a15e904b28250c7afa0add04068c782e0cf15a116d45419e13760d0734e08296418b20cb5045a8271c14420ba11a2c51e9eaf820c12bdd3c296457ea0c58b5d3c7fb42fda33c4b9d3c784c166a0d070b8387c1c1536159b05cd82e9c2a4e15a727105169e3a6a0ad50ea0826842c1949a78b5382a6c107661a79ca898df2834f0a9d2a539b29c2bae0b8f0556875e4dd6669a128b082b0c12061f83056e8331c153609bb06839729eca4208b4b653dd6443af2175727e05529e2ee20b09067382ab43af26920b453ce5b42c8948a784b485cf4178e17c70acd82e6c3d0e1efb0bba82f041a0957278f138249c2a4e0a9b0f4d8566c19361dc70b83875047976173cbe93da944858a78d8b693d4904c5c22fbd2a885549eb8b21feeb293c2c64ec4d45278ec382832f24f1f15044a85854acf549278b09827b4162642f1040d85c442b66177304a85389e11620c84bb13c2a743ffe1db1067c85714b18e09290a9482ca43ece1d57047b8303c121e0b0f0647821042d1e536b0f7b82ab4cad61fe50aa2875dc998e0bf72be3824b4151a62c727e3c7c34bb8e15f6abe3c784c1a2a089504ca8e544d38e40ab0f1d831143f361563063387e4abb8f1e133763824543e2a69c723d583114e0d6156336845a71e3c2615fb0efd82a6c3d360cfb0b5385e9ce5556ec78f0999a1453ba0c1306518558c3f260c670fcd878ece0d61565203558b1ed70a393d2f7290114858a74c6a663c2cc4d53174c79c639e3642bee7d550b3c825dab18f0a9d0f0987ffcdfb64747046e8264c2b260c5705db857fc3d660c3f055697ff28e8f6b473efe5ed1e155a5efcada3c7ffc3fbd6b478f5985784f28e0d0d05468267c3bbe15ef268285d44ca8e1e2d3d025951e186e70d924025e51eb30e7c4704cf8777c2fbe15ef3923878b4a40e656b0b978785c2a8a1679053782594fe3239512b3d940343dbd72478b97859e4b7422b9129cc5f11e155a656b0aa29361cc08e67870ff38575c123e152f1d9a89714ada6500d05f75811e152e1737063f82abc87a627252b6994034127d6787bdc38565ceaf97b878bb89761c9f821f6104708279c2bce167904b29cb12bb0f08d70b3c9854a9b0f0a9d0b2a879543dde0a5f0aaf9501ab30f0c39394387f9c2bae1eef048f857bc153a0aad32b58ecd42a8a1faf30fd826544b8a69a12a069b7ec17dd7287854e8784ce90e1f5d0ec98565ca6fa17dea643c3224d36174878bb885e449ff661073103879042e12508705568785aa10f1e1732b5855142bce65072e83950341a2e4bbb0b538569cf60f0a9b05cd8331c3e0e63bcb983c784c3fda0b750bba87d4c19d95d07aa8385a9c15360cc71e325541ecd7a3e64b283d5e84b74247a115c88345cc53237991e778f992c20f17710aa0827443ba20bd1068485fc4a40e7d6b300182654b7422b9130ba92584f01952078556830dac40f0a9d3bfd859543caa0a5f2a039d01e155a099eaa03c784ccad6099f0aa282cd418de0d070f8382a6c17360ba70ad38304cc5560a12a7fdc7f94f1e577fb854e953eccad61ddf0aa282ab42ade43d330fd89c94132a540d34d0824fcdbf76eb328b09d7ee3f060ac3048182b74198e0a9b0683927ee116a0cb50b1a89ce2c3f70a9d055690bec153615db0b538304c14261d630b5182b74138e1f9b0bcd855c43ae209b1142350bee153a0cc731be8304c14261d632e6c553ee2ee245bb04a885dcc3ee615b305d9826cc2f16086b04c593f04ab76540d32b587b7c15ca09e50aa299364d6760a6f04ef95eecf2f61615048a855943aca7f1924b09cf44d2e208890f1891cc2f2f7567b0f8a929ec2bb60a9b041d832242ee2088936dd9c0243d6215312884559eefe3273d134b882e543f0609a53e38529ee191208012fdd85604168209810bb4822e42d06447b054d820ecd5d5447b864e8789c2d4e0b4305fe9c7c4120609d90ff19adc4d2115fbba6dd8266c2b360a3b357555eeec4064bbb0b5382a6c3ae2153136dd52eee18260a130ab18758c194616a317c99dc6adb770c9b26ddc75043c424b3aaaddc78b4f4b257f8a2ddc2c442e2271bb27e0950eca37571bb84f2995aaa3774c3b32b587b7cc9b2154504ef829bc967615b305f9856ac3c366b3b04008584c1912096d0ec482c742fa208310b76826042f661fb3050d95cec15361e270b5392584122a2c1104299bcec17fa673138f85bcee3c264f3bbf989fecc3f25573b8bb8820ec167608890ab292c22d67709952c7552cee10020c9d0fff826cc10d6098105a0822a41912096d0418876242fe61ff3040582ecc3f660c730ed5879cc3b161f6b058e8770413b216ed0aaa82d5417fa155d060187cf410a6589b054d820ec72a2083b2e7882454b2e14c3b8f16824b49f05543b8f868e31cc53235d512fc87dcccad6081d05d982794c9b217f333fc8277adfb708010fff85b7c2efe16570eff85a7c3dfe1fb70bff995ac147e1fe50572827942a8a08ef0bc89f46c132a1595048a87c542cf20baf3a6d87c34718e0be135de98a642ee6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x168d33a75ecbe155a261d3597c2a343f8a422f04ca9f8bcf4b21feebe97d30bc665a0aad0ee285dc4d25e0909065b89b949aea5484b497da8bc132a6e2f05469f8bc766a1feebf17ddcd4631a1716b717c7634a45e462f04cb8f994a909462f85469dcd2f45f23c505469ef02d45f422f0ec69ab3ca45f1e1f12e295212845f0a8d34d09a4843fce5526a617d20bc132e0cb70f0f8253c2f8a582f8ebc82ab497cd482fb017959043a5a5484b017c7f14d79e0aad3be79bf3e2eae1d7923675df3eb79e09950ebc82e3c631a0a4eade7d873cd59d6bcf8400859b4125a6905256797b3c17c226ed18b682304e39e2ed9040d8586c2b660c730f15858ac852171cf844e888f470e161cf8ff382e3c155a50ceaf67cd0d48d9e0aad356787f9ca19e0b8ea367c5d5c155a77e6ad67c2ab4d59f0a8d349052b3e819e414f1eea876ac1766092b0f758778410020c9d13769fd3c62da1f4104608553414ea0bdd2a585433e151a674eb067c23042f6940cf8ff29893afe9f1dab0bd582ecc18e617f306799113ace9f481734d094d3c2b4e0b9b0f839729ae69f516119c154d3ea0ce2c2d365050d3e2ece0c17064b8265c10ae76270b735553e3e1a09f6b2a7d949c3ead454f854d87a6c3c4e17a7183e5253e3dca1de51e2695d64cc2d414f8f95822ac2b660bb30ed594e12ec9f172d2a4295904b09e166d0b9682274a90a690529365493e151a54a6b127c7b943bca0815176c95d64103615b305f987784889f26ed33fc8c5b2b09f1ee50ef282054aeb23f38a827d663c9b1d604f8b0982c94f41e1f29149a857e418ca1e5905898314cbca17b8f863282c4ab71f65270b675ae3e14364616a5c7c7a3c801a09b5043c9763c9a0a4044aec7c21e49a0a6eaca6c7c777c2bde0c3704ef87f14195a2b8cacc7c7634187e16133e07876e4132a09150f8a82a5412f21d790b3c87a7c2bde0c370f0b8777c2dee0bdf04f78577c2c2e0837041f8213c2b9e172f32938ccb4136617b30539856cc3f66167305f987a2c159615ab0f0d8286c2cd62ed9049690e14a97a0a510f6f94c3c10a64b0f8589827b4612d530f8f099e43c612e16ed060e8229419121d890be88a4d49e760a6ebc87c584c17fa096d058e827b4162608a52d078dce43b1209d906638208c2fa217291e7e5183e3f4a0884bd07c2d14cd615a0f864e82a7417fa09031b9c82b743a465b70be07da85c3c5a1ddf0f4f857bc186e1e170b7b82f7c13de15df0b0b820dc107e5e970fe285dc4d5ae15cf043c9bb5c89ee084f1996826cc2f665ce72a5e856cc3f660d0d3f8c9b3643dbe15ab050d8e5443c4e0927176c9cf4415361e9b0fdd82e9c2cce09592e7b874942c2a76f7227585cbaedef16130f09826943f2616d30589879b4163a16ed2e78829bc3f4a15451e26573de172a08a50bd28f1342a8a7e9d0537513de153a1e13058c9299cc0ee524122bb9b5dcbaee0cc7056382a6c3d3609bb0f1385a9c154e3aa9066182b0c14fa09330fc98754c8ea217850671575deec0a355eb6bbcf8f450d20a9b041d8e544ec6d45778f099d9dc198e0a9b04dd8789c2d4e0a59066182b0c11a61f9306199f0a2ecef1e13143482a6c194e6c770fc98d57c3b760bbb0acd82e6c2a4e15a73cc28330ad8ef1e130b8985d4c11a60ac30a938566c3b7609a71d5482964aac24984b03bc3434900a17710f0999adc198e0ac70b638271c15361e9b0acd87e6c2bb609bb0ffd85a9c154e0a3b0bcd8eaa414b239513f5b82e54afae1f490ab287d94bfa21f9321968338c180a0812bf5bc5dc43d4a17f90fd4822245e861d40b35bc784c926e08950b0a992dc19360a9b04dd8289c3c4e0a592a228ed843c261713062194612c96f17710f098d57c13761dbb05dd82a6c2b360b9b041d8329c2a4e15a7219b85c4c3d4a15e1044489bb43aa2316d058882d043a8216b127e850cde153a1e130fc982e942ea608d323a885d0c10fa0ce30b7a87bd4ae754937b3eb82a6c19361e5b041d85dec194e3951231b9d8de172a0c070acd8b57a8c6f17710f098d57c2b761dbb05dd87a6c2b360b9b057d8301c2fb615a72beb855943eca3b4d0664823e43f265fd1054e854c419461d4123a88581419c6395f0b3e85e82afaf38410bb859f5e2ee215db04dd87fec2d4e3aa9052c8d57c2d36099b0f4d8566c13b60a3b1ca882e5493ae0bf124d285684170a15b0a4ebc5dc4153a1e13044487d943f26432d15545bb5eac8216612e73952f4109e0d0d366c959143dbd6ad78eac91e5c2e5e17b9332b8213c82ae39512a6b82e9cbcae1fa6aa6bc5a94f1ae0a9b346b5e35e137658d78ed482962d1af1771064d87eec2ef617fb066385564717215bb0edd87a6c2b361e7b057d8301c2a4e0b952cab82fc4baae1d65047c878c4cb095d57854e8784c3f2608e50b819f4142e8617a91d205655e2ee21e13044487d943f2617033b425055e10760a3b2f2bc2a6c2b3609bb04cd85b1c717166579996876cc2f665ce72a5e82ecc3f660d0d3f8c9b36410a21edf0fc582a2c72a21e2704939cf443e064db10b2c943b415361e9b1c80854ec3c0e16870537939b42ee20b9539ac8968a8f2f4a9704278ccb4b9ce54bd06869fc64d9b21edf1ca88789c124e73d10f81936c4a1da1643054d87a6c2d761d7b0f33854ec3c0e16870b3390d9abd2f4f17068698814900a70e70be29a014f42e172f0ae792a5e540209bb0edd82a6c2b36083b0ebd8331c174e0c070a939e25c72a25f16bc4bc5dc43c2616150ad28769411121f93052187644e8095f178f099e01417294f17ac8b8213c18f21fc5387385c343e1a7f19366c934f43dbe39510f138249c2a8a0a9b0f4d829bc174e16673c939fa74acf559178be29445c3e1a54450f6f5445eb9ce7a170ae798c64c5795e1784dd876ec1536159b06638f6e2cc2f7d3d04005185e5db24384bd0bc21e49a0a79c4b50bc577c982e0d0d0af78777c3f8a1f0d23d087b7ad82f09a105065305e107e08370fe291f9cf5cd4417843c85ee42d9e2a010a975205e1376) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bad0f4d82e6c3f361e070ad38221c1426ce01065a6e40618f2332d314cbb804d619a9018f098549c3f4e0cc333d082b0ba2030a9d0b2a87954e74da101854e85724e0fe09290594b7806125a4cc705fb7b80616224854d700c2a351c01ce018fa682f531c031ef773007d8062e1a7ce72b7f758062d4a1f0339de798062b92707ed300c7ffce0fe0b5f4d007e8063cf2da00dd00c29e486b1da01945c8316334031fc510ba7a8063ffe09bf0fe29b3fde8020d15044a8e544c1b23e3d041d82a6c1376092d0fff9c57c3a9e0c790fef9b7fcd381f4018fff93ffc18f21d4f043c85ee4145e09af68008a8042ae209bb05dd9a7fc15360b9b05d38569cf381d0018aed85f6c3fb60a9b05cd87e6c198e0bbb0ed39c57a9fff1fff0496957fc2bb617db0fed82a6c17361f9b066382eec3b4e5cff2da398dfcdbff0d0d2e738ccb4c3fd55ff8ab89ebfcb9ce1fff20ff87f7ad3ff0cc71fd482a6c2b427484b0ffc7ffceefd41ff8fff99bfc665a721f059f822349f8156ffbb5f9007acdff1fff32b38753af5ff1fff068687f7cf78269c1054d9e5fc3d421da12bbf573fee2be1d4eb67fc26542ee260fd3101875c42ae21e310a989b99c3a8216b10444820ec3c760a9b0fcd85a9c18ce79c0bbbfdc87ce6f9577f8f098561c2e8e0cc705d39770418263b9138988f502c6ff15db0bed87f6c15360b9b0fcd8331c3e0e1da723d39697af2ff1771064d87b6c10760c870ac38331c174e1d412d2f9869c670231dd1dc8966f4182657c1058387c1c3d360b9b0b438751c2fb61d710ab8830842c6215b1100d823242e9208f53728561fec09e0b250f948a5f2e0ff0a9d0f599a4fc2f2a16550f2a82554102e0a1705eb833dc15de1eef062f8297c12be155f046f8337c170268bf375f876e412f21d7904e787e3cc03e332d3a038267c3e6a1f0705cd8569ccd7a179f04969739add7f54bf05468267aed7f1fe5040a9253acd7f1e13068a8225472a260d9041d878ec18260a13054d87e6c3c4e0c67056191884198554bf8ee28267c155a73a6bc5fc7af42b0558bf8fdc9807ad17f0d0d285f8267ae17f5b953c8c542fe2ee21e130ff687f14155a0b3539d382c1c3e0e099504bc82de43d360b9b0bad85a1c3a8e17db0ad387c3453ba1d9f0eb8917245c460b750ea987e242e9a0cecb49fc784cdc7e1d9305c98565cbc7e0aad0bef578fefffa17deb71fc5dc43c26504f3f2f87ab42f5a086d06368225c152e1d370b9b87fdc103e085f043f855fc3afe0c090fe282ab4a9be47df37ef824fca97a603f063c9ff7ac07f721f19969ff7e3c9e0a8d30af5bf7e153a168d28b09baccd34275faa3efc76e4132a09790ebc82de43f9e1e4f32938ccb414c209b30ed985ecca97a15b305d987ecc127e1dcb0f95856ac3c3616ab050d85a345db23b252ee082afc53ba0c13041185e8c9ade0c9d0eb8855c42fa21f3104b682c742a9a1e4d0baa87b342fba7a44aa6fd657c3b7209950f8a825e43af2167905bc87f3c3c9e0aaf32938ccb4136617b312d2856cc3f660cc70bb982fcc14360a9b176c8576c1a0e1d710be89d57c127e290513925d57e17c21f0d0ea8897e4103a40b8acafd257c3b1a2724a4afc2a34fd89715f852c9db9c18b1615f8be299d3a82bf24b904dd5f97e153a1e13392f8770c2b260c5705db82a34b4bd7a5f8ebc9729ab4bf1fc505569269c53b9725fa22f833442ace1ed7364f5f17e3c9a164d0e9185d5298bf0c9d06169d2641059645f8f86828da88bf080105b89767c12c215610eb0857c43be2096705f385a5c2f2e1fc505569327cef7a43af048b82c5c11ce1f0d0496831e43aa21773106694af2bb3f729f064b82cdc2fee0c1f0fcf87f14155a4c9f3bde90ebc3c7e24dd065f8593c125a44510ad585eac2b660c7304d9833cc665a38c70be7825e4c7f9729fa8289d27c2ece15570bbb9b27ab93f1eb118d85b27e3f8a43fca64fc5a34923d749f864e9ffbcae3e0c5d04cb832dc3c3e1fc5055690ebc129e0c7905469247c9afa153f0f869eed2ae3f711f0fe29bf3c963e0b8f0ebc9873a963f631f042b960bc169d631fbe8f876e4b59d7d1fa9279547c155a43af3bde8293aaa3f691f055690ebc189e092d390f5a47e2d1a41a6a48fdacecdb5d711f858c831e4c43e1fe70aeb85bbc113e5b8f0fe282ab412f2521f04969c87c17de168d39a75c87e3e1a7944a90fd3af43fdd621fb1fe82a5412f2434f05469e1d49f8217d732a75907e193a1725061894ef42bf2154d0b70877742ea9601f8eac9949a803f60251ed75ffbed4de0d0d33f75bfbe2ef20a84a7f7c23042c9977ef84dd8b0b4dd0967efa6f7878b4bbde1f0d21b787f14571a69211f32826543e2a7a2eaef7c575c125a636ea6f7c5dc42c261e132db785894124a1fe70aeb85bbc3c3e089f0fe282ab43e1a1e51052882fbcbe5e636f2b6994584665a152f04d985ecc14e615b30fd9859cc17e60acb0ad58786c1436166b176c825b4163a09ed058982a943b1229350be887ebcc3f60995056182ff4b41e373906638208c15367bd0adb7c7c3414a2436f31b7955bcccdd636f85569acba86df16370fe282ab44dca4d6f8aed9ec1c2fb5556f860b87f14155a54a734908ccb4132a097904d985b9c2b660bf304b6822943b1217d13101875c2ccdf4d7d04ca82a54155a7734b537c2004193a67af0fca8215418aa0a55060b85f5c2dde165f0baf856743f8a0aad15c68bac4173e32a9176c8cfc410360c1b068a82254132a15b305d995b9acf5f45af042b876dc113e1fc5055682a34f04209953b9a50ebe3af24be6bed7c20042e8260ceb6d7c2ab4bb82516111299a2bacb5f0bd50b9a516be935e0c79043c87f14bd9d49afbe979ecbc3b1a0aad21578ccb43f8a56af0f0f89714b9cd56afb5578b9947cca61750b4696a42d55f5ce704cb832dc2a7e168d27e050abebe5e1fc537e7942bc189e0ce70b4694584d67622532ee09a2bef78231dd1dc882d0aa15f1d7925f39a4842d1a0d16af97c575c171e17c50ebc87f9c17de) (ReplayFast.packedGroup 6 0xf9618f869d93b72c3ad41067376586153ade61399e98b842e6a551105618331c3c7a0a9b4b30826ec6431c161864d87f1c3a8208190abe779861a0e0887054d87e6c19360cc70bdd8d57b6cc3094576307598678fa1612cb30fa98415360cc705d38d80460fa3e3904939ea642e69ea618b038341ccb5dca6185e2bb18314c30a9d052c8316410d230ecc930c571453d1e26186638271c15361f9b04dd85e6c18b25d67052c7b186153a1e130fff876c57342175d0f7e827f411fe152d0bef87c35e741f8618400832742c26166d69a0984357d02b78174c0b9d05130217e3304cbdb0468de0beb0fd9856cc17661ff305d582bac1a361e6b0b05822ac163abb81388c8794c2b6a17fd48d0829342aba67f9061887b34130215a96f607ce87e982eda10aa7875e42b92dda10b36b1b0417ca09e57990776863d7e08ad56d07b686118ad1c0d6d0fdf043a8a0b6f059892eb418b23f590bf48326c15361e27223687d0b7343a62105f285f9413ca08c50ea2b8683134308010516875b42e42cd40c8d0fff041939e1a18a9682005f64286a10ebc8d0d412f21f0d2a5e9003417c269051eea89bb43b56098105d987d042fe6daa0c350eaa842e9e9aa1042776a863ada1d88cd50e2c852e420a4ed550ed284187e1f6f6950a2c843b7dd2a1845682cc4975a67c91d54829641936252d0bf487ea415361eb1228c8576c2f9221b4da50f9c8414de94a18bb887fb45f7aed41195a826ec2b761dbb05dd82a6c3d36159b05cd8326c1076177b05d382bec180e0947399e8e544f77a16ad0598829c43d6209b10444875043d4a1fa93f9e65c86115a236cf390e2c850e42be210f3761c86115a5a66fd90c7ffc2bfe1fdf0ea785dbdea42bd214590c59b5e6431f0d4b108f753a6430c59052cbf4842fd21fa9140060c86508e5fd0fe90dee9c1539bd21854e87ffc137e08ad05988da64975a7ba6fa90c20043ffe1e79053c87c34a97a0a2f04d79a4147baa6c6705f0856ac3b5626ed0ea8856cc176609810648828ac125608c10b5a98d63fc431e236dc06f8865f7aed4104dd876ec1536159b064d82e9c2a4e733d1bcc65886e43e1de13fa7698862a5afa20e310c2f8cf17a17e2fd10c20042c261fff7f6087c35e982d1c104e48c0f462fa43851eea87ecc2b561dab0be585cac3d56156b0ad982ecc131a0a2b0495ba08417c61de36fe087df4f97a1d6d23fc8244c18a616b5149c88bbbd0430c9d0b098218c14c678bd0589855742fc6156d0f6e8577496a20bb4ffe0c298d3f82155cefe0deaf419399fc18b098218cf17a0b130bfe88173ef830c9d0ae48c0f462fa43851eea87ecc2b561dab0b9587aac2b660bb304c6828ac12568dc10b5a91fe42abac3c13c5e96af387830c9d0b098778c2fc608630f6e857741626156d7fa063706193a16134ce08778c2fc60863053182c4c2aba156d0bfe85774176999c1864e8584cf17a0be304ee9f2f418a64850e8e0c27257a8191c184568ff546d3235393bfa94903fd83166d0f86b1b03bd831fff254882ba43d321fbd05dc82e0bed830c9d0f95856ac3bd6bf41058e69b07ce824a90e360c32742c261fff7a6082724607a317d21c28f755ea821fb30ad5876ac3d5615b305d9824ac16d6acc13c5e827741446b0c10aae6b3063bc608630531b9303e983081b0ad9856ac13923dd4f260c584c162609c9064e8c0f462fa3dd57aa0855743b561edd05d98246c6e71b0c1858982af413da2a1167a087e341406ff418ef0829d37e831de30bf1832f4139a52ad0aae73d06163a1fcd0ed582134176617f3205c79d062c26086b0535856cc3f6615ab0ef58286c163a09ed058982a941446de410ef174d076f02166d74c0982643f661ff3068d9a2637a834d512548bb6033a8317e90bd07b5064fea0a9cd6a0c57250081cd41bed7826031a8317c10ab47d5062cda7cacdaa0c2cb50701d5418fffa98043bfde541b83f87bfb4a831e130fe997a130a8315db05ed82a6c2b360cc705d38549c6c023b00c4a0d52f46659f141b83f8595b6283092d05df82a346d323fd527de8a393028308ad1eb67f9063e4a0b12df20cccb4aea9de418f36b39033c83a60175007b906e0fe17fed720c85d5d401ce418400832743b961f2b0ad58786c65060b1d04a982734149a1e4d04e085f742b6a1754d520c2a743ffe09290e9482ca43ece1d57048782c3c191e0b5d6620878b42a5a168f29b5877151901cc41da20a9104151a1ef6da20c74cc3e66168f6fc087bdb4883d041064a87a54a6d61eb31b0082314174e0a9b067d9b864a13208230b02741063deebf81057182314dc3280418f86952f5fb01bf818b47b7e063b8a9f818556a3203df0309230b11b3e06193a161305318e53b6f03166d0511ba6032f03fb810f9987bdd8f031fff6ec087f7bf7031f0d4dc06ee062ada3738edc0c755414999b818fffb4e043fbdab818fffbea043b2d8b818b09877ac6e7a17eae9c0c7bdc2c2e08372a42bf605bb0183818b36b5603fb030c79199699bd3bb03707f051f67606115a57bcf6c0cc5f496323dd505f1856ac776278bceac0c22742b560bab0ad987ecc10d617eb25489f2b3b3030c4b0ea59bfbbd30316135f4082c4d1303086304f682c75a30315ab05d5856cc3f66086b0bf592a4417c5be81840d8286c2b661fb30ef5829adcd024a9132e46da0611e20b70eb40c7c0d2d0316a5109979a06193a0a6b3106982630d0308c55d407ea06e0fe0a56dd40c31e43aa217730479833cc2b661fb30639821ac103617eb304c85eac95228281b39e82f8bf903499134c89dfbc196a08b5062c82b54b2418c818571ab80542020a9d4700b4405cc0208290494854a43a520b670fb38255c3aae1f77057b8203c3c1e088f0ec087574cd7e15c94180b4c042f320c77063cb3c04b72a2904e780c2fddac021677300f99a14b72a332d05098304c196a09b30411aa4042aaa15b30acd87cac17b61d710be89b0e3a6031dbb05dd8566c1736a90125de60c062bee1f0d2a42ae40418ee17990add82eec2f76))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42c50ad5856cc1366332d1f9c66cc6129e1d7905efab4c43e1a87210b5f859b57c42c3310b31875bb86631fff18be8227417c60bab0fbe87ecc2ad5ad318ea2af8843add8d318ed882a7574621e2d5c98824a41652152d0b4794dadbc01b9318fffa24c5a2620b1f0a96b24c6e0fe169ec498c7ffc172e152d78a0744c63ffede310b5b8343c1a3e0a7f6ee882b8d5061de318a96bb905ca82707f0b6f87edc2efe0a3f6318826542b2a60fd1b82718c762820a3ec318c2a34125a6834dd18c200416e21fff7e1882a042d021ef104f88255c2d6e09b76118a88c6e0fe17b6e118c2b8d04631f0d6c487f0c63ffed8310f568325c166e080f060f8317c3f7e0a7f04bfa8d84118a1d450b27825bc3af2be210aef760c63e1abfd0cc18c7505d0631fa93a906a0c63ffe09ff0ecb82e5c3d6e0d0f05878347c163e1d5f05af859fd6cc1bfd1854ebcb45dec2d55150e8ae745bba293d10494854a43a520b2905b38755c11ee0af706078243c111e0c8f05aeb3104d20a09790b3ca2504ed7993d1d5c0b0d84e0fe5485056faf743fba38941390f6f746665a721eeee8c7ffc13fe15ff0ecb87adc161e0b1f0eaf82d7c2cfe08ff0eff87f7c155a7b4757206e7463ffe89d104ff8765c3abe8b2160e8627475da2ab8161b09c1fd83a20adf4590687463ffebf60e0e8c7ffddda21eb70587859fd1ec21dfef768e1b455da308f706078243c191e168f0f7b831dca6d6a6d18556875e5190186d1f720b9504e0fec7810b6f87edc2efe169f4b9082efbe5a30801064e82b8c118a1d456e68878a416ee170f18beb1543b9a31fff59a8afd4531a2d8910b618215c3b6e088f044f8237c2afe0aff04ff82d3c107eff510adf663463ffe1795060b85f5c15ee16ef042f8797c3abe1f5f0f4f85e3c173eff518ebca1c837ea3080105b8832742cda089d0ed582eac17661fb30495822ad36a2d8910fca8315414aa17b505448593336a30c9d0b0987b0c1386099d0bce8d6e366a31fff041285f9c13ae1f7705778207c2c3e0d1f0f8f8763c2f5e09ef0ebcaf8831aa30801069082ac36aa3707f056f755463ffe082906879c1fc151dc5518400832743ffe1e810414830a4145216290bb38555c2eee0cf70ffb8583c1a1e1f0f60a8c78042e021d9d042ea7943bca30b191d4d679467baaf4c135c7876ac3f561fb305d9859cc3de615f30aa585d2c2e561eab0ab5827ac2fe6098b049582dac123615cb7ac8859b51722ba9165c8aee442aee0ac50ed882dc42c26d7910b7bb41443bc60a230589827b4533ae8515c2887e34185a1f7105586e1463ffe1de104528dbb3d0a30a151bfb82ac43bc20c2d042687623a0a31613043185b8c16267119053b85dc4154a0c890ef0876242fa20a8d42a09fc656f2337812fe875e463ffe0b190fbe79e462c2615230ef1827e410c6fe40ddc8c584c2cc61de304428288cf71dcb919a178584b1723094504628751410ee15770ebca52845f7ad32104dd876ec1536159b064d82e9c2a4e5b3d1bcc7d6463bee098d0ed8b6644128a08c50ea2821dc2aee1d795748766477522fa91043b82f157d22ac910b9282dc42c2609f90b1187dc416260ab104f68d2f37d230a315b48b3a442aeeae91c390a52839d2316633782855b44999b6918b0987ffdb922086305898594c3efa17e2fd48c2c651521ba918edc825e414ee0be1066c83394401d8a918b7b822b4533a0a8d6a4864a4724c215db05ed82a6c2b360ba70603895f3b92316130ef18594cde09ac918b098598c3bc608850b119ee3ba9234fbd3a4082b0c17fab891053b857153b01b89185f085b63b1230a9d0fffadc441252152905b387d9c12ae1d57047b8303c161e1ef776d08f75418ee1d796ef082fdc178a6055045682cc49759b7118fffbac443b2e0b970b5b87adc163e0b5f0b3fbb6853623ca610ea77ac47bc221e4104b08559c2b2e0c570f0bbb684607a548534828f755e9826b8f0673856ac3b561fb30ebc856cc176615f30b9587aac1456092b048da6f84128a0be504f2833143a8a91a10af3bf045b7c2098d0b8b822b41662201d0f98ad7847e7216b544d077846153a1e136e7082c643af2a1e1630882374132615930fcb82edd94c1c611e6088550412ce0ab7061b8f755e9829be104a282f9413ca0cc50ea282b5df82226e50456b6f84126dfc118aed85f6c15360b9b066382eedda81cc11854e8784d48221f5d0ec982e4c3d2eca60d208c2a757fc216550f2a8205c3dde0a5f04cf8f755bbc2179f7808c22b43e6a0d070f8382a6c1736083b0bed8e54524c1bfe1f5f08225c3bbe3dd57a60a6f84128a0be504f2833143a8a156f6f308bef5b7c20abf045689413b7c3166d4b1066f8773c2f7c0f5f0fd78417ce15ef1eeabd305bbc21fef7be0825143a8a1faf0456b79845f7a2504eef0c59b51bc2c6c105f2827952c418de18662be583ebc352bd6cf06d78610021eed1f9c87784d57a0d210ea8822441561b9e18b36b1b03b3c3080105b882f1594c215610eb08754410f217b90573add843dcda1e1840082dc419a20ad10b6887b443dae0bd70e9b822dc2b6e08375370825143a8abe21066b69b87170224bd6d70878dd75c30bc54b9076b86193a166d7aa0822742b561dab0ad982ecc1556081b045587935fc4278bd0aae82af41459dce1ea70bb6842eae154f0f2785d3c171e1f8f4a70753872f02084eca70e4385d1c2094505f282794198a08c50ea282d5dc341e8e1fd1082d5d6a821e377870c22b4151a15c51eb66438610020b710ab0875850d0208e6ffb0c288c3bc5bf618fbb8347ce0fe0a9ef7b0c7ffc2c82f14105cb63d863ffef36104df6dd865402415704dd876ec72a20a9b0acd875ec174e0c070a938caf3d6c363197d00b2d861376342d2f0b7cd86195ad540d9b0c54b43e1aeda0c9b0c59b54d82f860d1b0dc1fc16fdc361b83f82ffb06c3707f0b7f7f587cc02177edeb0dc1fc2efddd61b83f875e43e9ded61c530826ec3b760a9b0acd8326c174e1527399e8a1034ac31e4f05c787e3dd8c1) (ReplayFast.packedGroup 6 0x1e674a648778c10460a233884aa323299316130f0985e8c10c60b13042987e4c3aca0c4328388951b51931e130f138249c15361e9b05d38599c3f260b0304d2930a4438dff49e7a4bbd25be9309f742248313bde93168d12f69ccd39e930801064e826d5b122317d0614828a42c521e2960a861d2610020c9d0fca829543f3e15c53d46822b45d320b15064a87655252193498400832755712f7897f2487e5410aa0c55052a825743bae178f0f4fb85242b3e317d1eea856ac3b560bab0ad982ecc3f66081b0495831e4825aba71563887c942fc61de3064cb9ac3c293168d12f69ccd52ce20b9eff24f81255c92de49841b85bdd0892084ed724c5a344bda0801064e9ccd594920c290f14877dcd71e32830fd9856ac2a9617eb0ad98206dcf21ca498b09a092416ae1e375f408548cc132a2498fd982eac66058249c22483274149e152335c7b92c465061fb30ad58292c2a960a6b0bf5856cc3bc6081b70d86112618f298b17ec0826cc2f660a730ad987ecc2ce615ab050d859ac9522b4b0f024efe251512d8910627ae2c5fb01bf8984008327418520a290b14878a43caee2b0fbc4c32742fee1f9f0b2791145a30215ab05d5856cc3f66086b304c8248c475dab8985b88584c1632f2894d44826b43b5a15370bfb911443b560bab0fd582ecc3f6616730455855ac2fd615cb54c4878fc2bbec5895d70832fb8b130c9d0fff8548dfc4217e30ef1832f43ef9a98985e2a7a246c0215df0b46be6c4da8a847104569dfbc2f9e0cbf052c85ca56d619e8985d387e9d1f620a9b0acd832bc1376099b0b6385ee414b20c591c5c955842f9e632d04b766a261002f2710540b12251513d891051b7ca263bae1f9f780474a2610020b7104408320412c215610eb0877c412ce0b6705f38205c112eff095d40b72c411cdd4898ea285ebdc9130c8d6444b4c8389131fff066887b5c3a6e08b70b5b856ddb961a889eb3098833911309bb1a1690153e11309bb0eddb42261536159b05d38549c6c020c8d2e147fc2610020b710440877c5b1220916d784c7ffc1a1e167f0fbfbb184167dd7098bb385f9c182e0c9704cbb74241a2dfb098bb88784de0121f090b1287894124a17770b778787c113e1e090f49b24c415c61f334e8482fbdba13152d6c48674262a5a0ae30646a38241936169b0bcd82a6c3d361f9b04dd8341c3c4e1d870fa38271c2bde0a9d5f048335415ba0a9d0ff68271418b2097d053e87d0c3cea17ed06066f826153a173505e28296418b2097d1554638262bde09c54a04b7984e66a1fef59048d57c14b244176990b89843b521faf0a9785b3c3f4a200f19416c826137615bb054d87a6c2bf60cc7065382bedd0621d41640482a742c6a17350fb18335415ba1f8360b0650263a8a1faf17de8d57c137615bb054d87a6c2bf60afb4c18b20262fd209b104227c0262ee21e13793885eb43f5a086d063687fdc10be087f0abf8324d7ac20ae30f99854b5f7e1f7f1854385a1c15361e9b0ac38331c2b760b071a1c7efc6178aa3f10eef76fc6153a0903059e875d357e31f83060672fc66abe1fa9329082b1c3a821e9b04d09149b47e30c9d5538826d42d1aea71055f9ae3c65061fb30ad5876ac1496174b0be5832ac3d560a6b0bf5856cc1766081b0f8d8246d4ae2c0f10aae85b743c4696f10bea87b343b9adfc104f182b9413ca1d450f6e855bcc412d3211abd826ec2d060a9b0ac3830332de30a9d0b09a6dc591e20ae504f2875156ee2156f0ff4b4c84137615bb0edd82a6c3d36159b0ac382bec3e4e152705d1a93c41626086304f6858b42fa61f310b418330c162a33fd0b3e8303349e31e6d0aa68254c2fa20bfd0ffe82b0c3f9e0c951e35723c6193a161365c88778c3dba08630589a83c63cda3738e078c3274153a1f3d0531addc597221de30b5e8548c2ef2bb914bb86ddc6153a1d454bb8c55bda6422fbd0add82b743d360903066a9e8a336e30c9d0aaa87e34171aed710aae85d5414c60b410ef1875142adede61699085cd4137616351db67b5c6193a16130b4e857742fba2b1704f18279410c62cbcd2b8c2004193ac1710aaab85c574e20a230f3687934138217550b4e857742fba4e59158b785c62faade610b9a705c6193a96716b388557414c60abd04de82f8c13c60ae50511881ec6af5d6718f118f41b2ce316131941856ac2b66081b3146ae9c62c260b1304318a843d4e308ad65386a9c7d622093ee538ca41411aa48f4f938c2004193ad4710fca829542cbe175f5aa887ccc3d3eec7105e28bac3d8e30bc566386b1c6c97a1612e638d6a34173e08ad26d68bbb3a8e3b8710a969c1fc147e0bc54318611c62d1a4fbd7e406e1c70d6280710e9987ccc3dca1de50ff2820558f020a8d2d8c92b04178aa6b15f58601c7d762707f63c0abec42d1a373553586bec6178a0a8d63d863ec6174e1fa7054d8566c1376099b0b63ae8038f63fbb10ec6a46c3f763814105df6eec6128a0be504f2a34c3d7630801064e82b8ddb620c290514858a43c520a0f0f0085c043b3a085d0b7bbf2c42d1ae5b0f6d8c32758b621e9d05ce82f7d5162153f0b46a96c3cb630bc55358696c6138aa6b0e2d8fa6c4136aeb10fcd8ccd748315b9b1f130bb583b36308010fa093fbbd3630bc56e5887b7d636297210b1f6c6c63b1a0a8d48d8d6c657d61e1b18b318298c3ef2155d0eeeb9e437d63d961399e98b84ca4248852a8873ac63a8a166f399e9b49b6d63152305928778dcd63166325cc69ac6b632733d322261ac786c2083f0f99a6d443f660bab044e875b42e7e168d12f69ccd412da15bef158c78042e021d9d042ebf2c613eebcb198bea7943b9630bc5222295113d96316130fff85b6419b21e5306016d2c7050217e2ea58c77acd5b217eaf258d0e143f6617eb05f1bbe042fc5b8b184d9955442f6598b18ef58c2b4bdc9a8b1cf9882a543d2a1f0d0ae482f7dbe620c790a9682a352e6208ad5f98d82f484b1df3185e28253b3e6315c90a96a6cc417be1f0d063c82a34a68a97318b5f859b4113a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b0b35b6e6502820a4eedccc32742c26cb9104b682c75743209ed0aae82c4c14c6ff60f1ccc32743ffe155d192e87df3fb331db140a0ab664149d9d99d48c829455e31ad99d48c829451b330851578c825b5b331d599864e87ffc3efa9c19045e87aac2fa61fb3044d76666193ae741474c87b743bbae19905f582ecc13169199845282763c33316136fe0ae86410c61f2b0655856cc3f66081b0ac59e6c416258e998400832742c26155d053182af42d7a08bd714c8778c1446e61904f682c4c114a0c1b21789cdc417660d2104269ed43c53317710b098784c3bd60beb0bf5856cc17661fb30bc58206c2fe6091b05d5822e4163a0ce505e987e942dda0b130ac7832243b12085305118254c2fa20bfd3fd9b42663f26277b0f13a82662a4e0a9b0acd820ecae760bdb044485d24bfa1af198400832755a320be30ef582fac2fd615b305d987ecc3cd617f30b058262c16d60bab04b682c748d6209ed18b6bd464f79208a50b9082c842d3a1d890fde830c4127209a976586b46610c60a6304b6bd466193a1613158bb9d043bd60beb0aae856cc17661e23040d8246cf4f20b12d48cf50643f660cab0ab585fad023217e305f18788d82330a2367c060466193a1fff04b6ae8643efa0a63055e822f43bc60a23730c822942bc24926f30cc2c742b5615b32d14829946af5ba19864e8584dbf821e230aee87b7410c60a4d04e682c742b561dab0ad982ecc1036091b05898329412a59c19864e87ffc3efacf81055e8778c2f1a1fccea0cc23cc3fe67da2f20cc23150032332d480ca60657033162f5ef4876bb30338819500caa066824a096d73a06206760321f5740a06c0677bd208d729a2640662b9ebde90b9768066179ebde9045760066136617b30539856cc3f6616730ef58286c2cd64a9163106dfa6193a0b8f0b67854bc118abde904d985ecc14e615b30fd9859cc15e60bf30ef58286c2cd64a91246e97ba42fc60be30b308298483d1bde9999692374d7521fb304798562cdcd18de9caf4a97a59262d1e905c7657a77ac2d1e90f27697a733d2707f6eb0878bcb17eb8b11996667a615c6d1e90ba7a47a5b1220c4ef8f4feea59112fd20e8f4c2315089191e98bb8b7da4128a0be5046287515cdd209d10ae885d5c15ae1d797e08829c43b2a77ef7dd4bb503cdd38ae904ca875e42cf2343504c7b2ba4149e0b311c298213b95d363516db462ba79d52084f3c759ae3cf40a1fb30bd987c2c14d617eb77a48293c65061dab05d985fcca36afba912f6be6c551d2496104938549c3d36159b062d82f6dad02bf690f476a3a6192a360105d38219c15360b9b042d859ec3c4e0a7b5fb496b743d1dbf69a2f5acda3bed3cf69422485d5d5ed31d7968b473da7a2d21db9054a875e42cf284491a1a8263d7162084f40a08293db6d342c53e938ca0c3b560bb30bf98578566d308011376826043e8243d0d1b4dae3c65061fb30ad585fac2b66081b65c87b5a6153ad28968b4820a4125215290e9482ca43ece09570eab823dc15ee080f060782d7562d289690646bc5a312d3cc41063b7c5a791121f98d8b4f62442bedd169854eb59a42f2a16550f2a833dc3dde0c5f052fab9a5b1221d9ed734c3234133e17350683b42242e0dd6698bb8afea42ec21f61067082c242e1215670bb38305c192e1ff10b04b5c2508920ce70646897b43c2e09c57fd4876359112fba931de8316508d20cb30b598d804174e17a7054d87a6c150e15470ec395cd308d31e130ff68a1a492c20a9b04938561c2e8e0ba70f4d85a1c3a8e26b9398385fb43c661d350b067fea7de921716dfd4c5dc513520cd104e88574412120d090aab85f5c166e84490bab830dd9352168d45d47eea6198e16c7054d8566c3c4e1fa71b009258317530bc577a4824dd47521f5765b09635b4753d4b164449e0a414b20c59053885ca43ad21d9524b08ca0cd71e1e270ad587ecc153615b3052585d2d6d620cc7040d85de5fa42bb91056b726a78c221636c4d4f06a43dae17770b778307d0892fb0905c7706a71d521ead0e9b87fdc10becea942248793b5d530bab194173aa61632f008c754e4d254d5215df0f4fb792416329a88d354c2dc4193a1613705482c65e5129a8904d6856b43b5a15370bfb911442b561dab05d5827142b660bb30fd98312c3a960aab0435822ac2fd617792222a1c84197ed8a90f1fbf8842aba0a6305f182af43f99d8a98b4699d84efdeb9b117de83164195e096f0eb48598c8c1de0a985b88584d0e92f32904d682eb42fee164f2228856ac3b560bab68c0856cc17661fb30435824acc1324a91064e8298c4df635fb05ee820f5de920bb50f1f7cca610020b710b09ac4a415020ad10b688580416020b574544826d5de921e375f40ad4a5449217eada94f2e4495220b7d0ebe821ac18d67d850ad982ecc3b961f2b7494c20ac2d561755061aaab25f591b129ffa4b84a43b62de28f094c2004193a09b56c488c5f43c52c550ef14f7d242d1af9b112f69e3adef920877052785714c6a26b8f194187ecc2b561dab0af987c2c1496174b0f55829ac2ad617eb0ad982ecc2ef2081b048db2e44fe328c2924b08549c2b360bdb4414b5a04971d8c29864a8d804174e1fa7043382a6c2b360b9b0aed859ec3c4e16c7053da20a49f6a5add1ba6620a6193a16137fe48778c14c608630aae82c4c3dbaa0f0ffe4c32743ffe1e230fbe82af42d7aaac95dc8b4b23ef9308010bb883274153a16134224830a414521e290f0085c043b3a085d0efb8a6742b8a6b8f194187ecc2b5615f30f8585d2c2f960c2b065587aac2fd615b31f4e87a642eaa081b5dc8855dd0592360105d385e9c3f4e0c67054d87a6c2b361f9b0aed8256c2d8e1e3b6964bab25f5920a23556482c4c2faa0c3504f685cd419aa0ad5056e875043c3209b10bd097f4416221e311e3c822243d221e76fd64c584c3bc6154d4d64c218c4681eac98be89192b55931613051185b8c162609ed0b1674b262ee21f3146a897f442c922980c164c584c564e49610f1382a6c174e) (ReplayFast.packedGroup 6 0xcb30b598d804174e17a7054d87a6c150e15470f138761c3e8e08277d02828d43f0631c30b9a879d415aa8f790ea07e816153a0add2458a681619aa89590fa16a816153aa1f90ea082d0415aa1735051a82b742dba090374fc8298d500a0c430afaa50146c020ba7054d82a1c2a8e15c76ebc650163c26496116779b8a45a3a09270fc985f043d360b5312e86a016193a1f430f138249c3a4e0a9b0f4d82e6c2d761fbb0ebd82e9c2a761e7b0b438751c3b8e0a071b00b75e43bea09f55efc8563d07f209b30ed985ecc10e697d90ad982ecc3f660c730b5e877ac16960a1b0b258778d772215230bbc60fe61002adf904c06f7e68e0a573b1ca68584411e9adf9868cad7e43c221e693b286d7e66e9a09590f4787ae4131ea9190b88825b414a2af1973a0a3a63d3f30c9d71cc8557410d60a6b0ad987ecc3bd60a1b65c8687e610020a9d0f10858d42e6a1555066a82b743e7a1f83747c8260555f2360105d385e9c15361e9b0f138761c3e8e082718e1babe63cea8f78d57cd25843c4e1527054d8566c3f761d7b0ac385d1c3f8e0bdb47bc879d52d02374d04ac87a3c3dc2af7904c7a36655231d4f98bb88784c3c32157d0bd082d8c13221f93044482e94d1e5e8f98b09826cc2f6697d90ad987ecdc7321f2b0ad5877ac1436dfc1043182c4c3cda6dd104e682c735ef315910b0c87ae31ef317710f0987fb57972160d04d082b242afa0a330bf67ede62ee20a9d0f0985cd42c6a0a350ea08238c15ba09036ebc877d42bea09f50f6497af411126dc90fc9775e62eea36bb0be085cf35af31771593c827442ba21dd1068487e0414128c397dd482f1572f1f97984ba8d1ab72f30a9d062c8296514c20869056e825f414fafa790f138249c2a4e0a9b0f4d8566c3eb615870ba382bec3e4e0bdb0bc88784c3fda0b910486829c42fda08950b8982e8c3c09fa798fa18330c192a360105d382a6c19f617271a1e8781364f317710f09a89e418dae5b0d13cc5dc4153a1e130bc8be1e41936169b0bcdbe6c4138a0a9b0f4d87e6c2f5a1fad04dd82a1c3b0e09c7455c7e1e62ee21e13643c85eb51872fba9465c721e6138a17710f09baee4da8adfb91c5cbad8413761fad054dbdfc55371dfb98bb88784c198e0ac70b6382a6c3d36159b04dd8761c3f4e0c59052c8d80417521fad0ea0858d4d82debb9fd5cb66e4198e16c7054d8566c16b609bb06838789c3f4e0c59052cb2ae42ee20ad50ea0974b52b720ac30fba8d80418120d10cadcc5dc43c26cbf10fd6922c4e67a1e330661766e753720a9b04dd8d57b53731771054e8784c2b0e81b9066a82b5415ba1d41475c974b303731771054e8784c3aea0b75048182b756d728eb9c61c87eb57971b6b9854e8316414b2d7d904be879f42f82c160fd5cc2a1c2d0e0a9b0f4d8331c2b76355ee55cd94842e698ab9852cb6fc579720adce95cc5dc43c26dcb90bd6821b4157efcb9f5388777b79730a3555f8772e70172e4b97a5c8213c186ea5b0c65cc2714c6c1f4b9ea5cbbd24149dd4b9f2d8bbd24126de4b98bb885d843ec20ce10b8b8785c11aac0b9048182c0d91730a9d7dd48be4c15ba0a350b06b82e62b0e454f0ec3702e6fb921774c05cc2c644bdacf390f0b831e51672b939269e73ce7f3621771054ebcce42ec20ce10b8b82354115a0b357dd4828d4a2ca0add065985acc1206229cc59cc5c35a3d1f3398bb882a75f752f93904e882f44126e08d5045682cd4146a0c79056ea0064120634bb0ed187d5c2d9abde905238235c3d360927154e7e4e7b272b939c00c8ccb3b2735d45054e831e4f1d680196d1c85cd42c6a0a350ea082b7412061e131bdd8d2ec6c02307d500c8789c124e5727054d87a6c13461fbb0b438751c62f61f9304ac877d42eca72c4ed1cc200415aa1d410f10826042b8aec3905e7944a57bd208a935d487b843f660a8b0ac585dac3cb2ecb0f61ce15043e0616a51b99630e61376342d3bf76d0e7f0720b194cf4ba0e46bba08ad27deafcc3f073a8391c6e8d7759072e8398f86858fb5073f2714cf4720e6178a91c0c41cc31e4650a559130c88c2b41595e039b83f87edb40730a9d066ebb903007315c54930983f47faa7d18cfecc2a74125215290e9482ca4191eb7d985aea25a3afb339a9054e65f66136617b30539856cc3f6616730ef58286c2cd6c620f5ecc56ac175615b30fd9821ac103617eb734092a45acc1a3d98f8685c355bb21fcf05578793c118aedd9c00caf7a35bb30c9d720c8d0d4131e174f1c6e85d5c109eef99057282794198a17450ea2a05042b1e0a4f746c85a743c46096d064ea8b656db2086304f682c743b560bab05d987ecc131617eb04f187b743bba2adedb6cc20042c261fff05898206c18360a1b0ad982ecc3f66177305f9856ac3f160ceb0bd982c74bb4615836c6c90bc345b308010b0987ffc12261ffd04a98786c1236171b0ad982ecc2ce609b30bc5823ac3ee60c0b0ac191ac4bb4609816c6cc2144164208b8f46cc327412dae0d90f718298d9f02155d1cbeb3903c1b30b71064ea616410a60a23412cbad64163a15ab05d5856cc3f6609f30bc582aac2fd635b904f182af42d7a08bd0b16822e42e222458f5acc5bb5e6b209e374acb8e63e6b308010ef582fac2fd615b305d987ecc1366178b0bf98262c1236d41923588254c14a2085118b682c8419121d8905fe822e42fa216835cacc5dc4e336a09905a17a566193a16bd045ebc56312b3237b0b9a7c56610020c890af0b29642b6609b30bc5822e4162208510b8895ceda8320981054d87ecc168246b1041882d6c150e154706558202c2a9a24d70639855543b167b713978729662ee21e1305f98786c3b1209530be8bab2417fad098c12cc2004193a081b060d8286c2b660bb30fd985dcc17e61deb14dc87e2c2f6646b12ed18278c130208510590994ab30b308010b0987ffdbf3209ed217882c4c2bc20c01040d856cc14161e8b0eb5afe66135258f0efccc3274fee21612f7ccff664136617b30539856cc3f6616730f95856ac3bd6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9b066385a1c3a8e15270443ac39592ca0adcd872c240d3409d0e58ff6b2595bcc2c565066382b1c138e0a9b0f4d87e6c13760cfb05438551c3c4e17270fa385e6c18b24417067685fb4dac21d6905d1876a42d9eb3653290b2fc43cea1734d9b2caa742a5ea5652c4d8555419f23f590f0287ebc2fa216630fd2b55943c460a237ab2c25b4114a9858eab2e5a943bc6253d6112695962f826188e2b2c2a7415bac2650bd4824f418d20b3d3c4d8326b92cb1f3d0fc1828d43fdae9f90f11a599413761dbb0bdd82a6c2b361f9b0ac385d1c2a4e08870bf687d0c2e6a1e7506066599618b244170eb482fa43fd2152f0fd78598c3f4a1de30ef596f242b660c4b0ea5822142e4a1778f132e921523621edee132c2a7473b23fd8fe32c2a7412521529047b8303c121e15f76a32bc224c0a9b4658511889eba8cb0a9d0494854a43a520b290fb38755c11ee0c0f0487adf63d0cb1db904ca856543e2a0a950ebc82de412f2167973d2b7e9418ee097746d2859dbbf4bafa50fc78339d0f49afa5b086b5e950f4a09e75ef485b9baf4b09cf5ef482cbbcf4b1757046ba36943ead87a5e5d2bae943b9e1f2f46d28313bd74ba5615bc094263974bd3a50aa7830bd1b4a1eaee9d2e0e94171ec3a551d2c5a34109dc3a5d1eca37a3074b610d480c85a351bd2b7e951ec7b6963bd60a1b0b35b6e631b4b610d5ef47d696153a1e130fff8237419ba16c30ee182f0c3f8609930ac987e5c18ae0bb70f8787d7c19fe15ff7720b3a942e9e610d4f52ada943b7209790b3cae0633d4b1f3f76d082c3526c1cea58ebcada954c421f3edb52c3235e549d6a58f86b84a32d4b1e6d06528d6c42a99c6a5864e8584c3c460a230b71b8e64162608bd7842827b42fa5f2a5e45287654112a16951ca8820ec14760a9b0acd826ec19f60d070f138266c15860cc30f81858bc10f2c4a50edf9ccd4187dc4a5cc5285d3c187e7a5f063888e6b314b610d5ef48590c3b5dc8a5861f85715778a0b1943e2876fd0a4ae0857382877ac17d617eb0ad982ecc3f66081b0bf98246c17560cf9719275c96193a161379928339418ca0b1304b6830c46e720b1d0afc8553449ae1fdd0baa7cc962e4a0c31050a85944a779e3258b09b4f143ede166357e2876ec2b36096d0a9382c7413da0b1305118dce4154a0bfd154e876bc2f726c28c292c33e5a78a1f6f0400832742c26166376128788c1446e3990b5eb08942b6617730f95856ac12d61deb3986a489416260c1b050d82ecc3f660b7305a585ecc1496177977e29f244150a096d0b7287e9419620b1d04c082a442b9a16e16cd882543244b09ed0632b56641639c2258b098312c3a96081b0bbc9ee3c1109ec25864e8584c3bc61deb05f585fac2b660bb30fd9826cc18961d4b040d85fcc12360bab0bbcabf143b76159b0a93825b4163a09ed05898dce417fa1edd154eb8e643b5e1fa53e487bf1610ca4e26d7e2c200414b20c590ed4875a42c5ed98106588260412da46b0c3e2dccd4115a3578dde2c5d3d0032f1051229876fb578b09450462875142e9e1f6f69e2e3715238ad5c5064d85a6c162a0c95054d87a6c19f61dfb0f029727c14898dc58bf4826c4d14e3aa8eae2e47141936169b04cd82a6c3d36159b0aed833ec3ff61dfb051d8e544805216150ab28c6c4c25191c59fac875042b7615310fd487a6c15f60904ef62c2004193ac1450614828a42c521e290bb38555c19ee1ff70ecea6b14128a08c50ea2ad61410ed9ac58b7bbe6c5dad225ed3f8cbeea5c17263bd72d882a7410ee299d3c75bbd243bee910524b08789c124e15270e9382a6c3d36159b05cd8796c16761fbb0ebd85dec2e8e1fc7065382e9c3cce153b057d85a1c3a8e1dc705ed8281d4a8ade510428a2d1415aa0cd50e9a8750415ba1f8347bc859d412ea15c56b408ad8412b2d4f957bc855dc3cee1663138087e9410962355044262d16153a17355422828d42c6a0add0ea08240dbaf215f504fa877d57bf208f904718784cae4e09690a988268c140a50710fc9695161616170b0445856cc17660c730ea58206c13160b6b0ff5aee442aee16c56b40b851614ee15e176587051610020c9d7fc285e543f2a0a55060b85f5c10be90450f4fbe6c4f1d6ed6912f6bbd24173e7f197dd4a4414c77a49610f138249c3a4e0a9b0f4d82e6c16760ca705d3854ec2d0e1d470ee38281d988a0ad50ea0857146821cc45854eac114146a1635056e875041206dd7904fa877d5508abdf904379653410465726d422c78542e2a16c50438bede3608b1e9f12f685cd3208b09450462875142f1ee48904377fe16153ae7850b2a8795414be099f385f8d804174e0a9b068385cd32f0b1e6d1aae79e162ee21e1352428251417ca0ae504f283314118a17450ea2a56153b0a17ad0fd6831b4152e17370ab78777d6ee2d32120afaf2e33b0b17715ac285d843ec20ce142428785b6b0ba6b178f482b5b2b0b0ce70bab8793c2b1ed9850527bbd24109dd985854e87634109ef9b130469e3ad507225ed3f8cbeea5c172910524b08789c124e1527054d87a6c2b361e5b059d87eec2e8e1fc705d385a1c3a8e0bdb6b4087a3c12b274eb04c7b0a1415ba1f83051a85cd415aa1d4147bc826c42ceaf9796a7c70a162ee21e130b6e8240c19aae8d90b9a858543d4a7a3104d2822243aea1f930efa92dc3490bd2b90ec6b4213090b0a9d7dd4b82e5910a0add0481833558171c8858fc192cd3110b09cd05267c2162c260bd3184b74217f60a1ddf478278216193a09b30bd9829cc2b661fb30b39877ac1436166b544485f8b1e0bb5050f0bb5c136e0b08ab0aa675c16186ee5b1042779c1617c617e305318788dd3f1fb058bb882a75dad2d5050bb087d8419c2170912f6beea4c77afd05051a874d415ba0903605c7f416153a1735066a82b7591721f83058185834677231c2da82c2c651209d505d6bca9415120a1e4ed282c97b5f36215c50ed8beea4fe32a905448285d5b520b78eb5502a2416c21af105863c8ccb55031d10584b6a9b03220b) (ReplayFast.packedGroup 6 0xa70e83ac7c342b3edec50edc826542b2a1f1504bc904b43d9e0a517bda856cc3e563d06fbdac784c811a08530f369243580aa0ca50644829342dda0bfd065587ecc3fe6158b3ee885f45d59226815cac64ed62d8a1663043768ed6f51a0d0d5eda87a7bfb6bdec50acf6f6d76b6a1de30ef582fac2b660bb32046822ac9d19b5b58fff8288c542215b30f45825ac3ad61deb05f187df43e1a159f0601b7b143b72159504bc937343d9e0a51064ca4663836b1fff4df282e5c3d6e0b0f058f82d7c2cfe08ff735a826d5c2520b0d49b0a6c43cd6b1fff059fa1f943a9e0bc5459aa82d5956a1de36fe0bcad3956b17eb0fd9abaa3e56b0c9d0b0987ffc144615233ea8856cc13e60aab04358206c3e36aea90aae82c4c3f6617eb05f1822f42d7a0abd0fef825b5844a088d044e827b55592e6190be9826bc2dca37f7053cbc8d51aa26b6b0517682d71e6ac1191941832742b560bab0ad987ecc10d617eb215e63cd6193a1e23759a879b4113a1dab05d582ecc3f66091b0bf585f8c3dba3738f59ac584c6506086319fa62cd61a1a1fff0fef8584c3ffe170d764aa90d42dca15e50f2885ee418a2087904d7828bde46a1deb05f585fac2b660bb30fd9826cc12e6090b06258752c10d6081b0bf9822ac16d6091b0f6582ead746a4b0f0400832743ffe0a230f36a5e14163a16030b4e85f742a9a0a4d3558bcc94106215cd0bbc82604190a1ee90b506e8d62c260a630b318218cf17ae9f9591a82c4be46ba99573826c8d610021e6d6f2082c742b6617cd05e6826cc12e6090b040dab5543dd2cb910b5082fac13020bb305aa820c56e09a435864e8584d89aae0857382877ac17d617eb0ad982ecc3f660c8b0bc58232c10d608eb040d85fcc12960bcb045582dac123608f30f6582ead77aa0a6304319e2f5d3f20b130f36a83c4163a17dd44426ef56193a16130fffb1b542d3a1e237cea830e5afca0a2f0b2c92c3c10020c9d0b0987ffc12261e6d50788560c17fa17dd0aa6820c4130216a50ed485c44408617390eb482e63f3ab080105b8832742c261fff0ec1b5b5412261e6d507882c743ca617dd0af6828542a9a0a4d0f32830c4151208310ae682605b30208a1059082543adab16130589827b5e10a357ae36ac584dd3f2ecd52587820042c261fff04898288c3cdaa0f1058e8794c2c0615ed050a91ac43cca0981065885ba5ae4ad980f66ac7ffdafca16035a6a8288d41e1b4d58b0982c4c13daf0850f418d5eb89ab17710b0987ffd5f2aa5550ef582fac2fd615b305d987ecc1916081b0f8d85fcc2c16098b04a582f2c11560b6b048d87b2d8d4abd5504b682c7413da0b13064482a94c83e3739050a8580c8d6215e104d483364fba21e590be887e942eded32104dd82eec15360b9b041d85f6d6f21bd55864e8584c3dbaa0f125876b556193a1613065e8218dc7320b130aee87b7580a9a555864e87ffd58aa0a2f74aa832f5f0aae398f4aac2a743ffe1de36fe08208c1446152371cc87cf5bcc2ea5504d7b898514c20add04dd856ec19aa0869054d87a6c2e6a0c9b0fdd875ec2ef60afb0b1a825643a8274670a9898cf3d4ab08010b0987ffd2fca0ce5053282c4c12da081b058e856cc85e20a0b0f45875ac2bc20c015fcc6b156153aa9957c2ab8e643e7a1da90b5282964408609bb06418df73f0ab0c9d0f11b7f042bba1edd04318584d80aa0b13040d856cc3e56096d444282c7380ab1e6d058e82734149a3739065587ecc1a35af95864e8584c3ffe15ab0ed582eac2b660bb30fd9827cc1916178b05558206c131608ab05b585fad552a0a2f0b2caa654135e096d7acab8e643c46dfc10aee87b74149a086304e682c4c154a6208facac2dc4193a08bd065e85af4157a0b390ef185ce43ee21fa5556485c441561a995864e82a74540209bb0add85eec15361e9b0fcd8326c198e1fc70ee38221d4d2ae3990f9e832f415bac2650ef183354190608230b9e69a56153a16dd6fe082b742f460a3505f48250c2af9aa958b09b72543cb292956fe0a6b2574319295864e87ffdc7320cbd0ef18288c18063f04ee4ac3275de2a1612f64ac32742c261fff0edc826543e2a1e79053c828bc135ed7e5584a856ac3b560bab0ad982ecc3f66081b045585fadde29b095df8a826cc2f660a730ad987ecc2ce61f2b76d26fc57523208510528adc53de2bc31571cc832f52fcab4650ef16dc56193a1fff728aa0c542b660bf3050587a2c3e561d6b618ab8e64197a97e50ef1833941446152304b68300c8d627e28e18ac25b574318315864e8584c10361f1b63528778c197a086371cc82c4c3bba1edd0f36b8663ca2b0c9d054e8584c3ffe1fed0ef582fac2b660bb30bc58206c3e3617f30b058262c12960bcb0455b1a956fcacc150aed8776c2fb60a9b0f4d82e6c198e16870ea387c1d582ae3990f9e822f42d7a0add04b6822e419aa0b1d2358833943f4a0bd30b9a85bb4135209d90bb782c4c19120bfd0429833b4ae761df50eba6b057682a0c9ce60ac3275482ae3995a0ac77743dba09d906729ef23482b08010bb8832743ffe08bd0b5e825b4117246b1067287e9413021d890bb7832243c4217d1053887ac48a3208890fd4820ec153609bb067da3f9610b2098574186df9612da641eebf2f82153b3197e58ef1b7f04144615237ab261f96c21a0c791996b441485619be5f432b5a95f8cac3e551f2b4f95120a0c4ee9f2c3235ff0a890505c768f97120a154ee1f2c2a743c260b1940f287d743dfa09fd0afe8764c2b2e0ab70449874fc178ac5e50b4685f7b8bcb17df0fa18789c124e1527054d87a6c2b360c9b0ac385a1c3a8e1dbb0b83927ec62f645a7062c607962ee2e6e5677282f158dca0b0952428345b9dcb0d0d0646824fc17de0d170b1bbc9c3cdcb1eef79728767b8dcb1e135572bec2565ca0d0d0bc9a9214127daae58bb8824242c6ef2e58646b7b1365cb17710f09bec241a1ae2650b128249410121e09054987a4c17de15ef0bc882a75a1ca0a5904dd856ec3b7617bb054d87a6c2b36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x862d0f40820a418520a290b14878a43ace17670aab85ddc19ee1ff705078583c1a1e1d9d042eb554415c6932d043b875e5e0120d0d0f86a6b1413ed932d858cb64b5725a0d0d063c87c342e1a3a9b04fbb7b141616170b04bc859e42b660bb3053b879dd3c5a098b05b587e45d961b92da9ac9ae3bb25bae2d0686831e43e1a170d04288294413eedec504bc859e414ee1e774f16856cc3d161d6b7658678b62f1608eb2e8c6b8b746d2e129194182a643b5689a905d9825e413160b6b70a2618b63ffec14d77b0a40b5e45a1f7f0eff87f15bba18a2d855696d1be45b0a9d7416824a42a521d57047b82bdc181e1e0f048785a3ca6d6d42d0f7bbd0b4152ae94cfa16e7f642f8aa6d0ea16c3235f05a0b194fec876e5ec02e02cfc16c31dc3af217c54c16d01542f31e82de498af5858f020a8d067ab80b3605bdd617d8487d3b205b0b6755c0780b62b8af0cd41b0b95055702707f5aa8b80e42dbea8cd0fa7adf35429a08bedbe6f1e051d9a1db904ca856543e2a09790b3c878bc175e58bf1996a37a4136617b30539829442b661fb30b3982fcc3d160acb0ad58786c1436166b0b09a7b35b39a3c4d4ce6829943a86096d05899683cfba20cc70be882a6ce335d9cd8672ba333339b16130f098f134526a0a650477825b416260b1d042983224fba216ed0fc985f441886b958cf66fa33419ca1fa52df5823bb1d9bf9b1063cb9b344bdafba9488279b36564efba9705c925843c4e1527054d8566c194e0ba70f3382f6cf1d617710f09b5a043c5e58bf1996826ccc6a215b3052882fcdd19a17a506728871c134a1ea57b7a9f7443f260889051985f4418860a710ba487ac4e379e8cd84528f133519b1d796754a9ac45109f0cd854e824a42a520b2905b38755c15ee1e0f0487821042d1e536b74a6bdd343af2c8890bcc7dd36193a16130fff831dd3fb20c7904ca825e42cf21ef70b3b825dcb17e332d04d9876cc2f66087331a882ab42b660bb30fd9831cc10a21e8b0f2582b2c3f160b4b067582a2c1436164b4ca685de49f8e1d770fd282da4650208850f699e2fb329b0c312c3f7a5362bee1ef75368831dd3fb21db904bc859e51282540cd0a6c31e5fba1c14d864e8584c3ffe0ae378ba8317411fa0cfd0b7e85a5c132e0cb70f078787c12be087f0fbf87a74173aa8b10a9fbc93416321d796a3883435cb61f24d84a7a3bd43b7209950aca824543e2a0a9505bc825e42cf2082f0b5782f7c2d1afe8d066382b1c2d8e1ec704e3983f415361e9b0acd82e6c3f360b5b0aed832ec19f60d0705438551c3c4e172705338256c2e760a3b0fd3823ec2f36cb8d0ac082b542a6217350538828d5cf1a090348fa79e37771a343d0f02823e43b0a4c86ddc6c2d0c2bea36bb0bbaa35041a09cb8d8bb88784c3a821e210b1a85cd419aa15694ac6878c43f6208892ce487b242f420bed0fc982c0d8b1a0b4305a99cf232b1b0a710502826c411f1c58d8bb882b4c4a5e0a6d047687ec4111259c90f6485bb4163a15ab0ed58803c2b660bb306729d564de19fe8d854e8784d601acd0d4946875041936099b054d8566c16b60d0705438789c14ce1fa705a189dec3f261f83056e833542e6a3f7b0afa823b41a221774c946c5dc4153a1e130b1aac2343f060c43056e833542e6a0d07058382a6c3d36083b059d82e9c2eb616870ea38599c3f263f7b047683444e60e08890bfa82fd42d621ec8d846c2a743c260b430f138249c2a4e5161054d87a6c2b361e5b041d85dec2b0e17470fe382e9c15760afb0f9385c1c2e6a0cd5056e855a5781a167504bab8c342e260ba30682858143f62d4f9047c78c363c261f931ea091d35a9f208230eb78598c3f4a7bc90ef173436153a1e130ea18240c16060add051ab44343f265b1b05d385e9c3a820a9b0f4d8341c3b0e1f470413babe42e69d10df60698ef42e6a1e7577068d0f42e4e0a9b064daf0343a81ee0de306875041936169b054d87a6c4a5e1d8718d882fb57971c60d8bb8af0341536252f0f1887ec5241a0889061d87a6c3b0e1f470413a3de3241b0bed04c8830343d92178705cd822eb781b15870ba387f1d1ef1ec0d8bb88341c160e0a9b0f4d8326c10760b3b0bbd82aec15f61f270ea0855a4687a0d050b02878c411f2088904c892dc3601b0a9d0ac082b542a6283f5068382c1c2e0e1f07054d87a6c2b360b9b0bbd87f1c174e0afb0f938549c2fb60a7145fa8d0f412061e05056e823e4130a0a350ec28d4bb17eb0a9d0f0982d0c4ef61f830fc982b7413462dd4c1fac2a743c263cbb0b9a828d415ba09035f7a82a6c194e0ba70f33a47d4124e57270f4d8268c18b616870ea387e4c62f6162106218caec13ea1df50b0895ceb23eb1e1305a189dec2bea1f9304d19229b7deb0a870aa38571c3c4edd790afa82d0b1deb15c5737a7dbd63c2609a50fc98310ca0e1e6f585efbe6c42d1a0c793c7585dc43c2625ed7dd49fc65220ae0b924b08789c124e15270e9382a6c3d36159b05cd85dec174e1e67062d854ec15760afb0b4382f6c140ed6810417a5dd41046a0f504d287a943f26088905f6bc3d43a820991384d7c3d615aa3cbb0a98829c4e9620904d07ac2e553eea1d41056a8f2ec2a620d04cfbac5dc42b0216350b9a8ad8419aa0a710ab49b2c32eeb1771054ea8dd4172a17a572ba875042c6a173515b08335414e20add0f1887e0c111216c906648243346eb1e130e92826943f260c43283885e8c3bc61deb05f5856cc176609b304c5917ac3db1e575840082d048e0a1d6f0b318778c3bd615b304d98752c13023d671dbf7c5d63b62e174d8bac79042b2ee785068b785d76d028174d0bac239c3af2dcb0c0bac2004193a1fff60da85e543f2a0855052a8305c2fae0af70b778217c3cbe1d5f0ace87e75476a7a8d0686a4ed4e31a16630437b41d410460a232046856cc3d161f2b0eb5af1d5f8eb1f0d7eda6f1d616e21fff0edc826543e2a0979209687b3c3e1a0a510601825b42c9a16890be8827642e520d05067d82bec15361e9b041d8776c6882) (ReplayFast.packedGroup 6 0x97f52eeb97742b920b1d0ad582eac2b661fb304d9821ac3e1617eb04e2b3b73cbbb15c951b0697762b92a361058e82b8c2b560bab0ad987ecc1366086b0f8585fad03ba0d0d676e832343c7ebbb157b460777ddba1e3f5dd8893755ed2cedcf76ef3b743af2a6b0e76ec593c733abe40fb6ec7ffd3f5a094505f285f9413cace1d0aff82e5c2d6e1eb7068782c3c163e0b5f0b3f87dfc11fe97ed059fb77443ffe0ae30462875143a9e176f764e826542b2a09150f8a9359c14f21e792da3822350f3a1771054eb85741936169b04cd85e6c15361e9b0acd87e6c10b60b5b049d826ec19f60d0705438551c2b8e08db0b9d877ec3b0e1f470413828ec3f4e09c731dea59757aba0a710f58826c41112835d04348766415ba0a350b9ab4d743c866d04e9aec784c3f266ba70476825d41491835d842c826141409bd5d8bb882a743c261fb10f18917241112995d0fc9ae57410b21fe9056e83354110609a30b9e6e5763bf21d9923d566576153a4b7168ae8335415ba1fe905b187913a2bb17350efa9cc1bc2bb17717e2e9eef508ba865d4b2e8750413620a710f18b8a741112155b04c89b4f496e1965d8bb882b542a621fa9458e6197610b60c5b052d8596c15361e9b0acd82e6c2bf60cc70f33856ec160e1e8705a387bec114ed99cfe2ec20ec18760a9b0f4d826ec19f61dfb722e829c413621d410fd4a3f93c8bb15310ea085fa5c0b9845dbddeb017414e21531714e875043cb61d5b0bf482a6c173609bb05fdb817610b21df96404701762ee21e130fd887ac4136208890ea08584415aa1fa90b108216c14b60a9b0acd82e9c3a76420cc3cec5dc43c2615db0eed85f6c15361e9b05cd8326c3cb6083b0afd8561c2e8e0cc7065382e9c3cce153b057d85a1c3a8e1f2705dd87c1cc77ae29d6cce87e4d3d3a1eb104d8822243a8208ed3a6176677e33a1d410bf4b8c7410b20b6361327c67615aa1fa97418b4c742e6a08591a1e8daec2bea09f50ac2854cb3d3b0a9d0f0987e4dcd3a1d41056ab4c742e6a09a316bc79a762ee20a9d0ff6858d42fd2e31d0b9a85e842ec60991043e822242fda0c0d0476825d4d1e5e29d8bb887ec43c621531044487504132216354ea07b2762ee21e130fff87f7dbcc2088d618e82c54192a1d9569909299c137615bb0edd82eec15361e9b0acd82e6c19361e5b041d857ec198e1fc7062d82bec180e17db538e87e4c2aa6d31d0ea0826c42c6a17e92fe885e843c627ac8d38ec5dc43c26a5410419b8c755c3a1d41613282b542a628b1d8538858843d62726ce98ec54c43f520d04f18ec26c42fd21e44e18ec5dc43c26d3212533826ec2b761dbb05dd82a6c3d36159b05cd8326c10760b3b0a9d8301c2fb63951508e87e4c134a0b950ab2822243c6208ed053882924136216110ea0684762ee21d6505ca87a9411124b710ba4826450641ae1d8ff48e2ab9c3b0a9d0f09b287411ba0cdd0ee182f0c3f8609930ac98315c176eee41046285d3c3af2abc4e50ec784d283a1793044b82a5c3a6e173706078297c10fe0c7f0abfaf5852fda0ae30462824fc3c9e1d797d8483435bd89941d864ea49b54cda9fed062e8297411fa169704cb87cdc196e1e1f04af87a74173a16ff5458823143a8a153f04a7875e5f6120d0d5ac267fb72fdacfed0bdbb9fb39fdb08c573f68559c17aec1ad051b65fb6136abbb0f3f6c5dc43c26179141f6858943c4a09250ff38575c3dde091f6498823143a8a0b8f0fd7875e5a6422abd4a0460fb62c26cced05ffbbd85aaa2902d0f7f82b7c2dbe1fb74e7682c64168a15450fa2823bd8f020a8d40f6826542b2a09790f179bf6c665a89410430822654bd209b3045f8294515d981edf7769739c665a721f25fa822fbdddb161314429e3adf362fba912f6a441492c215270acd82f6dad021e2f37ed8ccb414a20861044c826cd15db15b30f45856ac13b2096d058e85bb413da42f104298314c1912ca58ce76c7d3d605a0d0d5466733b6193a08c50ea2b23b42cba1797042b876dc11be0aff05a7875e5a8e20d0d0f86ad6142e7dc8ed8400bbdb41902096104b38205c3d2e08e70ebca7db41a1a1f0d5ac28245b3edbdcb17f847bdb6153aab6d0fae8565c156e154f05b7875e42fbe0a8d15de8789c2a4e0a9b0acd8326c3b763f58d5b6e55b41a1ae36d0ebc85e3dc252a3a5062778db77ada1795060b85f5de512178edeb6f84a4191a8d6cceb6c5d9c2aae0cf77804821db1adbd7090ecf8313c2c6ee9b0cab6fa5b5a2da17670aab833dc10ee1d797938b99b4aa9de96d8bca8305c2fae178f0ebcbf1d5e4e1d16dcf36826542b2a1f150ebc825e42cf21f8f0673b0e933cdbe66d4698ac5d5cdca0c4f0f6f858dc888a52416758799b6136adec4d336c2a7412521529047b8783c121e168f7c368231418ee1d790f7b85a3591120b98c936c2a7415c61eb377b0b5545205a707f0494854a4165209570eab823dc15ee1e0f04878223c10821ef77c3685a3570d9f86dc698857db70dbe06d0f86857dd20da09950ebc831dc2a8a1d7705569771b20db982d4fec781b6b9ce9f816036c75e412f20c770b3bb7eb6665a58becfd6c572410020b710fffabab415021681066882b442da21ed10ab38255c3dae0bd70e9b87cdc116e16b704db856dc2c020b01511882b8dc35a0d0d322f826d53b5a0b576ed6c75e5cb619dad8b86afa05b35acb910ef582fac2b660bb30fe582aac179608ab262f83074f8bee980ecd6c75f495220b7d0435831ac2b660bb30ee587cac3bd6e928f0d6e2a25fd5ac1ad85ab875e58911feadf5ec822743e3a1e6d5f409cb435d5b0c9d0b0987ffdeb4aa0ad0b2e879743d8609c30ae185e5c10ae1db704478227c11be0aff04ce85e7413fec3611b81877ac17d617eb0ad982ecc3f6609b30fe582aac179608ab5c56b92b5a95a1d794a56752b79d5294ad999682d3bc95bf8ad675482d3c18f23b98fc56c76e4bdc9b8ad8f86820042e1a88ad060085d547a0d88ad840082604186a1fcd060e820c43c99a0ad8400832743ffe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d790646bfe134887d9fd5821a610c12ce1e9750ba8245b30878abd6cfeb420c116e1e375ebe82d5b60870a9d455ea26f43e6609290a9482d9c12ae0bf74f81be1b33f0715c90fffa2af5cefa9b8304b08259c16ce0be7044b87a5c3b2e1f97058b8585db707d9fd4d7e66e0e3ffee88369c187d9c11ee0c0f684182c3ba7071fff455eb860c172e1eb7058f859fc137eed830fef6760e6af2a582f6c1c7ffdb3fac58351be82cfc11aa08ad05e28ff554b07088d065a7160e3ffe89bd0f998753c115ac9830fffa8df4167dc983846aa11241a1ad9fd2cc8857147fa9e1838f09a9ef57d060b930acbb420b7d07c283058ca2af5137a1f336cfebea0da10615d70ff7857bdf8fa0c7904bc859e56fd1fa838bb8b67f416121e174941b66f43b7209790b3c85b9de00609e6c941e26f43e66b961068b70a0e2ee2d9fd5241875e519060b090f0bb66f546fa0d16c641e2af5b3fad0830aeb87fbdf8fa15eed241e2af5b3fa084f067382e3c2eae9afd05277a20e3c261fff04c98564c18ae15ff6841c2a75157a89bd5d81824a42a520bf74f81a33f42bed9f038f7badc0dee06605510769ccd3ee07aa41063b6dc0f137a1db90ebc825e42cf20c770b3ba780c12edbb03854e8784d157a89bd53fea640c3b860bc30fe1876fd7206ed030edc875e412f216790ba7858bd3c061daef681c30fdb3fa08ad0b46a540c178a3fd5399a6540f137a1f336cfe85d3c118a152d79526e40f137a8cfd0f9f6640f137aae034881bc40d19fa1d3ef881c26d42fbe8abd1a596440f137a1db90ebc825e42cf2154f061787abd3c0708c50a96bc00b5c07e203455ea26f415c61f336cfea180d94c2163f70fe87b7b0c0789bd4d01854b5a9c21edecd01e2af5137a0ae30f99b67f5c3fa163f0a96ba0e56e21e203c55ea26f43e66d9fd5201b87f42d1ae40305278231418f2e7bd6cdea006412f21679500c7900fb3faddacd201f400c3b721d7904bc859e4109e89bd04628573c2e5ee7bd7801e26f43e66edd8e801e26f55ffa08c544de87ccdbffa0d0d73dea1123bffb89bd057187ccdcff9affdc4de82b8c3e66d9fd0427b3aa41a1ae7fd8a96b99b34ffb8abd055b82edc126e93fd0bab875e4186e8abd44deb67f4115a261d77a4a33f327fb89bd0462830dc115a85fd04da85a356bfa0995054abfaf42fb60b9b0f839ccd36bfb8abd44de82b8c3e66d9fd10b2a02e30bfb89bd0f99acd842c6dd9fd854ea2af42caa1e55050b87f5c3dde0a5f0bcfbc044133de1fd85b88584d35fa0c2505128779c2dae0b7706778287c2e3eb6fd0ae4a9bf36dfb89bd04a282315fea21d8ed37ee26f42a5a89bd0f99aeb8510721d8ecd7eeabf4152a9720d57ec3275a5fa0a5d0b4b87cdd1af9d2fd8ae4b0bf43e2e1e7f7b3e70bf61002f77d7a7e822041902179777a4a26f4122e8cfd8a96b7ef3e9fb0801064eae5f43d020c290514858a43c52170f0f0085c043b3a085d587e821dd3ada0d0d641c6c3f7137a08c50546a26f415c61f336fbe826d42a5a9ac4efbec27dc3e1a89bd057187ccc2a5abcb0fbbec20041502168104dba75f3cefb1fff455ea26f419a2156704ab87b5c17ae1d37045b85adc2b6e1e376ebe82a542a5ac37d51bec26d5bf79c37d851b820dc2d1a8140debec75e5bafb08374ebee26f42a5aef496fde828db1afb0c9d44de87ccd72fa0c5d0f0f87a74173aa8b177a4854fb72fbee7d0b7787e7c2ebe15c944de82b8c3e66a17d04da85a342a5ac144d0bee26f415c61f330acfa5fb43e1a152d47547b9f7b4fa0c1f0f3f85725ecfbef4944de87ccc3c7ebbb144de82b8c3e6624dd0a96a26a3b4fbfc7d044fbbd242e7e15c944de87ccd2fda89bd0f86854b5137a1f3318be8dc0bf8fbb07d0b46ad1f4115acc7d3c75a00e398fb0b8f05e2b7984e669b47d858c85725137aef49063c822b42a5a15c50598a26f43e665161142987654e69e2f4d5bf46c1f6151a8abd44de87ccc2b92e7bd57deb7ef417def838efdee26f415c61f3341186bef7137a1f3356a0a2af5137a1f3305f7ad0e3cf7b152d44de69ef62ee21e13455e87ab42f5a086d0bc98225c152e1d370b9b87fdc181e081f042f8297c10fe0c7f0abf875fc157e15c946de875e43c9efcb972de636f63bbe08ad42de8793dd4e2e5bdc4de87ccd66c2093ec2def3aa594e21f0d049f766f7157a89bd0f99826d42d1ad2b8c4dec7ffd157abebd0f5b82c3c2cfe09bf0eff85725e6c1febda33a85dc37d7ba6bd7eb0a2af5cc020bbf0bff87bfc2d3e16df0fdb828fc2caef0e0d35ec2a75157a0929059485a3c17ee536b0f7b822b43f8a4cc6c55ec7634125a1fff6f1e874cc3e661ee50ef287f94102a0c1577b0b5545205aa1d1585e8255c3aae08f7057b8203c181e1e0f048782c3c111e0c8f0b478f13580da9fd90be2a3204155a1ef6d85ec7ffdf27aa0bd41b087dfb417be33d6d9ea80e54462707f51b0af585c072c3615aa89739c2dbeb02d63c0b1cf412f2332d243a71cf7767a168d199691ecb767bbdd1045f76cf63ffe09ff0aff85adc3d6e0b1f0eaf82d7c14fe167f549e78cf63ffe0d0d469e827fc2bfe16b70f5b82c7c3abe0b5f0b3fb64f31a7ba03951189c1fd7ac2e03961b0ad545926216df449e7e4f63ffee541047f764f63ffe893d053faa4f63bfe8a2d4f20624f6e0fea3611e26a84f43e9eddad1442684f6147ebe3d04bcb7eb43c5dbe3d99969a99bbc7b0b710b0987ffdafba08250612828943bce17e70b6b8275c16ee1f77067782bbc103e0a1f0b0f8347c2e3e1f1f5bee85725f87a0d0d0f86877bdbb5a1d8f0462a20e3f87b9fdd441c8763c3af2cc3d0b36b7f73987b5c91043c85ee4159e092f05e28a8051f62415704dd856ec3b7636011ca882a6c3d36159b0bbd82bec180e17710b52876a4172a0b6504b28222411f27adcefeef72c43bdd9fdd84a2a5fb4118a1def0ec7875e5a911b7dd8ae4a8743afbb0b710b0987ffdedba1ead04d6856b43e2e0c970a9b82cdc2fee080f060f87e7c18be17bf0fdf829fc3cfe) (ReplayFast.packedGroup 3 0x9d70fbb8207c2c3e0d1f0f8f85fbdb3fae1fd04f767d0e3ffe8abd44de82b8c3e66d9fd4ea1827fc2bfe1d9705cb85adc3d6e0b0f058f829fc2cfe1f7f047f826fd3f0609450462875155e121d4f0bb787f7d7a4208ad046a826553b059d43c55ea9ef58a8608fd04cb832dc3c1e1e1f067f85afdb7060bdee2a1e2af5e28616c3042b876dc111e089f057f856fdb706083ef8a1e2af5bc860c97059b8203c183e1fbf04bf832fdb70615deef21e290d157a89bd4d2182f9c3dae15d7047b8247c193e1fef4fc182314171e1d796cfeae5f42bdd9a43e92187e5c2b6e15c968416290e2ee20b09062bb490f137a0ae30f99a7e0c128a0be50bf282794118a97ed52218590412c215670acb8339c1a2e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x155705bb85ddc3fee160f068787c3c3beedb830b7b6330e3ffe8abd54618305c2fae0af7067785bbc10be1e5f0eaf87d7c173edb830f4f6a30e3ffe8abd4fa1820942fce) (ReplayFast.packedGroup 0 0x44de854b43ffe8abd4661820a42ece))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 116)) (b8 : f 8 = true) (b14 : f 14 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 29, 65, 72, 87, 97, 131, 136, 153, 181, 193, 207, 214, 232] := by
    by_contra hno
    have : (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 29 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 131 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214 ||| 2 ^ 232).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h29 : (2 ^ 29 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h29, h65, h72, h87, h97, h131, h136, h153, h181, h193, h207, h214, h232]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 29/2=14 by decide, show 29%2=1 by decide] at ek; simp [b14] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b14 b32 b36 b43 b48 b65 b68 b76 b90 b96 b103 b107 b116


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 65 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 65) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 65)) (b65 : f 65 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [130] := by
    by_contra hno
    have : (pos 65).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 130).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 130/2=65 by decide, show 130%2=0 by decide] at ek; simp [b65] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b65 : CertH5.Sinz.extAssign p w 65 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (0, false, false) (by decide)).mp ⟨i, (coord (q i) 0 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b65


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof)
