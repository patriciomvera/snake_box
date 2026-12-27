import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,true,true),(35,false,false),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(35,false,false),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91819355463811))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 31338833158153) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 59927477723179)))) (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 95119232770189) (leaf 103915460059277)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460773)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 127008023109831)) (.fork (leaf 127007486173319) (.fork (leaf 137221566956385805480247430) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 57730333745221) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 59929625468997))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 130306155323589)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330891))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029271330887) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 131405666967751) (.fork (leaf 131406606508239) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (leaf 114912858316945) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 51132995625029)) (.fork (leaf 48933972254741) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 135804250415303) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 136903762043033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 136904835915945) (leaf 136904835899561))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856913457) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69826975162423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310192311) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 141303956283609) (leaf 136905641238745)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4325689)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4325727) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 4309359) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4506089) (leaf 4440557)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4407807))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 100067101294636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396)))) (.fork (.fork (leaf 113261241024556) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 14698315828) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171))))) (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 9866141827)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 39033669476355) (leaf 83022322917507))) (.fork (leaf 91818818592899) (.fork (leaf 13745036271623) (leaf 22541129293831))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209028)))) (.fork (.fork (leaf 118482109776551452418818180) (leaf 24740957888517)) (.fork (leaf 42333143932933) (.fork (leaf 81605370723237347941498886) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 88520417976457) (leaf 120900256527653245146988680)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 48929945346057) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 21442960056323))) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 100617059360903)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 89462576903014139050622984)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 33538124849165) (leaf 59927477723149)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 91277957943850287122169870) (leaf 33538661834773))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 65424767508503))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161687)) (.fork (leaf 139101174472861) (.fork (leaf 69823350956079) (leaf 12953575601)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))) (.fork (leaf 125907840311429) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211393151111) (leaf 121510062301325)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 52232104534031) (leaf 51133264076821)))) (.fork (.fork (leaf 64327403610181) (leaf 64327403610133)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 135804250415255) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 143870437670901272314216604)) (.fork (leaf 140202699514015) (.fork (leaf 53332690018385) (leaf 53332555735073)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 6913024067) (leaf 64328209031205))) (.fork (leaf 130307497681061) (.fork (leaf 61029942616163) (leaf 66528037642281)))))) (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 139104127590573)) (.fork (leaf 140203773452495) (.fork (leaf 111225898279995991999184944) (leaf 139104664461493)))) (.fork (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 66528305946681) (.fork (leaf 68727732084829) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4260105)) (.fork (leaf 4292877) (.fork (leaf 4276501) (leaf 4292893)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4309293) (leaf 4292927))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4309325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4292959)) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585)))) (.fork (.fork (leaf 4325755) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4260223) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4506027) (leaf 4506029)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4506059) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4440573) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 109961363914776)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 109962437656616))) (.fork (leaf 109962706092076) (.fork (leaf 109963242962996) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xd9c059d04ce806707a760e9c069d0d4e82a700a770e4e064e812741138013b0f8e078e81c743638163bc06383a3a0d1d028e048ec02383c3a0e1d030e050ee021c1c1d060e810702076001c1fed07f603f6f86fb02fb407da1dec0ded817b027b403da1eec0eedc0dd835da0aed01760e76c19d809da08ed00760fb6f07b603b686db416d806db0eb606b6815b412d802db879b039b40cda0a6c026d871b031b408d810dbf00360fd683eb40f58375b05d601d6876b41b580b5b826b006b43d5a0eac06ad86ab02ab4055a1cac0cade04ac08ad005687cb03cb6072c1b2d059680cb074b706960296824b402583c5b07160316828b008b7c3858185a042d04160016c3f981f9a07cd0de605e6e03cc1dcd06e681730273601cc1ecd07660366f0d66056680b343998199b02660466803343e981e9b81d306d34169a034c1d4d8353015341298029bf8793039340c9a0a4c024d871303134089a084c004dc3f181f1a078d0dc605c6c07183b1a0d8d02c604c6f00c60f4683a340d18351b05460146872341918091b8223002343e1a0f0c070d86c302c3406183a1be0d0c050d04868043078360e0c060d0506808307037060602068203400183feb07fa03fa86fd417e807ebc3be81bea05f504fa00fac3de81dea06f50d7a057ae02f41cf5067a813d023d600f41f7507ba03bafc36e816ea03750eba06bac0ae812ea01750f3a073ae06740a75013a871d031d604740875003a87ed03ed781ed06ed4176a03b41db5836d016d4136a01b41eb5c1d680d6a1ab5055a015ac3968196a04b408b5f005a0f9a83cd40e68366b059a019a874d41a680a6b824d004d43c6a0e340635828d008d43868186bc0868106a00350fea07eac0fa837aa0bd501ea0eeae0dd405d504ea807507b560ed406d50d6a056aff016a0e6a8335409a811ab006a0faa83d540ea836ab82d500d543aaa0d5405558255005543caa0e540655e0a5402550e2a831501156085400550fca83e501e570dca05ca80e543b281b2b02ca04ca806507a57c1d280d2a1a95054a014ac3928192a0495044a004ae1f140f15038a86c502c5603141d15068a8145024578045078541c2a06140a15808507054182a04140815c00283fca0fe503f20df2c17c807ca1de40de5f81790279403ca1ee40ee581b906b9415ca02e41ce5c19c809ca08e500720fb2c1ec80eca1b6505b201b2f0eb206b28159412c802cb0f3207328199414c804cb87190319408ca0864006587e903e940f48374be0ba403a50ed283690169609a401a50f5283a901a970d52055280a943948194b02520452802907c9783c901c94364a0b2403258749034940a4a09240125c3c481c4a062505120112c3848184a04240825fc00483f8a0fc503e20de2c1788078a1dc506e202e2e09c401c50f6283b101b161ac40ac50162873103317813102314018a1f440f4581d106d14168a03441d45c1a880a8a094500a20f22c1c880c8a0a440245f0e220622811141088008b0fc207c281e143708170b80e1076141b0a05840985806107a141d080d0bc1508050a1c8506420242c1108010a1f0507820382e1b040b0501828741034160504090500820f02fc1c080c0a0a0501020e02c1808080a080500020ffce0ff807f90dfc82fe00fe61df80df902fc827e007e787be03be40df21af80af980be073e419f204f808f9c01f03ef20f7903bc0dbcc16f006f21d780d79f02bc04bc805e43cf01cf3033c053c809e438f018f3811e021e400f21fb80fb981ee06ee417700773c3b701b7205b904dc00dcc3d701d7206b90d5c055ce02b81cb9065c812e022e600b81f39079c039cff86ce02ce406721d380d39814e024e402721e380e39c0c70147202390e1c061cc0870107200390fec07ecf03ec0dec82f6407b03bb306ec02ec8276403b03db383b601b6435b20ad802d987360336409b011b3e00d81f5907ac81d606d660b5803590eac83560156704ac00ac879641cb00cb3052c012c8716418b008b3c10b000b21f9907cc03ccc3730173203990ecc06cce0598099900cc87a603a6606981a99054c014cfc393019320499044c004cc3e301e3207190d8c058ce03181d19068c81460246601181e19070c818602867808607064183204180819800607fa41fd207e81be9c17d007d21de906f402f4c13d003d21ee80ee9f03740d7482ba405d039d306740274823a401d03ed383da01da436d20b680369875a035a40ad012d3c02d03cd20e6903340534c04d038d20c6902340434e00681fa907d481ea06ea60ba803a90ed406d4fe05a809a900d487aa03aa606a81aa9055480aa072a706540254822a401503e530794039486ca416500653c3a501a52052904940094c3c501c52062905140114e1c280c290214820a000a61fc80fc903e40de4f82f200f243b920dc805c98272007243d920ec806c9c3590159202c90e640664c0990119200c90fa407a4f03a40da482d2406903a9306a402a48252402903c93839201924149202481c4983120112410900093f0fc407c481e243710171301c40ec4836240b101313806207a241d1206881a8982a200a2439120c880489e088800890f8483c201c261b080b09018487420342702840484804243c101c1303040504808207027c18100812080900040ff8c1fe00fe21bf105f801f8e1df00df102f8827c007c61ef00ef103780d78f05780178873c419e009e30478007887dc41ee00ee386dc02dc406e21d700d71815c025c402e03ce3fc1ce00ce20a7101380e38c18e008e2087100380fd8e0fb007b10dd882ec00ec61db00db102d8826c006c787ac03ac40d621ab00ab180ac072c4196204b008b1c01603e620f3103980d98c166006621d300d31f02980498804c43c601c6303180518808c438601863810c020c400621fd00fd181f406f4417a203d01dd1e0dd005d104e8807407b460ed006d10d6882b400b470e6806688134411a001a30fa807a881d406d47e0b5003510ea8835401546095001510f28839401947052801288714418a008a30428002887e441f200f23c3720172203910ec806c8c0b20132201910f480748e06901a91054880a4072460c90049104480048f87c403c440e221b100b1180c4074441a2205100911c02203c220e1103080508c042038220c100411e081000110ff083f801f861be00be101f087780378702f004f0807843dc01dc303700d7082b800b87f0e7006708138411c001c30fb007b081d8436c016c380d8075841ac2056009618058079841cc206600a61e02601c61063081180218600601fa107d081e806e8705d001d0876841b400b4304d000d087a803a87c0d4035420aa101500e50c1940094208a100500f90e0f2007210d9082c800c861d200d2102900490f00900f10838840c40144301100e108308408401043800807f041f8207c01bc182f000f043b801b83f02e004e0807043d801d8303600d6082b0405803983833001304118200c01f4183d001d0436820b400341e1d400d4102a08250005061e400e4103208290009070e20062081104108000830fc007c081e006e07c170007021d8106c002c0c130003021e8107400340e0a8002810e40832001206088000810f800780f03800d8082c0406003a03068002808240402003c03838001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b06ad82dac173617ad072687d342d9a1ecd0ffc4a86613220b511ab48b14278330dbb06094b0662f160e3a9a0ccd4242e812419860082ae42d722d80980cc5b24166a0c87054382fec3ff60e470513836a419aa0e049ef4c28f43fd12de986c582f6c4bd30b5d045e4e7a618020abd066c82b642e822ee98b7e8241c1a0e0a169d74c30042d921ee3071e82de4138e0dc705e382fec3ff60c0706fd8221c1c8e0d270b8387d1c2d0e0ce71a3485d0418622e689ab4c277c17760ba30bc582dac3ff1216986438f9a617f61fe69734c5ac41b6225a90ba8823441b5216ed0b848b1a618da1e609a34c30042d920b350f71838f41aa22ae10b5882ec41a420d31071885bb41b520d2d16d4c33542ed135a9866a87c124b5316c9059a85ac4148a17511f54c38d41b512ea985ae85e8a6d53084b05cd49aa614fa3aa986c5828ea5553097b0bc5827aa45530bf90bfc82e8c14a134a9865e880a43d860dc30fe1829f414760d8b0ba5835ac3dd63d290fbc88ca66ca222c89e94c2ae410020d35055e88b244b9208f9042c85ae4197216fd042f82b643db21fef054f82d1417f217f9057282e8c144a1ec10528480a61a6a0abd1db88b0243fde0b4511a488b2411f20b7905a18d7264d0225c9860085b243fce0c17050b82fec180e0d07064385e1c1a8e090713a448b26180216c904e382f1c2f8e0bfb06038381c1bf60e470b438311c4e9317410464833241442377091a4c30041a6a0cbd055e8216454121ea305d18277c72122689061c85ae42dfa09d90f6c85d04153e0dfb156082fec15da178705ef8232419920c0905b88a62414fa09630409836ec19720d8b042f837ac15ca1fa494c4c34d414760d8b0f758289415ca27e09344c2004197a0abd1d8485bf42d060a7d051d8362c2e960d6b05fc82944140208c1054e8ea424e1309c70fbc4ec2618020abd04ec85c0c2e821f791a84c37ec4a130bfb04e34e42618021fe7050b82fec1a0e1787048383324124217409504c5fe418260b6b1e04c5e2c17752c09860082af449c232f115788336415b208d90ba085bf4153e0dfb05fd85e1c11920cc9060482dc44ee20d35061c826e410be0ae50fd2885841bd60d8b0f754abc67c820abc9978c30042d921fe7060b8285c17f60c0706838321c2f0e0d4704838f5826ee30bf114b049dc61c461f789db8c5b241a6a0abd0f908d9446b622db105a287fbc15720c3105bc87de42d620ad90ba8830144f620bfb0bc3823242e120da904a38351c3ff60c0705938305c108a0e430b7e49ec62d920b3507238349c47630da9071a85e125b630c3118d84d6c62d0e0c07042382a24119131b1865e82af41b6216b104c88874415720b790fbc821642e0623310ff782fe416d6178b05dd8304c102627410f518277c14fa0aed04b182f7a46630801069a82344180a08d904ef82a7c60620dbb05dd87eec1b16178b06258262c13d6083b0bc082a7416ba09f1045e836d442c13031865e82af4182608130b518598c14fa16830b7e8205c108a1ffb05934d7461ac608130f42836ec1b16176a90e8c20041476093b059d8362c10960e4b06b58796c1b760a5b05258204c2f0216631da882f7c119a0aed04ef824345dc13b518f71838f4155a0ab905bc8216417f21fef0468830142dda08450fb38b94617f60d269b28c271c4c823a5185fd8391a54a308c91928c5c241b51225195f0832f278a30963053e4b1461a6a0d5105a887fbc13be0b4513a0481461a6a0d450fb187a126f2309c705bc49e4613361f3b06dd85d3460220e0d06868d6462f4617e292c8c200414760b3b06c58392c13360a4b13484da461b7216fc9348cef842f013a918400828ec16760d8b0725835ac13361f3b06dd8292c2e9a0c130bc087f04121a170d06e08ac4617f217a29988c2004197a174d05a688444170617810b86829f262230aed1d4048446197a098b05258362c1c96099b06dd82cec169a0813060982e0c10060a7c9c08cc0441025281186dd8204a60230cbd0ba682d341a1a37e185c1829f24fc30cb9042f4ef86161a174c95f0c204c182609630b51829f25bc30ab90fbc4d78618020d31055c85ac42e8221e1864382fec1bf52ee185ae830b26dc30cbd04e185f0c14f92ae18b64835442e4216b105f8838c41b5124e1860085b24138e0bc70be382fec180e0e0706fd8391c2d0e0c4713208f58611920cc90ba082fc41aa2296186d482fa42d612161842c82364144a0a9e9b30c2b242d661f9d042e85cf264c30cbd04098304c48c2080317e049186153a174c9c30c20041a6a0cbd04888c4042e8a3dc1129085e0413160b8b0fc58292c1b16178b04258392c3d5617ab04cd836ec17561e9b059582cec778208ed05118204c18263b210b5e8200c18062b4104bc829e42dca1e8d0fb1822e276430d35065e829f42f060a790f3c837943eb125218400832f4122231011ee085e0413161f8b05258362c10960e4b04cd836ec16560b3b04768288c10260c130f518ef045f830a7d05c189f06153a0b4c9de0c2b242d660a730b3987ca27b830801065e87bd413ea0cdf1a008ad0443830d8b04cd4fb062d920bb106d887d4410620da89560c37ec100e0bfb06038321c2f0e0d470464833242d920bb106d8825a417d20da893a0c7db417460c1295a0c23b414460d4c91a0c3004157a2f8105fd837ec1c8e1fe70ba0899047c8308f91720c248c1c4616fc9320c30042d920bc70be38301c1c0e168706238232419920c610b8485ac412d20da897c0c30042f0e09c70464823e416f20e2305308b6064b0217409ac0c381c2f8d2581855e837ec120e0bfb06838271c142e3681847c89a06124616fc9d40c30042d920db105d8828c41262348185a887d447103174106d48201c41030c0706a34fc0610020ac9061f836fc2dfe26009580c2af43d660b230451824142e3d3501860085b2419220a910b584c40610020ac905b787dbc2dde26018bc087ca43f163201842582caa44030ac90ff78347c3e513401840082b241316092b0bc082afc3e51) (ReplayFast.packedGroup 6 0x178b042585cf413b6093b04f48f832771b16c9059a8288c7fea360d0b8f82c1469aa08550fda836a43ed22a8d06c585eac18f20c390fc24aa3610020ac9069a832f42d66098b049587b6c1476177b0bc087ca43ec2097904358212c11361fdb0bdd85ed4182608130585879cc15ba0aa30b9e8f83614fa09630fee4d8361002300d06c58262c75ea17810f5187d84182609791c06c5eec1096086a9806c200478ea0cbc9ffac2b241a6a0c19050c87ca47e02092b0fb08362c2f5609789afac23e413de0a2318ba8fbd41aa2171e9f7acbdd42cb23af506c5895d275eb0801065e8262c14761781053e87d842e72168d0f3c829ac1c961f9b13e04bdd61002257506c58262c2f021f6104bc821ac109617bb1cba495d61b76397593a082d4412fd31758400832f42e420d05050685c7c6c6a36b517da8362c78eb17ab06dd825e418f20c13040987d842f061ea31f4a4bed610020cbd04c5828ec2f021f6104bc821ac14d6084b072585eec3f360c1304098ad043d4637e09b5ac2004197a16591b9a8362c13160a3b0bc0829f43ec217390b46879e456820a6b072587e6a6e6b0ac9069a85c6c13360bdb06dd8304c1bf217b5054e822f42e9a1f3d0fae87d8413d23f009b1ac200415920d35060c828643e523f01049587d841b1617ab04cd879e4406b17a115a04ff5611ea0ab297eac2f743e5137d586c585e2c2cd60b6b057c82fe247ab0cbd05e1890525bab0b350662823e24bab178b04ad4e75617b617db06c585e2c10b6095b0466838b24dab1f290b6885e0255ab3d65051d4cb561ba61f1c916ac2f6c5aca083a966ac7b74115934d59faa82cd249ab1fbb1c6ac312c107528d5842587f6a61ab0c790550825e27eab0cd505824bd561aea0ab29baac2cd4138a08f89daac20ec3e792b5585f6879a266ab0a391e8a87e927aab098b05258362c1c960dbb059d8894262ab16c9055e8201c120e0c0706838351c142e0da90b7e835a412060b03065649156180234810b644a15613161780982ac24e46ba120558f598bc1415660cb30fc985b4c19e52b95846485e1c148e0bfb068382e5c1b2e24649ccac2004197a0b39069c8fa5614fa17811b4ac2cec4d2b0e4b05254ea56180e1f9717824ca56157a0907144a8341c142e16fc924ac5fc43fe23880944ac7acc1bf60807153282fec180e16d3054b87e5c19e61f9305594f45610020cbd06f582fac2fd60d8b0bc58212c2f560e3b0565823ac40a216850f4285f4411420d630f3c8905610460a7c9c0ac2b14166928158b648232419921f0905f8836a26fcb16c9059a87acc1c7a0d6906d4820243dba0c35046a85fcc15e929e58444836a263cb0d8b06dd487962d3a30389f72c234417612ee58698836c26dcb0801069a838642f6a171b044d8362c1096098b0435879e451cb0b61067085e0241cb080106dd85eec1b16084b04c5821ac2f020ac10f3c4f5961b160bda96b2c362c18960a3b0fdd8894252cb088904644c5963db216d91f32c5bf41b7217409b32c326c18260c4b0fdd4a9961bf6080705fd8301c152e1f971232cbc1419653865978282aca50cb08350fc24c1961a6a08ed1e4c8393c1c320d9d17fc88e92574b1761057085e02474b3b051fc28c1e410020d35065e82af43fde2fc505bc87de410b21703150487a8c174629250bda85c6c3e36089b064d8362c2f16084b0625828ec3e960b6b05cd87eec14fa0bf9040982e0c14a208c106e082532524b0c01069a82af417ca0a9f0b6c8388c2dfa0817060b8285c3ff60c07068382c9c104e09070b7c85d0418623a4497e2c30042d920d35059a87b8c1c7a09c705e382fec180e0dfb072387f1c1a4e0b970b4385e9c19ce16f91d22830c41a620e311f8c85d041b521f41150c82ec42dda0acd16a285ed43dca0be5042f82a7c106a1f551ea2cbc1415e92d45865e85c6c3e360d8b0bc5828ec3e960b6b053e829443d461ff89d22c34d4166a17850422820d42cc6085f040987b94508b1fbb0bda8312c19353f858b64834d4166a0cbd0f618370c3f861f79053e8271c178e0a3b05fd8301c1b160e470fe382e5c2f4e171b0bda87b9417ca085f054f820d45e0a0af50baa87d542df2208586d4838c44f612f05859a87acc3d1628389d82c20041a6a0c39065c8217c3dca17b50b8d87c6c11360d8b0bc58212c13160deb05b5828ac17361fa5048485e0415c20d4905e087b042f820bf90ba68ab643fdd2ff9869a82af4168a1fef183c82ae42d7239e9120c83544693239f98b6482cd4157a1ee3071e85ac417620d310718836147cf20bfb07238599c3fce0da9066685bf419aa0e0505138389c124e1ffb06038341c1b8e08e70f8382d9c11f216ed048182c0c2e420d6904564f9e62d920b35055e8271c184e08f906828381412060cd50b7e836a441020c16943ccb06413b53079945c8eee416f21f79056c8388c6fb13bb9860085b243dc60e3d04e382f1c17f60c0706fd8221c1c8e0d270b438339c2e820c310b58836c44b5208d10ba885bb41b520c6d0f4487982517316c9059a87acc3dc60e3d066c8354416f209c706e382f1c17f61ffb06038391c172e0a270b4385e9c19ce16b105d8834c41c6216ed06d4833541c0a1f0505c28318c15ea28398b45833ca60731e9304928aaa418652fd98bc5825ea6fb30abd0b7e885a467b12bd985fd8321a67b316c9059a82af42dfa39e9040b8305c18621ffb060385ac4164e0d470ba88301447612ad9840083004197a1ee3071e87b0c1b861fc30611829f414760e3b059d8362c2f160e4b041582f6c17d6167b0525822f41aba3a990fbc8271c1b8e0bc705fd87fec180e0dfb04438391c1a4e1f470b438339c7b3217410f90830c42f0216b106d8896a415c208d104a485bb418122c689eccc20042d920b350fa0835442f0216b10bb0838c41a920da905b88b6a275330c39065c8217c1aa608649e4cc2e7469512c998bac82fe269330c870b4382fec180e1fe705e38da027e330ad1069882f7c12c60c8d0409836ec177617bb06c585e2c1096)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadd06aa822f417e60c9d06ce8324c159e0911044c88ca411f21f79042c82ae42ff224bd0b8f8222411a20da91d288e78a7f271f3d0fc682eb26f2716b30ff185eb43f5a1f8d06ee822f45b271ef30f394d64e79260bdb041d8362c18960d5b051d85dec3f762a9310d187f8a55270cbd04b188a4e3f860a7c9e49ce44c12c60b6304f1832f42d661fc3053e828ec12760d8b04258796c11f61e73046e822f4189a173d0b56820b272270ac9065e85acc7dc633231d11831a414d20ddd17f1879cc13461fe306dd82eec1b16178b051d85bec17e60dfd1f314bf8e2ef61f7b047d8362c2f16084b06dd82d6c12761fe305e68908a73c70b35061382a5c5eaa0b049f71c2b241a6a0cbd0b598c98c1b160dbb0ff1827f4134639630f39837742e7a0cdd04e687eb416b6175b0bc58312c1a560e3b04fd87ca414fa17d50f4187c2a72c70cbd047d8212c12763e6386e1829f25cc70b35065c820d43ef23dc30fc24c98e15920d350b59824ac1ab60a3b0bbd8868c3fc60bbb0bc5832ac12b639a30f39823742e7a08bd049682f743e520d5515aa4e68e1bba1f3d0fc6821b243470cbd0b59827f413460a7d0f398260c1bba086c9151c2004197a0dc30fe1829f414760b3b06c58392c2d960a4b0f98822c411822b2386b085e0266470ac90b598e88c1bba0bdd0f94824ac3e560d8b0725836ec19f636238ff18268c3ce53a238b9e87f341b9a1fe30fd68b08e6e860dba9a11c25542ff1242396e1832f270471f5d0f944a08e1546302384c982fca40470801056487b4413a23cfc93e1c5acc16c609ad0f3982b742e793dc392848349a5b8717ad0ff18260c13fa0a7c94e1c5b2c1b960d8b072585dec10f626c3865e85acc10260c1304b182d8c71052cc38564822f410d20d489c61c2b242d66092b0bbd8caf43e512f43844c82cd26e870d8b06ad49d0e53ca08c89da1ca9442e812b4384c587e2c14960d8b04258392c1b7608fb059d8dd3262871e9d14c14850e1b160c4b041d8d90e3d3a3d7d045e85d74648730830f9e4890e1a6a0cbd0b5985f9450fa0d8b0bd585c6c1b7609790f3c8304c10260c030bc18368c1bf20a7d0bda824ec161626029cc1c7a7476052983856485acc7afa08bd0f9e85d7417ba0ddd1541c7ca465071e730f958392c19f52c8394728200269071f291241cc80412753883853e82a8c3ce53083856485acc1256177b1b81ce5f43e512703992885d0276070ac90b598262c3f160d8b042582f6c165608fb1ebe822f43e7a3e0392be87ca25c070d190b8c836a24c07084b047d879ca54070895059a4c80e2eba22038685879ca78071f291601c23c41a9134038ffd87e1a480708010f4e8352412920cf1050485e025ffb0a270ffd8371a4ffb0bdb06c5828ec47aa24fc91fec212c14553dfd85e387de25bfb0bdb041d897f61b160c4b051d85dec3f76374c9f7ec5fc419912efd84a482ba43e7926fd8600823e43ef216d90f5c85d0279fb1f2906c885e0269fb3d5d059a493f6197a1fdb041d8212c1896086b0fdd879e412f20c13040985e0c46fb0c03053e4f5f63d3a2d7d8fae822f26afb0b910bc0495f62eba397d8bee879ca52fb0dcb163e4c5f610020ac9051d824ec16760d8b04258392c2d960b2b05258b1f611620cb105c885e444da9287d8400832f413160a3b0bbd8dd342f76084b0435825e43cf20a590b2c85e042e720a7c9cdec2f6c10760d8b0625828ec2ef61fbb11ea8dd32757b1e9d045e4aaf619e20d48995ec2b743ce522bd8b6482cd416321f1906d4492f6180208c90bc387e1c188e0a4705fd87fec1c0e0d0706fd8391c1a4e1f270f5385c1c144e0d670bf38325c2f8e0d970ba087d046aba08ed060085b241a6a0b35071e8b97416e21ff1051082fc412420d211dae82e7c1b521edd0529822b42e3e1f6904bf8315417460b5d1a6e8304c4dba23d504f78ff5411f126dd8564828ec12760d8b0425822ac16562f5c9a6ec2b241b760bbb06c585e2c12560cab17aecb2b43e5208510f344ed7618020b350510824847abb17050f3a834126abb0d3504a282d142e8a171f04f78f97619b208f8972ece05474b9365d84e282cd24cbb1ec5059a4e9761a6a256d13ce85c7c70ba0cd906ec8de7413dd385d869a82cd411f22b0104f785d546f3b0de505cf49e761a6a0b350b598ddb47c3a0859047c827bc2dca1659043c85d7c4e3a309d051d824ec1b16084b06dd823ec18260da30f3982d8c106a08ff069883112613b0b35065e829f4106a3f4d062249c7610020cbd0409836ec2f760d8b04258262c14760b9b0bc0829f42d1a27c09f0ec20046fda0dbb0bdd8362c1096098b043585e04483a28ed04f7490761a6a0b350b7287d842ebe0a79061c8a1926fdb0d35059a8304c10261ea31476827bc2dca175f041a87e14188a0c391576829e42f560d8b051d85dec6e992aed8400832f43ec2178105258fd341c960b3b053e4a3b656da0d349876c29f43ce6093b0425823ea6edb0d350511827bc56db1f79047c85b64173e0ae5065c85d7a4adb0c01069a832f46bea0859071082c84771a09ef0b6c833643ef20b9f0be285c7c18720c5514568370c3f860a7d051d824ec1b16084b06b585c6c17b60dbb0595879ac11f62cad0bda8bab42ff21fe3064282be25d5b16b305d18368c12fe1e73045685c2c1aba173c9656c2b241a6a0c19050c87ca2515b0ac9069a8e4b418320a190f9489cb612560b2b0f958362c10960e4b06dd824ec19f6374c9c96c20041a6a0cbd0b598d5341b16098b0495859ac19d60a3b0b9d85dec2f02374d05dd87eec2f160c4b05b5827ac193617b50b6a8cb34739a1ea306d1829f43ce6168d05858290a739b0ac9069a8a824100a0af90f6a82f54178a1f290bd482892659b0d350b598394c121617650f3985d7c1b461ed5057c8a8227e9b09630698823fa6e9b0cbd0b598304c10261ea306d18f53614fa2d4d8f31879ca6a9b0ac9069a832f42d66171b05ed836ec2f6a0c13040989d0416161ea306d1825fc3ce608ad0fbd823ec1aba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad9047c8bff412092dc7865e85acc3e760dbb0ff1827f4768d21c78fae85cf27d8f0cf317828334c196526c7855e85bf4785628870ff348b1e60e622a29e63c5b243d660b950fca85dbc748e3b3b055c87de47b8617849ba3c7f0c7cc527478ffd8359a768f1ef30bd14ad1e11ca33479efd8271a468f1eb30ff38305c17f60c07054b87e5c5c8d31478f9e822f417ba38c29723cbc1419e60ad306594e91e2d0e2f0712558301c1b723dfc9623c2af41c8e0d471d7d82fec180e09c7060b823e43ef20ad91b484ee1e180216c9059a82af43d661ee306918390c16860943052287ccc3f6a0935071a833cc1b520c630ff985da4115a3f070f824d21e11a22a0a9243c391c75f6288785fd82ae44e1120878f69832ca7e0f09210f864bc1e157a0c870b4382fec180e1fe705e38c01c2df92d07849a833ca6a0f16c90f71838f41c620c3106d4892ac7896175105d882f1c2dda0c0706734881e17f60e0705cb8265c48c924078f9e8377417ba2bfa9803c2b6411f120078f538269c17f61ffb05d385e5c7a892bfb86dd891ec1b1638c29efdc2fec3d4d2dfb91948f12a6bf7175d045e497ee1bba1e729cfdc7ca417ba1f3c98fdc5b2411a217510f3f8377c1b5126fb915e8c44275f70c0107238351c17f60c0704e38201c421524fb8b6f85afc117e31110b9f483ee1a6a0c19050c8386468020d8b06a58266c17c2094c9ebdc5acc1b76247b06c5823742ef61e7298bdcb2b43e79217b868587cf27cf716a3139d4b9ee1a6a16b306a282ed43e7a0d0b113dc238c3ce616bb0bc587dea48f70dbb0fdd8362c1896092b041d8b2b4117937bb91dd87cf4117a0cdd046e886ea47770cbd05ed820ec1b160c4b051d87eec49760a7c90ddc2b24197a16b318418362c1b7624bb053e824ec10960b2b047d8dc0a49771fc30b5185f8a51770cdd18414c2ee11ba09a3045e893542fc5373b9d058391a4e771fc306094ecee180216c9059a82af43d661ee315cd8284c2e261f130fb9823cc2f6e1e8f0637824fc3f7e0dff0bbe85dcc6e16294b1225832742e8208f90fbc837ec2ff60807046c830e417f61ffb060387e7c152e08c7059387c5c1a8e17331ccd88af414ea16b106d88264411a21751060282dfc1b521f69146d82ab42dc60c44946dc34d42d660aff0622832e42cc60a6d046f87fa415ca0c09142d8370c58b625e905ed820ec1b160c4b06f585dec3f7608130bf1822d41346166504a9879ca58b70d3505da8b2b461360812942dce26c5bd20ac904958216c3e5208cd066e8926a57370c01148d8a52c2e820dfb05fd8271c7895399b85b687db43d620db104688377c4579369b86c5820aa4d3708010564834d411220b3704ab82d741c32249b9da5822f271372cad138d8c26e63ca092a904dcf5943e793f1b8f9e822f417ba2ff2938dc34d4197a0bb5165687f8c10260b2b04fe8212c12760a7c948dc30042d920b35055e87acc2cba1e5d04ae82adc3e1e09af0b5f82ffc2d520d731e258271c1b8e0bc70be38a0ac17f61ffb06038381c19460dfb05c38349c3d4e17670b7385c1c192e0ce704cb85d043e820d51066c87ac42d620b6d040c833d418ea08990667896ac4c562cab0f7e8dcac3e060883064e85ccc2e420b7114358e5ac2cc6091d06b64e5ae10020d35065e87f8c2fc609b506e1829f414760b3b06c58392c10560a4b072483524194217809435c2004197a0dbb0bdd8362c1096098b051d82e6c2f020a7d0bb08370c2d1a0b4c92d5c2af410c60b2d1e1585c842d720a450ba187d0c2e660a5304528227416ca0b889655c7b8c1c7a16ec9255c3004190e168705fd8301c1bf60bc710854dcae18020b35055e859f415b22581047c85d04178e17c7141583544180e0e070f8185a1c132e220a9315c7b8c1b8e282b0ffd85c5c14c53c2b855e8e7a42dfa08f9128487f9a50570c0104e38371c178e0bfb0ffd8301c1bf60a270b4385d041aa20cd918454d72e18020abd0f598a52c2e820dfb05fd8271c112e0a97047c87de473d208d9056c8330c54ca08b305b98294a519716b30b3585dac2ef60cf90f3985d8c3d093b4b865e82f6c2fb60d8b0bc5828ec12b60a7d0b51838b2529716c90f598354419b208f906e38912c3ff60d950fca8289c1c093c4b847c87de42d7239e89225c3004138e0bc705fd8301c1bf60e470b438822a4f17080704838301c1a0e268a91c5c2b9c2dce09ed068e4d62e4baa17da92c5c5d0473170dfb04038241c17f60c07068382a5c4d171f97050b82af43d662a65178287b4c15a60ab30b7e87e4c19e5308b9b0582cd241171741115e835442d61370b860082af43d6617130f898227c11660a9704cb82fec1c0e0dfb0be38842e7cba17409f05c5d0413b216fc9b05c7c1412ea16b09d05c2fec152d2a0b915e85ac264171f15059a4882e2d620cf505594b02e198a0b349a05c5acc17b6083b06c58312c2ef61fbb1b114bfce159216b3046e8337455052bf3855c85d0267e70c01056485b24166a0cbd0b59825fc736627b306e187f0c14fa0a3b071d824ec3e2a0d8b0bc58212c1b760b5b05958296c11f61fe30fa68271470e60ddd05ee879cc3e521ef306d182ea4117a171f064e8367411a20acf048882264465216b1047c8321c2d0e0cd905fd8301c1bf60e4704238ed0a70e71f3d0fc6836b260e708010f688808c2f0208e1065849ece197a0bdb041d8362c18960a3b0fdd87f8c13fa3e629cd9c2cd4197a1f6304b182d8c135a0cc5115982f6c1b160a3b114948ace2e7a34b30f9e4b2ce2eba1e729a59c2b241a6a0b35065e85acc3f860c2306ce829f4159e0a3b071d824ec1a761f1506c585e2c10960c4b0b8d82eac17d6167b0595823ec2dd60d530f3989f0c1be61f2906e885ba411d21f390bda824445cc6175f0572837143cc927d3856485b241a6a0b35065e85acc138a359304bf8370c3f860a7d051d838ec12761f1506c585e2c10960d6b05ed836ec15f60b5b0595879ac14b608fb0fa68de4c3ec60b6304f182be43ce63f9305ee87ca41752) (ReplayFast.packedGroup 6 0xa990f4c826643eae0977049785cbc135e17af063782204682e0bdb0bed87f6c107630b706c585e2c10960c4b06aa85f2c19560b6b04f5828ac3f7617f9060982f3c3d8608c5069a8d47c144609cf06ce823c43cd209911b8f82584413f0a4906a487b941611371f9d238b11c457a2356958fc28443fc21740918fc7acc172e3727140b4d47e166a0ce5058a87f3c623f1f7105124847e443e2f569f0fc2b4c15152e1f86d48d87e5a4e0cf2930fc9b3c783e0cdf055f8887e79ee33b69e0fc2b24197a16b319f787e7414ba1eaf1b3088b542fb623970bc582ff412b6082c99f7c200415920cbd1eb782a643d320b57071783404682e0bdb0bed820ec616e0d8b0bc58312c11ba092b0fa582dac12b609cb0fdd87ca47aae0c1315b78b55c79ad276f869a87b947d1d2b6f8f708293418a2092c9eb7c2b241a6a16b31be783254152a16950f4a826542fae083705fb87f7c187e093f06398f0bc60de0b6f0bf28cddc75522d769837c34d42f7236af0f7285ed45aee0c9b06c58312c1b560deb053d87eec3fc61f6304b18354c18ca0865048487ce26d5f085f195787b0c45aa33b69957c2cd4106a0cc5065c834d4166a0cbd19db85f6c18762397116a85e2c1c9617fd05b582a6c2ff223170ff782f94153e08d90baa85de4138e0bc705fd8301c1c8e0b970bd38bc14457a0af49e17c34d4102a17b516bb8326c1b160c4b051d87eec6dc20c129be7cbd5c10020ac9058882244639e33b69ee7c5acc1ab6177b0f3982d8c1bba1fac98e7c32f4472e30b70b5e82374769526cf840082b24166a0ce511a785a043d021711044882ca42e523f4f0f8a8335a7e9f2b4f046e8b85c12b62a17114b4ad3e6d6e23d51a5b48d3e166a248f18c78b5dc1b16092b0555836ac1bd60a3b053d8f13c689e0e2f042f8cddc142a0b6e9e27c2cd41c2a0d5e9a27c2b24166a1f2905ee8d05c10760c4b0fdd8304c3fc61f6305b18258c5b1e0e1506174b63e166a36e111ea82d4c3e2a27a698c7c2cd41c2a0a5e9f47c200415920d35065e85a6413320e2f0f5787ca413aa0e090fd24923e15920d35059a87c54162a310f071787abc3f9e2d771a0b8362c187630b704958392c2caa1f29054d8a95a621f28f70400834d4197a16b30f7a827d41bea0cdf055f82c041902169f1e7b8eb9c4dee08dd049e8c6dc16c62ff30f39827541c12177b0fbd8362c2f16174b0b8d8796c2d5617b50516837a418aa09d1062849bde4e2e173d0f2d82f741b1634009e7bc5f6c616e178b046e8256c4e2d28f796bb8362c13160a3b1dbb85bbc16de2f569dbbcb20c7aee3377918b88f546cc93d7793fe8e5da5aef171b05ed88c5c72ef36611a0b4a5de1b3a317785ae8cedc1c1a2e778bed8eedc10392677859a8374c186a09890472489de18020b35055e8331411f21f790b5c82ae47c1520778f4e823c47afa37b7850e85f6c776f178b0b6d4aede1c8e0da899dbc2d74757923b78ffd8381c134e0ca714db496de3e4e1ea714dbc5f1416c931b78ff18b08c1b593eb78b648b80c166936b78b59828ec12760d8b0425836ec11f63296965bc97ec2d6534b79feb8304a496f1eb306cb8215c7d8d30b79a1b85aca416f0d5b0bbd89d9c1b593737869a8ed9c3cf22d370bda8275417aa08b8969bc29643cb20b54929bc2b9418aa17b4949bc2cd42d120dd3041a832e411ca1ea704d382fec3ff609c7040b8bb5c7fcd343785ed820ec1b160c4b0bbd87eec652d3fd786dd8cb9c1b160b6306ee8356c3f5933d79bf38241c73160d07050b8bb5a4baf2be70ba44e75e19f228cb19aa824e43ea53ed7844c8c1925daf2e41055e4db5e12220dee936bc37ec2e813ad7846c88d0255af398b1bf34cb5e1a720e390fea4f35e153a0e0d045e8d62c125938d7860082af4468208f90fc08d7225eaf3b5711cb8d05a4eaf2b9707164ed5e3f8622d51a0b4cd5e5bc23c4a91abcd41c2d613d579a11834d25aaf0ac90f648905c18a13957859a8255c2e2a0cd690abc2cd4112a0b350f8a87e3a4caf0b35044a85b3a54af09d50bda4c95e2f0e0a4705fd8341c172e0d971c324e15e3fe20dd906d2833247f2f34030b534be5e180e16869bcbcbc5c10012797865c8236475d12b9792ea82eea672f0899046448e5e197a0bdb041d8362c18960a3b0fdd8c25a632f16b306dd82eec1b16178b0bbd85bec17e61e72994bc9d9c3fc52297865e8796c12b60d8b0bc5828ec17763097853e8258c3fc53f178f32830525e2f08a10b5085eb24e2f0801065e87bd41bea082c918bc2b241a6a16b3054a85a542f6939179d05822ca522f0b9706794c45e1a6a0d930b2a824925c2f0801056482c4411220e2c950bc208c2f160bbb06094f05e3eaa2c178fe282692682f0a9d1d734905e13a208b09c0bc274c65292817857385b9c13da171c9ff3c2cd4198a22669bf3c30041c2208110ba04af9e2f0e0a4705fd8341c172e0d97178287cca73cf16b3049587cac1b160e4b06dd833ec6ecd26e7852a8289275cf1f3d06ee8fc6a65cf16b31273879cc44a231e50bbd4939e2d660a3b049d8362c10960dbb047d8dd9e1026276785b1879ca76cf080104bc831e415423d678b7085e025acf0c010b64859c43ce21f49053b4c59e157a1787062382fec1c0e1fe70be385bf464cf16b90fbc4899e19721f789e33c330c2df92c67855e8391c1a8e0b4705fd8301c1a0e0a97060b8215c704d27a78400834d4166a0ce5070a835bc13aa0e090b32837a413421f3898d3c28f41b5121a7859a87c544f152ea78b6487f9c102e0c1705fd87fec180e0c8704638351c684e0da90f4487fa2614f08f917fe838127e4f0ce7060382f1a6e4f0ad3067949c9e186217409d93c7f9c468e0bfb0f4582a5c19652d27842b8341c168d25279a13836a2724f09c7110385f1a624f168717838301c2d723dfc9b13c2af43d6617131b85822cc157209971ac087de2684f22bd0ba885ac2704f16fd17828821a604f0bdb16e3822f27f8f1e7305ee82b743e5127c7846c87c12778f0bfb0b734af1e10c6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46918fb482a7485215a91869a8316495230c5507125ca462fb6083b169f8a6fa8523750106bf9b4441b160b35055e967843ebe168906e99b044a6221749067a831d47d6e0e4704a38351c17f61ffb060382a5c134e0c170f99832cc11ca0d033988c2d0c2df95311860082dc4104279110f9099442da230ac905ed9c044aa2309e90f9e594461316169b25085e44618020abd0ba0901841bf617fb05038e62c17f61ffb07038259c134e0ca70be282bb448aa1f6505a18c552942308010f4685e04169a0b0d3e08c366c776e0e1cb608c2af42f0e5fa115f382fec1a060ae70b7387f9c8bc216fcb808d47841a695011856482af4ba020d7f323087b0cdcc22ed706f782a74c1c21ec92b70833fcb3c21f5f0b448374c11922be70bc38340c17f616fd057385b9c8bc3098d04f687c72b3c30d3504ea968841b1651e18bd585c6c3e760dbb04bc85ed418260df90bd155b8617ba1f3d05ed85f6c3fb6083b061d8362c2f16084b06258392c13160dab042d8356c1c3608bb043587eec15361f4d3f608304c5a7e17a2b070d45848ec23bc104958362c13360bdb06dd9c9043e794761840087d7448f608bd040982f6c2fb61fdb1b5f87d8c1b16178b04258262c1a3616db043587f54143a1e790b78834e42f015161ae509d1843eba3bc0bf30c34d413aa0c64b730c30042d921fe7060b8285c17f60c07068385e1c1a8e090706648232411120a892e30df6841b516c618b8482cc43fd17461845e97d04f9016461bc1094e8419fd78618f75827ac1b16178b049585f6c5afa3bc0a030c3004492a16c8afd0c2af42f0e0a4705fd8341c3fce0b9706cb8bc141966205504e985bf2a743398b30e0976843ebd7da185f885d02bb430ac9069a82a74f1425ca11de087d7448f65f41045e93a0417b617db0f6a8362c2f16166b055d826ac16d616db045d82be411c60a1d040987f8c3de216f10bd48288c593217a2ae50c24ac1a560d8b0bc582f6c13b61fdd0f9e5e28615920d35059a87da413aa5a2106c585eac2e360bdb06dd85ed43e7a0ae9063285fac15da084b0f5d98484ea420def04e28ea04ca423a470bcf831543e3d7521851c8288c3cf165218b648321c2d0e0bfb06038391c108e3efd06d458486166a08e305628204c46523a8105118321c1bde0bfb0ff3889dab443080105648262c1bd6169b063282ba41a121f3d0bc087a343fb60b0d042582e6c12997821840082b24e5821ec905ee82a743e7a0bdb0bed87f6c18760d8b0bc58212c1c96098b06d5837ac10b60d5b070d821ac17360a9b0fa69fb04c3821f5f06328219411d20d090fd685e043ec60b0d0f9c8288c2e9961c18b448374c57297ec1840082b241a6a09d50b7487d7c175a29370546837bc2f020a231b9b5cb0696820abd054e822f417b617db06c585e2c125616db1de08287416e21ef1066485e7c148e5041192b5830618a616fca060c2bd415aa0cf2afa0c2b24117a0bdb0bed8362c2f16092b0b6d8ef043f520a1ca5a0c34d4166a1f5d1de0824ac1a560d8b0bc587bac2e36099b05ed87cec1b760beb1cc5901043e3e0a9d0f9e9c90414460def04e288ca43ef20c39312085cd418aa08650bcf89bf43ebd7241840987ab416996241860082cd4138a23291baa87de410b20e250bcf85b6457e5784185b89ba02b08308010658822c43da2357ca820c314c10a65580a020c34d4166a1ef90bd18304c118a6b810b9a8288c1bde232910ef5ae061a6a17b50b6a8288c153a0def0f9e827748b020a8916fd5d6062f8a1764aac0c8d1c1a0e4280a2c0c2cd411921787042382fec180e0b97118f85e9c5e0a0ad5057a5ba06124a179ea740c2b248d025b0113bf8ef028d030d350bda85c6c15360d8b072587b6c18764300a140c92dc2df97c81869a830eca1020e4b054d85ed2a9030e391abf592063db60ddb06c58312c2f560dbb04dd99c02a1030bdb0fed820ec1b16084b062582aec10d61fbb3380c79e410260a85047156c0612560d2b06c585e2c17b609db2180c7f742e797d01ad008d72aba030b5d054e954029a0308070ba05d40616ba550187068b9dc117945018fb08f59af2030ac9069a9a80416ba173d05ed85f6c18760d8b0bc58392c1256085b04ad82a6c778208cd3a005680665e22ed6b500c87fc15920d3506958316c12b63bc1046683374880274018bda831a41c1a0c2ca200ca7fc2e357801840087f043eb168018400834ac1656172b0bc58212c189616bb0fc58596c11c608cd071c85e043f8209c1169b83374185939ff8bc582e2a53ff0d8b18ffc7b6c3fb921ff8bc58276c3fb92eff86a38301c100e0c171bf38cbfe5dae2c46917fc200415820b58967fc5b24199217870fc382fec3ff60e470fa3836a42ea2176893bfc7ea466fd3b7f8b448374c4bad337f854e8dedc11793d7f869a838644afd357f969b85e024aff2977139f8dafc7cfe3d3e90bfc99dc1b513e7f840082b241a6a0d9d045e881fc2cd217b50b8d8226c1b16084b04c5828ac574a2cc2903fc20047782092b05958362c1096099b06dd87e2c10261ead072682d34161a3bde94dfc5e2c189608bb0fdd85e8c182536bf869a82f6c2fb6083b061d8362c2f160c4b0725824ac11761fbb054d8ef04182617b50f2a85e8a4e7f0bdd1e9f82f6c1b16098b191f4f4fe3d3a1f3c969fc34d43fb6083b061d8212c18960e4b043587eec153609790609837e42f69323f8400836743e7a1fdb0425828ac574a2402941fc205c182e1ffb060382c9c104e16f90fc24ef7e2ec2178095efc266c17b60e4d0be6822f25bbf0c2505aa4d77e1b42178092efc5e2c185539df8b538d00c2e9131df986a8200243bf1f791ff3830e410ca1f5e936fcc26c59593adf86c5824aa55bf0c01060885f844b153cdf848685e0259bf0cc9046487fc471bf0a890ba04a37e2cf60d52986fcdd1c197920df860885f842e812f5f85ae8dd7e1c1a0c1c93afc31942ded3b5f8724822f466bf28d5051548d7e10020ac9069a82cd4197a261f0f6483724179217c9066e8847c1932) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c9069a82cd41a820b410b38879c412e20d7105478363cd05208bd0f9e827748a526f2905ce829dc17ca0af72ee485d54f39208f6bf94c5d3410060c12b794c34d4166a0b9d049982ccc14ee1ee505f285f943dee0af70bbb8bb5c3fce081705fd87fec154e09a704d287ed42ec94529869a908a43dca17e50f7b85ddc166a09c5059a8d90c62860d8b0587836ec1ba608130b8e8598c13ce0835065c834c4180e17270522508a6166a0a77044c85d242f0e0bfb0b7399522c8530abd192b9e0a610a60c5321405a0a6197a0bdb0fed820ec1b16084b0625828ec2ef60b9b0fdd8304c10266bc9055196f26f0920a7cb5e4c32f42d661e730f3190e241006174cbee4c5decc7e15dc9864e93b2411ee2dfd05ce829dc117a79c9865e8d90c2eba0d8b04cd836ec182608130f5190e24dd930b8305a653b26166a1ec5236482e7414ed46c9a26490b22f5930a2b23a456b2610560a2b2564c362ce593084b0fed8d90ac5932007059a50b26a6923643045e8362c1056099b06a487fb42e9944c9869a87b9417ca17e50f7b82bdc2eee08d90b5285a9c3ff60dc7065c85de2ee9316b304d99a022ce931ec10bc051d26159224031e0156d2611e21f28b5a4c5bf49693085311a35cd26b9421f28a9a4c2f6c3fb6083b3ea4c362c10960c4b051d82e6c3f763810b2a4c22f43e7a175d0fae8277461060d8b058e8266c111a0b4cbf24c2a0c78cd5e498b59822f464061f3cbb24c36ec3f76247b06c58312c2eba1f5d041d8c90ae4930bfb0553549263db209b90b7e5092610020ac906dd821ec1b160e4b04c5824ac52f9444990e082d32f0930cbd0b598304c10261e6305c1879cc169a1ef305cd8a35411794f8984708ac8aef130cbd0b598304c10263e7b04d190e243cc60b830f399294457bd4389865e85acc14fa52d1051d8342c4135558985ed87cf2cb133f970b52516262d4609a31ea65662610020cbd06dd85eec1b16084b04c5828ec10d60b9b29f8879e4f6120a7d0b9c8310c2f02090d15a052a262d920b3506098204c194616630698821144f620b2705fd87fec2f0e0c2704a3824141b52167514b2542264eae0c12b044c920c595940899241829f2fe1316b30f3985e8c2ef60d8b0f9d55c2617a608e4b384c2fec522d4709b4d8824aaf6130dbb0bdd8362c1096098b043582e6cf4114309865e85eac1b766d098f3c85e0c10257509865e8b2b458b6092b0bc19f9c2b2134a510f395a42610020cbd06dd85eec1b16084b04c5821ac17363b670f3c8310c2e7273f115a05e82676ce4a090f3c5a82619aa0da8a504c2004197a0d590701880d42f017c098b6482cd41c62093506d48335415e964098bed8a6fc107578098bc5822ec2f4568098564834d42d661ef306f98304c3f762bfb06258326c107655110bda59fc6dea20ac8a3f8c32b4f7e32747054356fc62e9a0b4d0bd09cfc63f821780a9f8d1404100163f18564834d42d661e7318418342c2e16166914228204a8be327fd0b709a7c2b3e31fc10ba65a7c610020bdb13fe8362c83e161f196be87ca283e31f61142a5fbc6a5e20bfb0b6387f1c1a4e0bb9059a82af43d666db1072282314114616f8a978c2cd4190e1787061382e9c122e0a97056297dc2a9e30aed0468826c289e308bd0f9e85d743eba308306c585eac4f221e79069c89642bee30c010b6482cd4157a7db10ffd85fec128e08170bcb85d047d6e1f412bd89a9c4dce216fd178287bf415ea5a712938595c618223468a2b8c266c17360d8b04258e30c3fb608bca8b8c34d41bca16e5064f5f9c61b1617ab0f3c5b9c6157a1eb30f7185c4c3e26097d0691822cab4e30cd514f25a9c6180208c9041085d22a4e30d350f8f87ddc1c3e0c1f0bf78247c3cde39950b7282a74144677b10f3c85eac10d60a6b06c58212c1c960a3b0bdd87e6c702177b184b08c442af630c01055e87acc164608a304bf85c7c76ba0cd10664830841a097db18f6382c9ceb616db18b638349ceb630bb90522556c6197a0c030551825e48aa269b186c585eaa93630801065e85acc3de656b1054c821bc12f21e73252885eaaad630cbd0b5998cc43cf217ab0fd5821ac1b16178b04258262c1296092b0b3582aec2ef60b6b045d87f6c3ce61ebd05de82004159257310bc09bcc4778209e92ba85bcc619ba6231052c85e8aae630ac91c1182b241a6a0bd50b74833a411c60a8d0fd058cc610020ac9069a832f42d66178305429b0c412f217ab0fd58362c2f16092b06d5859ac10b60d5b055d85dec16d608bb0471879cc3d7a62311de08275413d216e9045c85e848ba1623185648337414d245910bd15b0c615920cbd060192f44806238230400824ac16560d8b042587cec3f165bd0a018c20041a6a09d5045c836ac17560d8b0bc587cec17165bd18bc0829645d514bd1840082b242f4209a134e8827a4b3a20d8b042d8356c157608e322e8c2eb4139a1f4cace8c2f6caea169d185648cb5c1636178b06958e08a83a308010495834ac16560d8b0bc58212c10561fcb058d87e2c65ae178105e09b342a5a30cbd187685aca85a3094919af87cf2b9a32f9704235b346189217a505845d34618022ac106d88321c2d0e0bfb06038391c108e50d184648a05419121740bfa8db044672d5f519c1182b22dea309e90fee53d4610260d0b2ba8c2a743e796751865e85acceca25351071787abc1b7a5a50a9a8c32f44ffa36613728915441b1617ab06dd825e418060c12a2a8c32f42d660a3b0bbd879cc462e3377044d8300c1096086b04bc5b946197a26a938085d946197a16b3066f82afc137a5a518f399c04494a30d8b0bbd5c9461a6a0cbd0b5987ef410fa0a1307098244c1a260b130539859cc3f6e0d3f043f82ffc3ffe1ebd05de836cc3f660cff23489d6447782092b06958362c2f1617ab050d85c6c3cb60dbb30c8825e43cf208130bda9a004e0217591af4894204c9026690a2c8c25e417f2086b057c8212c190a17bb0409586462d761fab05dd99c02bd23790138089ca441b161edb3348c7f74438d) (ReplayFast.packedGroup 6 0x5285915e953c2c50b0e470bb3836a412620c3d0b365321650f25404ba42c32f43d3a1f5d04788f5f417b617db06c585e2c3eb616db063d87bb48cf20c1d050185e4aee0b1eed06c587d6ace0b0dd31cc59b414724e0c01059a82af4138a37552182c7de413721eb91f055b416764e0b34a682c5b243ef209c705fd914161c8e1ea710bf56416166a0ac50bc2524162d661e730bbd823ec1b16084b06dd824ec47aa43090609956c4a5a14605855e8314cd6915a0585cd85d32d40b09c70be382fec1c0e0b9704cb8bc142e655c058b59822f43e7a0add1101550162d660d0b0fee510161a6a1ee505f28327ad00b080104a4835243d426748b002dd76414466ff8bffcc33b411615ff9af0c9c662dff34a792a5c53fe63de63082bbfcdb3a461bd57f98f57958e2cff308010564834d4197a6d79054c85a643d320e2f06808220481f20bdb0bed87f6c10760d8b0bc58212c189617cb0495837ac2d360a7b0bbd87bec3e960b6b051582e6c139608b1065892be43d9208f1104f52be615920d350b5987ca44ede1ee90b748274411d21f53216887a34156a094d07068254499d217f90f398278c3e1540f9856485acc3e7a3d7d1b218c50c1b1616cb045887ba43e520d2b2e5085e2c1a16170b066587dac3d0a1fd0b6bcc2b242d664c390614831cc61be22a3051d838ec16760d8b0bc58392c2d960bdb04ed8292c3e7a33b70fee96104f4f146798fae881daf4f309ad1813569e62dfa09b90bbc529e6166a5c790537834fc3ffe4f3906f7571e6166a44790bab87f5c136e4f39066b511e6166a5079064c824bc2f5e4f3904e7541e61a6a08ed0fe18370c1b3a563929dc879dc1bee0c8f05bb96ba419ca0be529ac9786419ed53b9869a82cd48d7261b9064a834bc19be0c3f186f94d643e2a0a3b2f0c8362c153e171b05f288c5ac3730801065e99ae43dea09f504a69dae613364ac905cd59ae6b57230dea35cc2dbca9b25ab9851d824ec93d20d8b042582f6c165608fb045e82b242d663d7d1f01552e6166a60b90bb7827bc3f1e0dcf044a8ab7ae17309110727542e612220d4eb05cc2cd41222178f05678253c9e7353590f8a8e62aae730b350b8a92ce43cee0df706478ab5a96734339064c824bc2f5e2ad6a19cc34d4ac727a39064a834bc19be0c3f1bf38c37c100e0a3b06039786454ca0d8b0fcb82a7c2e362f05118b82b94702e085eab1cc2afc6cc22ad5186f5e8e694721f2f0fe1930e2947337e706fd82fec152e1fc3261c85b7c1b7e278aa61cc2b24454630df051d838ec12760b3b18be8362c2f16084b072585b2c17b61f3b06dd8276c16560a4b065888b1cd7b21ee92ba85af66159216b30f94829a43f22173d3cd487f743fc609b30bd15d7661a6a0c19050c83864144662d938ec927666dae16ceb8ecc2b249db20b6f0b778335c16ee34832a6c53b66cdb246d90488831dacdb3091104ab51b66f9b2093b042582cac12220e4f04678b2b2c5b309cf048882e3af9b30801186f82c041902386106a7553663ede30deb26cc2af43d660cfd057e8284c2e261f13044985edc3d1e0d8f0637824fc3f7e0dff2dcc98d6414460bef045982a5c17f60dfb29accac7c18016359aa2c823b4b8b21ecf2b2c834d41b3a795905f785f9485917959869a90b2417ca1f9f045985a5c3ff616a7312c8227c5bfa08bd3b2cc5d74b0d156598600834d42e8a0bef0ff0828442e82391706fd549661a6254f0b12cc2cd42eaa08d90f525716611660a97262cc2fec1bf67198aa2cc34d4197a0e1906da82ed4595a1ecf049582cac12220d8b042582fbc2f560dbb049d823b4ea12097911be8304ab7330ce529cc5ae6612922cc3057487ca2a7330d35059a822541c2a1f150f678237c17de0e190ba2823b44ffa0a2311218367489e17199906f83002a3330b35338c82af2833331a706795fa6618020b35055e92a64ec322f050f4582e5c468e0bfb04e3917a295330c01055e82a5cdbd20996a14cc34c43d617c99859a82af419ea1f751f5b8391c1a8e0bfb06038271c152e0c17047c87de419667e4905595fc66166a0abd0bb782b5c13de096f338cd746419ea3eb707238351c168e0bfb06038341c152e0c1731f457466e8322f0523f494064157a1787054b97fa415660d4705a38314c10a60c0706838305c85015e1984038ea548fd14e19978298862ec330ab325a494862cc3309070ba05186611920cc9044482a2480c14a198f458214c15655219a1f482af2c4331eb3065982acc15a6085306795306615a233f2ba0cc2e5c3f2e085705fd8301c1a0e1787040382d1cbfd1501985fd8391c3fce59e92ff4c30042d9208c9066487fc42fe22702a3f4c2af41bf6090705fd8341c152e0a1731f4de0a4156543e9865982acc3da660c0b6f4c2fec1c0e1fe70be3917a2cbd32cdf0600517a611f231650fbc567a6148e0d073214527a61476093b06c58212c17b60b2b18bd57ba6182a17b4b774c2004197a0a990f4c83404455146e9988882abaf5d317a906a456ba610020ac9065e826041b021fb10438829f41c926ce99b4d828ea99d30da31eab5d3a6b1d20db105d8838c418622454ac74c321c2d0e0bfb0603837ec3fce0bc7113b5fda6588e3a47115e8ea029ed30a3b049d8362c10960bdb181396da611f65e48b5b4c2b44690d4b6990b48bb5ae6d33267136354da6166a1eb304e382f1c17f60c0705cb85e9c5e0a40c0b2b4c32f42d660c13040987bcc154616f3045e829f43fb60d830425991a2dcd316b304d98268c7af60c12b334c32f42d7a1ffd046987f4ad4d30cbd0b59828ec2ef65e491ba6879cc3fb6640905058212c3ffa646986bd87f4a88d30dbb10a187eeab0d30cbd0b5994d243e7a67a91b21581a6197a16b321d485d743eba53490f9e8c20ccf530d8b04cd836ec2e9a0b4d04098343417060d0b296850ea6117a247b05ed87f6c10260d8b0425828ec17363010bcd4c2b242d660d0b0f7487f72e3530d8b04cd836ec169a174d040982e0c1a1a4388bb54c32f410061ffd040e51aa61802))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7db58bd5821ac1b16084b0bbd87f6c2f765c0504095e6d6197a1fdb041d8212c18960b9b0fdd9fca2836b0cbd21c4829f4102631e5051d5dad61b160d0b140859ad6197a16b30fde821f414260e1304898344c16260a730b3987edc2d1e098f0537834fc10fe0bff0fff87af4177a0db30fd99b794f8aa7755219a832748e6a673505ce9a8542d9d6735ad9a834d28e6b0d35359a96cd62fca6334b59ad4cd4173a6fd50b6754cd6e92a633585ce85b3a866b51d5269a83394ffaa2656a69ac2b241a6a49d50bf2837942dca16cf0bcf87d7cb46a1f290495834ac1b16178b04cd82f6c1b7609db054e87cf4e4821fdcad1ac2cd4175208990b6487acc2d120dd30fae82a74117a17db0bc585b6c143a0b711dbf85d2410a6178705fd8391c172e4199140b5ff56dfaa0d9d350a5bf5610020ac9069a87ca412560b2b2ff28362c10967011041585eac1436171b06dd87e2c4e8209790f3c85ed45a6e0b550bc0830941b420c48a4eac2a74ea0260e0a8eac2b243ed21ec9054e834d4deaa7f550bf2837942dca16cf0bcf87d7c157a0dd30b448bd0cd1aa6e61230c85e1c57ce0bfb062982b9c2dce16fd04f68350c3e3968d5b8cc85f841bf6406105fd85e1c2e917f55ba4a9fe542d9d6f5586729d2544cad775584b082a74bd2a6b5505ce837842d9d6b55869a82cd41bc216cf132b94fc41316415506c5837942dca0bdb0bcf87d7c3e7a0bdd067f8374c2d12089930aadb0448c314155856482cd413160b8b06c585e2c17b60beb0f9e82f7415d20cff3f3087d7c1ba616893fa850956d82208c8be2ac34d4153a6855067285f941bca16cf0bcf82e74bff25be4b42adf2542d9e7e9523ca8995c173a7f95a7ca8212c3f164994a7cac7f6c3e7a0bdd392899f928f2b265705ce956541b161eeb04cd82f6c3e760dbb045e87cf4182663e539209c942ab2b0ac904c5824ac3e52741504259265610d60b9b28cac25e43cf25bf104005fa5612c26e94af4adeb94a7e16e9585ce8995ca332179f2d4a91a561b16098b29f856a563dd60bdb0f9d836ecb52208bd17548304af92b0ac92c8a87b241bc27495840082b241a6a4045328a8362c13160abb318a8212c1236089b0fed85eec2f6a1f3d040982f7415d208e304a4838ac18960c6b04bc952043cf163158400828ac10d60d4904a4825e43cf20bc11aef594561592082b05ed8bbf2b22b0d3506f09a8547782092b2ff28362c105617ab050d85c6c1b76701106a4825e42f6a274116ef5a85610027415042587e2c1456086b06a4825243cf217711aef5d05615920d35044d87f6c2f7608bd04098304c2cd249b10bda58056124a0d4912ef827aabfcb092b06c585eac12f241d10f3c59f96166a16cf044c94042b7cb0d350bf2837942d9e51990bcf58f962d9e51990bcf96a445d516de5859a837bcbf4a16cf0b8a92764153a41e4acf2d87947d6e49e586a38301c182e2ed6b0f2db9845dad41e5af3292594166a0b9d28cc85e7c138a60e4b372c5e1c7cd242e4bd72c2b2413161f8b06c58212c17b60b2b30f850b96157a178706238291c64ae0bfb07038341c172e17c706cb8bc1411f21f793f24832cac1cb0d351194823e43ef20859061c94d94c38263650faf87bac15ca09d506c5837ac10c95365bc3098d961a6a6e6130e08e62c3ebe4685057292a443e3d656584e291596b1d23110bcb2c300462ca0abcb4b2c7ab41c99496585ce9f262e2cb245528b2cc44415da47f0a0b2c20042d421e8caf32c2cd45dae0923071187f9c182e0a1705fd8301c1a0e0c870bc38331c138e0d4704838fadc138a5464a632d434418017465a7c482002a8cb0c010b6482e74bfd20cc904648972471ae09210b84831844a4e0838afd2c34d4ef8a0ce50f7282f943ebe179f0f4e9369412c26da50564919e43e520b2b042587e2cdf096da586e9972929b4b16c9059a87accaa4a1f6906e997294138a535906fd8201c120e0bfb06038341c174e0a9706a387e5c142e22bd06d48bc145dae1f550b9982bd410a60a3506795f2963fda08bcae52c2cd4138a68a5067f9e294c08a44a5a89282af2f14b2ed729c298112d14b0b3505ee87cf410760c4b0fdd8204c2cc60835065c9ac945dae1fe7141f82fec11b23790b592c2cd47fce4d0505e39a814724e1f550f8c8301c1a6617a7057a5549615927a25233c87ca412560d8b04cd836ec8c495125a9c2978946eaa52490fbc57896138e0bc705fd8301c1c8e1687137d51896e4825ca0bd12c7cf417b60d8b0495919e4778152258b6482cd43d660dfb04038241c17f60c07068382e9c152e0d470fcb8285c1b5222bd17828bb5c186a17332fe2c2bd42da64fc5846a833caef8b467929e255f16196268053ffc51f1617b61fdb06c58212c1316092b3d6454f163d3a0ac934a29b514155a5f4520229071415d20a090f9e82f6c3fb60d8b042585a6c173661c58f4682d32838b08010564834d485a209490f74820ac18560a2b07158362c2f16084b062585dac2d360abb045d8226c3fb617bb0bcd85ed4117a0813060982d342e9a08e30f4685f342f4217a304fc85a12be8b0ac937c285d8413160b8b06c585e2c1056099b05ed87a6c117a1f3d0f4682ba41c9a1fed07245b51619fe0bdd1ebf87cf4808a0bdb06c58262cdf096945840082b243e52092b069582cac1b16178b0425820ac15b60bdb06dd82eac17d60b1b04ed87e2c3e7a08132822833fc7afe1f630fea9111412920a65055087ce2888b0801048485e04557a1f890b6083872a08b0aad2a025811662ee0d7ea022c2b2413d20ce921685be16574a0800a7c2cbb5c44ed77858400825242e9a0ba11e6f5ee161a8e0c0704038305ca6b232fea9c2c7f9c182e438585fd8301c190e0d47137d53616153a08bcbac2c3004166a0d510ba0838d45d4d5985869a85f9418f14985aa028204ae30b0bb11f6090612c30b62850b645061616a21740bf42d14142d915e85859a87c54139d4e85859a8385416bd5685859a8385418bd4685860082af46eaa1f79056c833647cc9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7ca12ec3674cd717c5d8bd58266ca3296c5d852594fc298bb17fb11db8281aa8bb0d27052259176462e5f6d234a85c6ab0bb2ed70ff38205c182e0a17047682fec3ff60c0706838271c174e0c5704d38351c3f2e0907178297674153e439d115e8c192873b0d350fa29a272bb3b0c010b64834d4166a1eb3065c82de410b216d9046c85d043fde0b4515048328c174609df2e4e92a743f6a0a35061a833cc1b5208530b6e8202a953b0b350f5982bd411aa0cf30b699d272b93b0b35063a8374ce93b0d890472552761b16099b34fa51276ba3a22bd0b988c192d13b0d3506ce87b8417ca23170b8d8226c19360d8b04258312c13160a2b04e595f12f63b0b350f599a81410a60cf3051a82bd43e4a0b64be8ec7ff418255d1d860082af41c8e0d4705fd8301c138e0807060b90c1411f1491d855e823e43ef226fd0f6c826e45dd15e1d859a9be14e8ca3ed70727558761a6a0b353d7687b94153e085f176b87f9c17f60c27360e9f07611a25c1d8baa89f1ad83b0b35065c820d4507d541d869a82cd4197a1ef9046885e8c3dfa1ffd060198fb410be1ee505728393c153e1755046c87c14184e0a2705fd87fec1bf60dc71bf3823e2c7db0b35055e82e94c3da0e4f3d7682a7c2eaa08d90f828309c144e0bfb0ffd87f9c1b8e5a78b0f6c5e245dfe0c151f5b82c9413e2095106589c2e4793146ed84e38ff9af5db0d3505f282bc4462e0d4911fe8226ac5db16b332b49a9a43ce616a30f31906d2e9db0bdb041d8362c18961fbb04099a9a4182548ed865e94d243e7a71a91841503b6d7320ac8bfb6c5ee4bedb0a9d31165bdb6166a4b6d0bc387e1c17f61ffb0f9390ab42d4e3c16a5b6c2cd42e920cc9044482a24e3320c1123d6837ec140e1f5505fd8381c154e0ca7160b5a5b62d920b350b448374cb8da16e70f738379c17f61ffb068385e1c152e09470bcb8369c2e922f050bf887ccc1b5208a5061a94ed2b8db1689196a5b1b6a45a0c44a636c258c191a0dacaa36c32f4157a0ca3055187c1414fa0bd922d65c1b6108e4c64a836c798c1025606d84098e0343cf17fad8bec85c82bf5b0bfb0643826c29f5b0abd0f5985c8c11460c44a3d6c3004710216c8add6c391cc75a0bfb06a88321c176163ad86008391c1a8e0bfb06038321c100e0db1051885d028b5b16830b7e5e6b617e238deacd6c5b24166a0c87054382fec3ff60e4705138d6a41b516ead8698826c29d5b0b350f6285d441c0966ad859a831d47d6e094706a387fec180e09a704539d602855b0b350f59837ec172e692d38cc997a411aa372715f35e2b62f56086b06c58212c1476177b0bdd8dd32815b16c9059a87acc186a0a35170f5dcb618020b3515f39eed411926a71329682fec152e1f33053a823d45e0a62c90fcb82394180e08612680594b618020dfb3f42821842e81692d8b648391c3e4e0da91f5b87f14111239df04d25b8b6184e0a2705fd87fec1c8e0a8729425e8b6197a17a3053e8eaa43e75722d95ec94962a45b2e510643588b610020cbd221682a642d320e2f0f57829e4c85b7db52d86510b6166a57b5301683394112a5fb527e695dd2c05b658d24e682e74bf6a606927e6c34d42d6617b306398393c2fca4e0cade6c30042d920b35040b8305c142e1ffb06038341c118e0d470483836a42e820c3536305e736166a1fb504b282692939b7b8d3f6685e743d7e0dff22465fb36ed9a0adf0fef824fca21976cd8b64834d4166a0abd0f5995dd41bca16e525a6859743cba1eb705d7826fc3dfe17ff06cf82d7c1ba616890b8e85b9c3dce0de705fd87fec1a0e1787054b85fec102e0da73e26833d418ea1f33290c8239418a67310a5a6c3004157a1ee328a682e643f320b2f0fd7859bc16fa08fd0417828bc1ba616890fb287a9cb91a09a6a8a6c5b24166a1eb32e2696634172a1795061b87b7c18be53b50b4487a9c134e0bfb0ffd85e1c2ff608993e26dc66411915c4d855e87acc3dc60cfd0b8987c4c11e6087704be85df43f3e7bb537c691864c9b20d23262c8245adf1b0c4705238381c1a0e0b1706cb9b9c2f71b0d352fda9b634871a598d049f956343d9d438d869a83254ab1a094eb6c6c34d43fbe0ccf2ac6c5f94aee9658d85fb8223c8d525774acc6c30041a6a0abd0f71912343fea0c0d056f87afc177e0d7d0fbe95dd42fca0de50b7282d3c3d3e165f06e985a243e3a16e70f739723617f61ffb048b82a5c2f2e0d23270c5123689ea17893d868d98417b61fdb041d8362c10960c4b051d821ac17361fbb040985d34aa1a0b4cbd86d4434c6e95b0d8b5985eac10d60d8b042587f6c2f7608bd0f9e93fe418254d0d86e985a24e219550d8400832f466220b830bd0829f41c060a78b886da354c2a9510d856485acc2d2a0c290bd9831ccf8194e0d865e88c5c2e36089b064d8362c10960c4b051d9154410d61fbb3684829f2f81b0d35065e96bd42dca085f06e985a24a6921f3d04ee8a05c17f6178735fa836ec2f760d8b042587b6c14760b9b0fee85d34169a0c8d0686829f2d7eb0b35065e8204c182669f504cd8362c3db60a3b0fee8258c14fa1ffd38fa8226416e21748b4fadc904990a3010b8fac32f43eb61edb051d87bb43fba301104b18366c14fa178b040185b6c1c395af5918b89ff42e360c9b045e87cf41b160c4b05ae87b6c3f7667510fee993d612c60812a27ac34d4bf6a6f75072785f94462e171b044d8362c1096098b318a5bdd61a6a57750bf298dd2aeeb27fd045e9add43e797b75865e9e6d4b7916b758b599dd24920a76b5184158dd68752175d05ae9c5d43e7a308306c58266c1b7608132f24823ec1096093b18085c5d610020d35065e85acc17b617db0fed820ec4ffa39bd06c585e2c10960c4b06f285b94c8120dab0fad85dec179616db043587eec2d7a1eed0f398204c182617630ffe8300c10060a79070e822e414020df0afdac34d4119e36610bf289ff2af6b0ac905e485f24e7697bb5859a833d47d6e373b0f995ced63eba43a8a9dac374c2d121764a1dad642417b5) (ReplayFast.packedGroup 6 0x1ee50fe79bd8e185e4f63b33182cd2eec70d35059a85acc581668630f398302cf4c65e853731834d4166a16b320b182f3c168a2741040990c8c161608650bda830bc18aa0835065c9260c3f9d4163869a82cd494c66e6385f287b943f9e0c2f3331c20d419724982bd31c34d41a8a176304095298ef70a22bd2e318cd5c12c2693d34415718e166a09c705e394da417f60c07053a82e5c2f4e6f42b431c5acc1366532305e798a8cbd0a0d35059a8354cf34673a304da82f9418266e690fe78328cf83a08aeb9d1c2cd42d667ea306099b9a4194616f304f9822bc1c4a08d12e0e87f3af3470c27051382fec3ff60dfb0ff38371ca6b24684bf51c34d4166a08b50432830bc106a0cb906e99260c4b6e4c5d05fd94d64138e3356b151c34d4102a652306195728ef70a22bcb651c7b0c58160d350b599148c115e5e85176b8388c3fce0c17050b82fec180e0d0706438271c1a8e0907278192c8c155e0bcf05a294c8c6ecd4b23915e94d64a2855323869a82d1499d14323869a85acc13660a0b040985f8c168a17a2b291d848c2d654523976b8285c1a0e090729ac82d7482467022b091c2a4c3ce54123869a85acc90460b633681879cc18260b45045a85ad4136a0bcf05f982a4cbd0a0d53176b8388c12467b85043287f9c457a0c2f05fd832e4138e68239bec82de290471e8d20115c08e1a6a081305a29ff0a80470e0d07265ff0e166a1f1507118248cbd8577c38564832f42d66098b05c587e2c1b16178b04258266c17b61f3b06dd87a6c165608fb045e87cf42fc61ef30f3985f741bba1f29066e85e8c2d7a08033f61d05941c995ec3855e832643eae0977049785cbc135e17af063782f3c2dfa765d3dc287f9c182e0a17115e82fec180e0d0704e382e9c3f2e090717829450c115e30bb37a18362c17b608bd26a187cf2de8716c9059a85acc3d66092b06f585dec3ce60c0b067982b5415ea0e35041a836a4185e0ba913b75350e2d9209dd2e218362c17b63ae70557834c49cba41030b585450e180208d11a43830c42e8239e91cfc82de2ec870801065e87bd413ea0e4cbd21c34d4d1060ce504da82ad42fca0be50f729be0cd8855c43846e8a2ead887173132215310e731667053f4c91012c88744691b218cedc7afa081306c585d2c1ad6099b1813989f4ddd266b8b7c1c7f6c1076084b062582e6c3f7608130f61989f4166a66b9064c87d5c12ee092f0b97826bc2f5e0c6f04e7830bc3f9e0835065c8331493070b35394194d641bf6080705fd8301c138e0ba706a387e5c2ef222bd178282bd43eaa0ca529125ca0e166a1eb3248e97474138e0bc7115e82fec180e1ea705cb85e9c5e0a5fc53d8e5a20efaba5602a441c2d74185a082d05d18314281070af106c5820ac1a916f0390f09cd729e070a1729c28341c120e5358a381d780caa0649e8ad81c5acc17b61fdb06c58212c2ef60d7b0f398382c10656d038b598eb9c134643b4aa81c34d42e8a5e0313fe828ec12760d8b0425820ac165640eca081dd6141b517e039b70820cabc070d350bdc85d1447aa5f6cab01c20049ffa092b069582cac1b16178b0425820ac13360bdb0f4d87e2c1a920949313e822f4e00666b93c01c5d34169a17c105d085e02e0070801065e822042f7a31430f4687fb412994ffd8400832f4edba627d293e832643eae09770b97822042f7a69fd36fe937f2fbfb0d350ba290d72dbfb5ac91601537f615921f29328a82ba41b1609493964828aad3fb1f3d216882f6c3fb60c0906c58212c11960deb0b4d8216c1ab60a2b06a49f9f43d860a2304e797a14a9fa5359047889dbcb1fa0c2f0f5382fec8dd954fd8bfd87fec134e08f12c7ec2cd44ede0c2f06e9820d4197208e4a07ec2b24b6fa5b49059a83824185e0dd3041a832e4568e3fe6adbec2b242d920b3504e294d641bf6080705fd8301c174e0d470fcb88af45e0a0af1047887f3c3e52276f0fb4830bc1b521f553c9e5f9f61a6a174d05a68204c2fc60d450fa287a3494fa1fad0b6687d3294fb0ac9047482f42a4fb6c7d36de589f610020cbd0f7a827d412996c7d869a832f42d6666b90ba68204c2fc60b45040191f14117a40ed0be687bccf0120c2aafdec2d342fc677850bd15def6197a16b332de821f41c260d1305de87eccbb7a593d047187cf47aca0abaaeded36f4db7b47c50f9e536f615920bdd2aded19e43e5165bd8400832f48fba0a990b4c826642f5e0c6f044085ef4d27a1ec305118378c13c609cf2f429ee14a6b20dfb040382fec180e09c7061382e9c3f2e2f0537ae87f3c8e7a0b63345e8c51c3e7a369b20765a2f615920d350bed830ec616e178b07258595413d60a9b0bda82894808a5b48a39ec2cd42d661eb32c9e87cf417b60d8b06f582aec11c60c0b05858282c19e60865056a830bcf27b0835057a564f6ebba16b2b49ec5acc169a413d068587ab4abb9413d8f9e90b4417b61fdb06048362c10960deb0b4d85dec10d6167904e794d642ff608070ffd8301c118e09a706a387e5c3d1a16c9059a85acc3d660b630f3982bcc19e6093533ee836a41752276f06178285419725708b3eec38c47bd147dd865e99ae42e9a0b4d31ee82e0c3d5a69dcb1eec32f42d66174d05a682e0cd3ba75dd86859577611c60abb06c5820ac17b640ecb4eec2004197a1f3d24f490b4417b60a7d05d08362c2e1a2854bb6ec2e6c2f36084b062587f6c1c56595cb56ec3004b1d22c4719ab8271c1b8e0bc705fd87fec180e0dfb0b8387d1c19ce7f5d0ba0830c4157216b11a138eba4180a27b0bfaec3364cae15f5d86c599452debb16c9059a85d5411b20af50bbc838d4130a4ead06d452d76a7e2635cb9aec2cd4158a6eacb1aec23b486bb0a233fb65f5761b7617bb0fdd8362c10960c4b0495828ac1076595da07687cf2d2bb6f85207652576144653f124ca545763ef27965047c505761bf64385040357976f2ca1f78b72edd194fff14e5d86988d09aecbb0c871d239997617f61fe7176b5e97610020b59117f967c294bb0cbd055f8d98455aa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b30f398302c9056719906fd82fec110a0c8705e8949647b9e0d0ea415c30043d6646193a0c85e1c3f0e0847067982fec3ff60c070631837ec1c8e0a270b4387c14690e0dd9139358f2e166a744b063b9b12c1c1e4e4b05bb89974112a0b35065e9ed2c2fb6083b2ae994d242f160c4b06878258413d61fbb06098204c113208d105768c44482ba0ca30b3196eb4190e0a870b4382fec3ff60c0706988349c172e0ac705138211c3d2e74d117828332411925fe93719833dca2e20ab3188b8324cc8120c0306925ed2e166a16b3045e87cf42eba6a4b06c5837ac2ef62cb70f398343c1c16170b044c94964190e168705fd8301c1bf60e4704239c664cbd24c6528b889d7a9c970b350b6285c5412227f72a325cbb5c434d7a4b8b7b834c4e9a16a4b865e82b6c3e760dbb060985e8c3ffa0803070e5b12e16ba54f3045e5d12e166a6d8b04b08378416ee365d0f8a9d974b9464e8b065e85acc1c1e311106879574c117a1f3d0bae837743ce6177b06c58266c1b760c1304099fc243d5a080307265b62e1492082b0515838ac1b16084b0625828ec2f76179b19305c62eb8164a0b3f859aa2c6416365d31059da2a9d1754f319db5da2e3d9e084f054e93acce3e6096121855aa2e1a6a0b35070c8b2b458b61ecf04278d97412560b2b0f958362c10960e4b04cd836ec12760cfb3af98304ccbe61f1521855fc2e1a6a6b0b070c836d4595a1f8f059582a74f617084b2d85c7e2c92b96b0b854e9c7cc8d661f8f1d819be128617765d2e51834d4bc160e19165685d3c12560b2b0f958c4441b16084b072587d3cc2170dbb049d833ec4d855e0b854e9c7cc94660bdb2ae98362c13166f850fa78c4442e9d4a0b869a82b3c1c32620b86ce9082e76066f8538f95702e166a178934f982064595a2c5b049582cac3e56166306c58212c1c96099b06dd824ec19f60c1313618328c112a65f320e98d974ebe653f331f9969cc2e3d53f3bc398227ac7e77673048f8387c62225385176b963a2ebe70961054e8c042cbe70cbd22c485acaf3e71787332e99b92d3e741f324f9c2584e3e70a9d275994d24946541f3859a9d5cc2e3e089f25e982a749d661715070f928ccaba6091f1b2e82264465253852179d05749f097cf3859a87acc3e0a0af506318b41aa9e70cbd0b5982f6c10760d8b0625828ec2ef61fbb06099162410257f73b5b98bbfc7d6d6f73845e891ec17b60c1304098362c1476177b31765adce5dfe4b73b0f299b9411920cc9060085b2411120a891cc597182eae70b35054e91acc9d664a33041d9574c18961fbb06098204c1946166328d985c546cba7673859a8226446525a733c3990ecab4e70b35055e87acc1146097f047f8234462220d3106439b8b417f60b05069387ed49f597873859a82af43d6617130f8982dfc15fe36270468834c4a4b26e2d064385a1c17f60c07069387a5c3e660a7506ba829141af21f04a1d9cbbfcecba69b3053f8cd5c1a620e2304919f40471ae0ab919ec5a6ce690e0c312d008cd5aa3670b353d5982fbc11321ec5044a95aca9d670b5d123d9de22ad670cef046896aca8d6717b939e95eacee7a609eead59c30041a6a0abd39e982a7494660bdb0bed87f6c107655d306c585e2c10960c4b0577828ec135609eb05cd87eec15da311120ae96eb418260813064382a1c2d0e0ca30b3182fec3ff60c07069382e5c158e0a27042387a5c1a622f0504648332498ca5fe906b7825bc15ca6e3305599c14c10aa1f05049082a0c3fb16e33859a82af4b7a61f052cd687ed42e120a4505a19fbc294670cbd0f9e822f42eba1f5d24768c20c1b16099b0f9d836ec182608130bd1979242d7a08030fbd839342f161ead0f4d90592bfa70c010b6482ec455820c870ba082fec17e22bb6ade9c3004e3a60abca5e9c79bce7a75f6d054e92d7413161f8b3be18362c10960bdb2db45574e17b6083b06c58312c1476177b0fdd89b0ae3a71703049087f62c3a71ec330025074e1a6a0819060c828643d6a0db51656824ac1a560b2b0f958362c2f16084b072587aac2f561eeb04cd82f6c1b7609db0fc5824ec19f64e530f618204c182626c31ba68328cf6a609613cc9833bc15de1e6f057682344de067198bda9dad4c8b260ceeb5a9d164c18020b35055e82bbc3cde0aed046882254153a735d054385a1c3ff60c0706338359c108e0cc92f29832b41a420b030f865794e1aba5405059e5394ecca626c311ea95362cca70b352ac982fbc19de0aef04f782bb488a6096138cc9f3641bf6374d05fd879bc190e1ec5292c5114e166a08953f8c9c14ca9b2272cb829c2cd4197a1e6f046887b14a9b20bb104098304c153a0c870b438c04417f60c0705cb8211c3d2e2f05066482acc16e20c930b928300c45fd559391ea8304c8b2753f13cc9c32f412f2750911be5264e111247acb8c9c2f6c2fb60d8b0bc5859ac16d60af9299153a4e3f7638d5120355a4e1b163c18b349cc37c6d2a6f84bd49c2004166a0cbd05c082a642d321e9904cc87d5c18de0d010440836f42f7a6ca33bb19a24c138a4f12b449c34d4166a0ce5050a82454185e1fcf13b782954623d4f13859a85acc3d6643e304d982bcca6460bcf27098378cf486096116238e91c66ae22bd04e382f1c17f60c0705cb85e9c19e62f053e04824d4489634270b5882bd415720a0513d85384e1a6a40e30b989ee14457a5c133d218d02c12c2084d045787d34748e0dad23745704e13c66013047182ab4a02608af0fa699f8c12c2084d1d239ada417595013856688d7ac0271f63055782334b7c608af05769fda412c267e386a482524181240fcadf1c2b2411ba39d5041683144149a7ae8a1f1c5acc3ce60c0b3071834d4e3c60b4506f182f3cf4867b8504b088af4a1c571e3ba7182f3c95c67a430ff182584109a0ba3045787d341b5a0aaf3d71d3c0cbc4a415d113b52b8e1a6a16b3050582c2c10ca17b50617831549ec61fceba71dee14457a48e30bb19718c66ae09613bde5238ef48609612871d718c66ad60e3869a9038e17ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398b3cd659c1e18261ea306098204c1b460b6304b194b42a60f5507056458c1e2d920e47057385b9c1b5209ed24835d41e3e120d64aa83dd81c73f5650795ec85d9a8a0f09870bc382024199169079e048204a920f17e9044482c72a20f0d4b05a58362c10960a3b0bbd85eec4d857607865e822f49d260add06098204c49ce1ea31e285c81e2d920c870b4382fec180e0e47042389d0a980f1f4d1bcb5d01e119209d920035901e197a16b3053e94b44ed6a0a3aa403c2cd41a2a1f5532c483322800f0a8924c95ffee1aa27facaffdc7a74d7f56ffb84c587e2c14960d8b04258392c8fd57bfb8b8d897f419356bfba1058b7f4117a2b4321fd58feebc4a2276a1fddbe14ecb17dfb989390a62bbf742db04275b7eecbf6172f210590b6c169d65fbbd7d87d5c841646faacfdc2af43d620c870b4382fec180e17670ff382f1c5dae1f7917838230c15861e6ca37dd0b6c1aad7afb859a87b14d8764dbb33bd9082c85f562fb91fe85eea85f7094f066787b3c159e174f3ebd927cc166a0cbd0f8a9d974aef655d3274987cf41826081306ee82f743d5a080322b883932aef77c7b0fa759dee197a517b2abd935ec1b16098b051d85dec14fa5d7b3ebdd1acc3f1d5d7ba73d9be14f0914d7b85ed836ec82f5557b859a989ec147e0b3f06ef87c5411a249f33f3d545eeaba64e9320bdd71ec11797e7b8bef82bb4dcf7765d214c539ee10020dbb0bdd8a1ac1b16084b050082b8414760b9b19889e90ac4f7547b33ed509eeecba7c7bae518c442b8f716b306098204c3de64bdaaa3dc32f417b61fdb041d9574c1b16084b06258262c14760b9b0fdd829f410260b8333dd96eec159d67bbbddd96eec199d7bbbb5dd96eeedf0a0b4cb5ddc2cd43d9e174f0fa787c54b94652593b2e8258416994dbb8400832f4153216990497826bc2f5e0c6f0440836f42f7a0b8f045796614139e76bb2f4299ceaed77096133ed82f6c2fb61fdb041d830ec1b16178b04258312c1c96092b06f585a6c10b60d5b055d829ec2ef61f4b05b5827ac12b608bb0b7d828ac17360d7b0fdd82a6cf526724130e255cee17ca1fceb39dd9f6c2d660bdb0bed87f6c10760c3b32048362c2f16084b06258392c1366092b06f585a6c10b60d5b0fad82aec14f6177b0fa582dac13d6095b045d85bec14560b9b06bd87eec15367a9306098204c2de6423b2e5193f6c11c5423b856482f743dda55bcb61dc2004166a0cbd0bc490b6c153216990497826bc2f5e0c6f256d9b76c2f7262d9044c9bf6e5dfe5ddaa7edc7d8c155e765d188859f6e117a76490bae8304c10264bdbbf8485acc13660d0b320487cf2fbb73eb72eedc2e7496e56ddb869a82cd4139e622d063c825841bca16e50fe7830bc2eaa0b35044c82cd4106a0b9d3a0c8bc1415ea0ba70bd382fec180e0dfb07239c1b295b70b35067285c5418f209cea16dc2e7482b57cdb860082cd4157a0d990bcc8235c165e0baf065785f3c1b9e16af046885b141a626e2d1a7e5fd6e166a1eff0f3f87dfcecba0899292c59d6e166a08992d395ed6e18020dfb069385d0415720a44a9adc309c144e0bfb0ffd87f9c1b8e2af0a6adc30042d920b350b38879c4121e08f70587822643d8a52592e6882d2282b70c010b649816cbb360c91054885a4410820ca90f6b8a80c93e6525aa52dc2cd411323500a92dc2cd4ec920c130651822643d8a16b1054385a1c3ff60c0706c38289c108e0b05066485d541011605b860085b24166a0d4105a0859c43ce21ea904d482a3c1b1e08f7044a927cc3e92439b235985dda87370b350b629e7cabb37569b3f8d82ebc137e1eff0bff82c7c3cfe2a0324f982cd411321ec5046891acc94661eef2ae99d974c1361f7eab4dc5b24166a1eb306ca87e54165e1edf051f82cfc1bbe081f044a82cd4ec920c13065187b1411a20b05061391acc17f6176f0ff38bb5cf345609b857682ec2813709110bb75fc6e18020b35055e9786c2fea080d0f9f8287cfc3616c5048882cd4113208d1228d58c6e17620a870ffd8359c3e5a172d06518357448f60c12a28ddd92494660c132ae98328c197e0aed05d89efc43e597e1ba359823babc370c01059a82af4e3160d9905cc85e64195e17cf3bf5822542d920b35044c87b1411a24feb05bc8271c1b8e0bc70be382fec3ff60c0707038391c144e168706238d21c1c0a08c905f49a8229fd746b306e75dfae12c27f6d04888373a8fd70dbb047d82cec4d856beb86e28fc5a97d71f5b0f765cfae1a6a09e5333458fae10020ac9069a82cd4e3161fb10438831c414e20c8f0f47824043e021fc90fbb82a74c7960819070c82464196a1eb506da831dc3d8a2a032a7582d74a9e6375f059e82b6c2db60d8b0bc587b6c1476177b05dd94caaa9d716b3070782344b6d60d8b06f5828ec2ef67d6b0bed820eca692178b0625825842db61fbb060991eacc6d61e72adb5c5acc15b60dbb35258304cc6d7175d0b7982872fad716b30465859ac1bd6169b042d8356c3db60a3b053d85dec3df60cf90fa6958ac8d561e7331d5825848f560bbb0bdd85e2c109609eb05a582e6c17c25fab3635837747b9e1f0b1ceb82f42d8d70d0f05768c44482ba5bad0b438301c1a6208473a6897fa42dee0cf70fd287ee414495fab865e82d8c3cc60a7d20b2834341c9947ab8b598204c4d860a0b06878319415da7a4ab1d5c32f4b356084b065d85eec182608130bd18c0441a1a1ffd3e08566ae197a086b05cd85d34169a0d0d053e87e0c18860c650f3c85bdc16ee0911149b51aae166a0cbd0b59826cc2eba0b3d219594cac177617bb0bc58212c135609eb0b6d82d2c10d63117060e8287419ee0d0d064985d5414fa1f591c2b95cacb2563ad705bb55cae197a0be10bc68c15418f20bd10bc185eb43fb9532b840998cae4d865404a195c25841222719905bb837ec17f60c872c9589b0ca4b20d0eac95c2eec2f76178b0425826ac13d616db04358c45c183a097906869e002ac570b3510f2833dc2eaa422b0bae82a4c143a0c3317ec85b6a8457) (ReplayFast.packedGroup 6 0x16aebcdbc34d497ae51b70bc79c6de1c324796a8dbc34d4166a7d37269b96f5c3d6a2cad049582cac2e560d8b04258312c2f560d6b0f7587e2c15d6093b04b5912dcf1ae082f2c6b85f3c19aa7fd6a25bc2cd4816e08252c6b9141c2f9e0bfb0f6295cda816f0801065e820bcf3ae0a2f2a1b91cdaae6f16c90723882128e6f092b05958362c109617ab0fc59a0daa66f450705fd90cde1a4e5b56be9bc2cd43f6a5137269bc25848eae2cad047682a7412560b2b06c58212c3f167c5ca89bc20041a6a0cbd2deb87ad4595a092b059585cac1b16084b062585eac1ad61eeb0fc582bac1276096b3feb920dcf9ae0a2f341b950de1a720b390bc0829f41ab23b66b41bd4fc43cf148378b6482cd48a0e0bfb07238faa2ffaf1ee33c6b820bcb1ae17cf27568289c3ff60d17069156f5e11da5757235952f5e1a6a0b3506da85f941bca16e50bc7820bc145e47573c6b9e75c8baf1fb53e6b5e75e2d920b350f599cb5c17f617870553823243e120da904a382d1c3ff60d0704d38215c16ca0a330b6993f143d4972d78b648391c3d4e750706d45f35e2d920b35061a902b41b52085307239c9243d4978d78bf89201ab1af0801062c831e463be09790bc08330411827ec705fc82f1414720af8ababc23b456864b5ca3abc2584c6b97b57846883812b6af0d312c825ad5e1a6a0c5529cb834c4b20a0d2705fd8321c850e09b104b0826441a6a0c59062a825e42f5637d50fd55c55e2d9208d1292c8321c60320bfb045489ec29caf65f306095d95e159216b3054a85a543d2a099505e485ecc18e63064a92bc34d447aa17e5238182cec4d2a2c82a62bd941c3cd97457bb218266c75be76dca22bc34d4136a17e50fb782dbc1bde09cf0b77823b4bff65f9784768288c16de0def04e785bbc84b94797847683784fbf95b97847699ad2d72f0b350b4585b4c19655397869a828e43daa36e4becbc82dc2d655d97859a8288c18461f6f0f8a9045c153a6517284b9225c183e16c516238e91cbd2e7ddb06a757a5e2e625ca33a8b82f6c2fb60d8b0bc58356c2ef61f4b04ad85b6cb92e0b5d2441823c46ebd5c978b9f893ec690e6d67056885d74175a0c1d05ee823c468014897b6739f85c117d5097869a82514168a0be306f18307cb1d22c472e519ab741a9e751705ed85f6c1b16178b06ad8256ca7ce173f127d8d21c15a217acba8bccedc530624fab28bc34d412c2627d04cd8362c125672e704da9db74a1714117854e9e99afc2f72e73e0b8e62c166a0a9d350b8353cf9326e6106629459ad42f0b353c0b8cedc2e7e09c5278198feaf82f0b35064e82e741a9e781712f485cfc138a7ae2bc0bc2cd417b617db0fed830ec1b16178b04258392c2f96177b04ad831ec2df60a2b054d82714c7ce53850b9f82e8ca7cf0b5d041658f9e1a6a69e706d1825542eba271705f985cfc1b265e2520ae93b9c2d3d69e78b59879ccedce169f0bc99d4042e7e5e2520ae93b9ebcba3754bb73c34d418aa0be5057885ed41c920dd50bea82c22e5cf096130e983274173a627d3b5c8353ad9cf58e704b09874cebb20c9d27499039ca17158e7869a9159c1a9e0e1906ce93a4c81cf0d3514c182f6c2fb60d8b0bc58356c2ef609ab0b7d9b59c1b4609550bae87f8c17e61f6306c985d64e3256d678b598c2dc3ce609e306ee836b28acf0b9d3e4c82cd473166e6104e29459e180242e525b98332411920e47054482fec2e8209c704908b752f4cf0d35048c883ead4cf5147373088ca4c98e66a70f619469cc8ce0c8f0f478288cbd4e0b76b233d219c18de0aff186f98224bb4d4867bfd393e9c11fe0a232f5382bbaff4f17af051197a9c139d4fa7b1d382af43d660b230b9187c8c11461e7d04b99fe1cc1125786b1d3d769cbd4e41d2bed3dec9c15915da78b5982a7461be0a3b049d927a41b16084b06ee82f6c11f635fb0f395469e136e17b705118335cbd4f608725b99e7cc11f27407163359a9e10020ac9069a90a9c2d020b110b8887c4411225b86a153c2004197a4b27054c87a642cee0aaf3c5382a74e14d78a7869a87ad4595a6f8715045c29e159216b33b248304c10265f8706d182d8c3ce6177b06c582f6cf64f08bd0f9e87d745fa94b27840082b244e5a2b4316fe98b1c3f6208710638829c4191e1e8f068799c1c1b760bbb06c585e2c1bd60a3b0bbd827ac2db60d35054e92b1c196a1eb506da830042d925ec7176b82ddcfd8e0cf73a0c918645e0a17870fc38211c17f61ffb0603837ec1c8e1fc70f538299c15ce1f470b4385e9c2df209ed26e3836a4878e16b105a885d04a78e16f7133b85984d2d953c78fd2830e44f6143c7855e820c4c60e0d4305c65371e166a1eb30fa887d542fe21769057a835742dba0a1d06798324c146a6f6cbf63c316414495ec7865e97464c3820cf70b7b8249418ca1fa505c98210c14f94ac7845e87cf42eba2cb6b163cb2b4b98e54c7057f5731e96ba74c72a63823fae98f70c72a63c2a74a60d64c78b6482bb462227207045487d44890d70c7840082b24197a0abd054e822f43e7a76490bae87d74182608130f948c20c3d4643890fb48362c2d060b8304cd85bf41c9a0b0d0bc087c8448aa4487057682bbcc10e38d704ec91eb2a28f16c90f5982e543f2a1fd706fb824bcf88e272d16fe8b2b4153a764929838204c2fbe166306989b1b4850d7c47856485acc61be0a9d051d824ec93d20d8b042582f6c165608fb1656822f42eba40478fae8dc0aff0f0dbf186f57e1e18266f8786d18e79a9f0f718506005de1ed2ca1f3cabc3c7b0c144609ef260c89f4ab70f1f373383836ec17760d8b0bc58f73c16d60da304aa87fe29b0f16c9059a87acc2cba095d066782264c90e1e7f30c382a7485b56187859a8b7f44e5a2b4325ae87bbc138a0a9d29839d9243efe081305768598c1a6242873283825b2850f0aed17725f21e4a6e0d34ae43c374c2d1208c90b8e8ef1c2f0d6487854e93aca890f0bb10b438301c108e0cc9046482a24bfa56087860082cd4138a79f3176b833241192))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99b05cd8362c10961fdb0bdd8304c80be1ef3059e5a17e17b609db049d833eca6560b3ca02fc7b6c1476177b29955be7e1c060be10ba65de7ef99e1fdcabcfc34d4196a0d3d0f855ee7e17367ec2adcfd0b6cbbf60b4f0bc7829dccbf5639f869882bb411a21eb0aecfc282c1b0652d0a6cfc362c1096098b24ae5967e166a09c52ccf5e67ea7e25194accfc2cd4e172171518325c67e14ee091126ad5867ef0060800a0cfc5e3c1a62089938ab5ba7e1c6e080f056f826fc11de695d05a796a7e12225a6eb54fddb748fba7a42b94fc2c8cb4e5529f8b59826cc3de608e30bf15727e2d6609b306858d642e93f0801056487ec410e20e49063b5627e16f2689f84e38371c17f61ffb2b9b8289c19aa4eacaf8fc28ec16760d8b07258292cf8b9671f8b8d8226cfa920c9aad8fc36ecb6d60813338394c7ebc921f7b218fc5e2c13b65404ae8fc212c2f7617e2a68fc7a341c99751f860082cd4157a0d9905cc87e64145e16890662820d41aca334705bc5f87e1a6a0cbd30979b07c136a081306099d3b4dee66a6925198362c3d46099b0f3d90e241b060b833eb75b07edade1f3d24f482f6c2fb61fdb06c585e2c1096177b045d835ec9cdd601f8400834d4197a16b335b785ad4ddde1f3d24f482f6c2fb61fdb06c585e2c1096098b042d8356c3eb616db05cd87d343dda4c6d3877829f43ce67d97068682d8c151a174d0bf185e043ffa0cc1070e5bbbe100216b306ee82f743ce67ae522b885d74e1de08bd04b18323417b60b4d07268362c161a085b06ad9301c2f0164ef8bbd833ec1b160e4b05ed87cacfb4d70ef865e85d74117a0bdb0bed8362c2f161f5b051d85b6c2df61eed053e9daa460456b6fb38390b6a96df1f6b04ed85aecf352168504715f5be1c9a17ed0fe95b5becade08bd0fed9c93cb605656f865e85acc2eba1f5d18418362c13361e7b0619820cc2d2617ed070593eba9cdf16b33f01830cc152616932191879cab4df0c01069a82cd4157a16f50bfa87fd4101a0e37040785cbc177e0c7f0520823b49b9e094505a285d14176a08b5050f823bc2e2a089905ce95eba9f5f52d10fc183932af5f6c2f38d79c81c153a16c9059a984bc3e7e08d10b58838c41b520e4705a382fec1a0e0c2705d39141c10ae08d90baa8bc14f9e571af8b5982ea42ea20a9d289782b348f9e0cbf355787cf4117a7da706ee85d7465056aaf856482f6c2fb61fdb06c585e2c1096098b049582aac10b61f5b051d85b6c17361f290fa687bb417ba572f0bc38211c17f60c07072382e5c5e0a552eab97c2004197a08c906648302416e217f106f487a7c1ba217810586839341c3a0c8d05c9829f2aa5f1eb30b4385e9c2d620ad13e048f73c15e60cf2a897c7cfcc25f080105ae83834117a0bdb0bed87f6c1b16178b04258262c3eb616db05cd87bb4183a0e4d0ba6833042d421780b617c378c1b8630df051d824ec1b16084b05ed82cac11f60a9d056485acc6f7649e9045e87cfc11a247cf065f837747f8d47cf8f5990a1c15da6ccf064382a1ce40e0ae305fd87fec172e0d673ce75373e166a089505ce8226411da69cebce7c33cc2dba172cb4e7df11c166a554f0f9f9533c595a2c5b049582cac3e56272d0b318362c10960e4b050f836ec12760cfb0f6289b0cd99e0cbebe67c258c191a17acb667c34c415da4c573a7b5533ef19e2dfd054e9056af19f68cf0bae93612d19f16b339a7879cc11f6084b0fc582cd496ba0a9d2519823bce14e0cbf066282bb4c63642870fa89c81ae69f16b33ea78362c1b764f50bea7c28ec2ef66d4f854e928ccec92374caaa7d013cc90d654f854e9b12a8a9f09a3046e94222b29f1edb051d85decc655714f8564820a4849e16cb06e58362c1c961edb051d821ec53864984a327c5e8cf45a7f09045d8798cd20d724f842582a4c1af60c32a127c200415920b110b8887cc2989f0ac90b5987a54132a09f724275e13e14fa1ea30b2c8a822909f0bc90bd9831cc893a0b6ea027d5e3c59597f8f869a82d142e8a1e6ea7c7c79cc2faa1f28abc7c24ac16561f2b06c58212c1c960dbb049d833ecb6ed638f855e82d0c128608e4aec7c34d4196e170f1b3082f6c3fb60c3b06c58212c1c96098b040d82a6c96ba5ee8a0c7d057411a25385188882bb4190e0a870b4387a1cb75a0bfb0ffd8301c1c0e1f27070b82e5c144e16a7042387e9c5e0a5fe9060082cd4157a1eb30baa82bd4f9e60dd905ec85d042dfa0d8d31879f43c2fe21fc504d282d2410a60b3307198298419e6088b0b6158c3e2d923ea9059a5f43e166a0cd53c9e5b43e11820e50a687c32f4157a710f063c8216412b21f05053e8218c8b59710f865e82af418720b390522829f419c61efd0b7e5d83e18020abd06cc82e642f321f990f3b834bc3e5e0daf0fd7829bc2cde0c4105be823f4e01e0c9d069a823b4b7ae0db516569ec2c1655700f859a9f1dce76e0d35059a937dc19ca0db50bf2837942dca178f0417828bc8eae78d739bb9cb5c17f61787054b8232494327676a6fbc5b24166a6a770bc782254702a69770b57953dc8eae7ef70454975dcb5ed7ef7b57b9ebdc195e1f6d25ae8ad0cb3124a890be75ebde96ee5af7abab85f3ad5ef0b3506ba87ed4a66e433705fd85e1c152e0cc9055282acae9ef0aed1f72553de595a092b059587cac1b16084b0725836ec12760cfb29bb9e9dc2f9e5b770657929dc11a234fd0651823b418255b778fb69395c58b54b77a53b9ed5ae6ef45d7059a54dde2d9208a92ebb969dc2f9d5d77859a85d4419aa301907028309c17f60e47269b93972d2ef176d37fd92d74595a092b059587cac1b16084b07259842aecef16c90f599ae5c3e122e1ebd3bcb2b4b4ef08ed13965a9dee36e0d34a53bc5b24184e6e2d05fd824c4576d7c77869a82cd4d76e0ce505ba85dd410ea1675058a83854112a082f051785e3c1c325ffb05b685db43eda16af06579ad5c2f9e08d10702834c4dc596bb7859a9e6dce76f0819063a82cd4113222bd0bc78251cbff61ffb0bb682c9cb6ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ca506a46df061a6a091938a787cf3cf830b350562834d4166ae3c104ab83864836a8bc1066b87c559b818bc1865e83784169a0b830621981b3c7830b35044ab0f0611328000c1e0cb7f4c811fdc1865e8f73c49ce0d8b053e836ecc9e9cdc1a7819789485e5f5c1840082b241a6a0cbd68a08b7f44e5a7bfb3c568ad0c595a7da73ccf822f43e7a5ffb20da9d9241aba1f5d06098204c3e5248ed065197924170617830fb4827a415d209610fbd839342f6a178b050682c3418aa0beb0bc0859943e428ac10bc78373c5406751ec560e0b043dbe0a3f059f95a15c583176f04a78a4dc18bd82c1de608e055e981bcc1860082af43fea080d069b826fc9b9e0b4efa60c2cd511821775044c82b3c199e0d570f678293c3f1e1f4f062785d3d51835385176b912931183a0c10f5987dcc10ee0b7f38b282bfb41839f410f7f87bbc199e0b5f27428a4db3e838f4106db825fce2ca08fec7a0c30042d929b4143a082bb4e2ca0c910f4898c6b0e830b350f2f833bd1682174ecda0c2cd43e9e0aef04afa2d06112a2936f9a0c30042d920d4105a0859c43ce21ea904d48595c151e0d8f2aa7b45052a822dfd139682584595a2d7d247665506166ad14113969e2b456862cad3ccf97fec2eee0a770f8a827141132f14185a482e74f3e5d141a32799024182626df25197050675be2cacc0a0c5acc13660af30baeb5a058f02247b37348304c10260ca306d18598d1882c0415120a2a041a6a0b35070c8b2b414ee0b2b0f958225410960e4b049d833ec4d864d5ad120c34d412c271f3070c8b2b414ee0b2b04888212cb6161776c620c3004166a0abd06cc82e642f320b2f05d787ebc2cde17cf065787b14166a1eb304688d3f4184e0bfb069382e5c19e609350fc2701074f022cad05958212c11b61eeccfc0c3004166a0abd0ffa820343e7e0a1f065f82314d99de781844a89e5b4f03642d3ebf71e0610020ac9068882c44112216570feb82adc1c02170122a782cddc702770506dd78e061a6a0b3506098204c19460da30b6b92fac1b160d4b0bd58266c9af60819070c824643d8a08d16cc0834ec18960cdb0f76766062d920cbd071e829f46022096305c185e0c12c20be10f9b8393418f274f705768283410b20a872cd687fec11520d670bf387b741959d681c3408595c2eae1fd7071baca030d03247b37348304c1b46928106c5824ac595a8a81b21697fecb73db281868882adda9019281869a82f6c9af60b3d060c8b2b41a560b2b0f9585e2c10960e4b04ed824ec19f6532aea40c34d4fffe0819060c83865b102d7010bdbac403b1030b35055e87acc164609b720278b16c595a247b049582cac3e56272d06c58212c1c96171f04cd824ec19f61ec5180889b0c12c25a72eb80c200415920b35065ea2405d2022cad058885c441122095722a782254166eb90106c58356c3db60a3b0bbd829f4f99ead010fdd8312c1076ed018fee82cf35a030b350b598304c1026374d0b7985b5c143a1ec50b6d85e2c1b36b000dc80c36ecb6d60da306097a4061256272d06c59f1fb12030b714f00ac406595a247b0495834ac16561f2b06c585e2c10960e4b342f6780610020ac9059a82c442e22089104ab9153c112ac601059b698061222765ce300c32f4f8be920106dd87eec1b160c4b06ad87b6c1476083b053e9de7c16799201859a8304c10260da30b6b87b1560020d8b05ed82cf518020b9d72006300612c271993920837ece45a1f36f200c7acc19921787042382fec180e0e4705cb85a1c2f4e2f0506799f024690db001851d85dec602226c304b087cdd00030b9d32635fffe159216c9069a82cd4197a0abd0b59838f4117a654f05ed85f6c3fb6083b061d9574ca6922dfd06c585e2c10960c4b0725825841a360a3b0b6d821ac3f760a9b053e8304c102616830651827cc2de6166306b185ed4143a081d0b6a82dc4141a7d7f04db85edc10520b370b6b87cdc3faa08c529c28234415da0d310b7e87ac4dc5a0c87054382fec3ff60e47069385c1c1ace17e7115e82914fff60cad1af087b7416d20cd72687951b413ad7d7faffd9b7ecbbf56d7f840082b241a6a16b30bd887ec410e20c710538838a43cae1e7706fb8203c3e1e0c8f0f47824043e0209c90fe49e37ccb7e09b30bae9b1fcc7d60b9d063b8386476bd7c7f856d8dd7cb6d56c7f869a832f41b462dfd3c5682554182608bd059e836ec17763197048c8362c2f160d930b3587b6c1476173b0fa5826ac16d616db053e830746ebe425f052887fe4100a0af90bac824e41486178d0f3c596fe1a6a0b35065e85acca5be7c3f06dd82eec2f761fbb06c585e2c10960c4b06f5828ec2ef61efb04d5827ac2db60c7b0515821ac1936083b053e879cc2d060c0b0f31948fc13ba2cb70b858343c18ca16f7070a8374ca67e0819070c87ad41a7a0c77050e82e742d12179331f59b04411927ec7048882ddaa67f0d35065e9d27c2f6a0b9d0b4482154c7d66c11062a833dc827e08c9271f825842eb20b4d0621879e2827f1eb33dda8fadc10a6361ea71fc23242e926a7104b085fc412f25bcd3b9682ddc5dae4604a91fc34d43e7a0cb50f855f0fe1a6a0b35065e85acc10265ddf2968879cc170609630bc185dec3ef60b4d20118343c1b16178b04b08383c17b60beb04ed8299484be16f70f9e8385410320e19063b82e74158a64c6aeefc34d4166a0cbd0b598342c16c61e630687829f4836a0a3b071d820641c320d8b0bc5831dc17b61e9b044a82b14167a0b5d0f468383c173a0b4d04b09931aa5bf0cbd0b598266c17360d8b0425828ec2ef617bb053e941b43ce578df865e85af41a1a765f3baf8366c1736178b042585b6c2f767d1d070e5dd7e2d660e4d0ba69b57c182608131f3d87a8cb6d60d8b0b4d828ec2ef65fab0f395b57e2d660dbb05dd87eec1b16178b062585a6c1476177b0f7d85b6c10761e73060e97eacaf3e4ac70f465d97e2eba099305518287418263c090b6d5a97e1a6a16b30f5a837cc1179625f864687f7284bf09632a025f17e2d66) (ReplayFast.packedGroup 6 0xee50d2a8e4545f2a21f0f30977e547b2a20c8f309776546173ab151373088ca4113e2ed71cc5889db62a36fdb0f47984bb22a30ab704db85edcdfb616d6c0a8c34dc137e5a9f0477779475ca209117728c2ddcc25dae51c728b39463cae612ec728d84bc3e1e0c8f0f4787ddcdfb60b76d328c30042d920b3506a082d042f6216710f388595c151e0d8f047b85ddc3e2af45104888226416921787062382fec1c0e1fe70be38bb5c6eaa0ad918b37d1462d660a775c289be143f1677c3042590e2411f62d4cdc28c32f4f4866a9f21c482e0c8892092ac428c5acd3022e59106dd85eec3f760d8b04258312c1316092b0bbd828ac10761e73045e87cf42fba0ddd7e08b9845b72217b10bbba6c44d2ba0911053b76e4618020b35055e87acde2220b234ec88366417321799046b879dc175e17cf065785abcd2ba419ecec8c30042d920b3563088250419220a910f488795d3c21e591840082cd4197a16b3598894b443ce67f090bbd87dec11f60cfb0bf18362c2f16084b07258598c12c60b8306a5820ac3d561eeb04cd82f6c17d61f8b057587cadf8220e4d05a69e974117a1f3d04b085b043fda17ed0b92a6c4539220c37059787b7c147e0b3f0bef8377c103e176f7e48c7c5579230aed04689b9eb3923a4913a4f9a574159e0ccf05a785e3c1aae1f8f35dd8213b49230801060085b24166a178915018226417c29f810f80832841b8a0c656788a3c4419220a910f48836dc10ee17370f6b822dc15aeaf118576967eb9e23751f06e763c46157a1eb37388a1c44164689a0f388c5ffc163e7f5b0f7761c47e342db11400082dfbb623800143a066c46166a17b10bbb9a5743e2a4d5b053b6cc4786220d8b05ed87cecb93e1f3ce188c2cd4197a098b0495828ec3df60a7d0f3187c2c2fc65c9f0bee83774194608bb0bc5830ac2fb608bd7e08b9845e22217b10bbb9a5743e2a719ef888c30042d920b353e6db184412820c91054887a443cae0db74f08c21dc2e6e1ed7045b82b5cd2ba1f150576a18441aade6118564837dc7045c611b74fbe8430c2309112cfd7e84754220ac9059a82264e93e3822d508c2cd4bea20c8f0f478383c1a1e749f0fbb82ddc3e2aa601292c7f046166a0d110b2b85d5c3fae0e37055b826dc2f6e16d7066b82cdc3e6e1f150698b3704b94654f110f094d63302316b378b0a80442fc617a33f84822ec1c16178b0bed87cf3402316b306dd87eec1b160c4b0bbd820ec3ce60e0b0f9e73f8610020ac9069a82cd4197a16b356d08394df9c2171104488595c2eae1fd7071b82adc136e17b70b80820a56dc2a9e1296fbc585fb8208130f9b836ec3f760d8b0625828ec2ef6083b053e879cc3f060e0b04a982d343e7a0dd704b0820641c320e1564b08255b53c30cbd0b59826cd43c2081306c1829f525c20e3ad0f0c32f41b761fbb06c58312c1ab61edb051d820ec14fa7ccf0baebb4036dc30cbd0b5eaab8415460c1305dd87eec2f160c4b0b7d820ecd4bee8a0d570c5acdc5c208130505879cc3ef692e18bc58a37bc5c31fbb0625820ec1a1ad120fe70c200415920d35059a85acdbf4217b10fd8821c418e20a710f2b879dc1bee080f0f878323c3d1e09010f808272564c20819070c82464196a1eb5063b82255fcc2fd617bb0953cc7cf60dbb06c585dec3ce60e0b05ae82cf3eec397610bdd8daa576c197618b598304c10261ea3050596424d495bb61865e82eec2f76178b042587d2c16d616db05a5829441a1a0e1d0ffead984173a63eafeb0c32f42d6652df78b08204c1b76d16106c58216c1476177b0fa6829f43ce61f8304a98382c169a7d970b7b825841a1ec96185ce85a2484a9f161865e9767c2d65d161865e836ec1b160a3b053e87e0c8045fe618b59826cdf4c20dbb06c5837ac14760a7b3b2fb99836cc30cbd040285964df3de661865e829f410861fa50ba97e986197a0c1304098268c15460d83053e828ec1b16b900d930c32f42d66f06106098204cef120a0b06c1b318415460da3053e8eaa49af5cc618b59879cca5a2177b0f518362cd495e461865e85acd50c21e73296885dec10060d8b04cd85d3350c316b36430c7bcca69208bcf830c5acc1b761fbb06c58312c2ef6083b045e87cf41c162cb2efd0eae852f420dbb0fdd891ec1b160c4b3ba49f72476a997a1865e8304c1026778906c1a2a045bfa1ea306d19901c3e79aba1869a832f42d660c1916568b16c16561f2b05058360c10960e4b15fd824ec19f6388306096b686197a6d7f5b1085af41a1a86a12aa7a3a8583420c13055187a8dd342fea1454066686ecba4286f4d0d574c73ce2cad3ed362686ceb6171ef8d0c2cd4133e095f048f87d3dcf020aeee0d0c36ed82827648ff50cb2b412560d2b06c585e2c13361e9b3f6163a86a692174d04cd8362c12560a3b0bbd8b2b4da9d86a1840082b241a6a0cbd068885c44112216570bab87f5c1c6e0ab704db85edc1c0217010414aa28412c253490ba68266c17361f9b06c58212c1c96177b0bdd829ac1826081306019792412f20e19336c8335bd143175d14116a28741420bdb0fed9574c1b16084b0b4d82e6c9a3da0a1859a832f56f82d12106098204c7cf60aa30f518300c2cc60b370b6b87b1556421f37439094c7c3e798721869a82cd410320e1904ab822550001ab21869a82cd4a20e3dcf127389b0c1b162791047d85eac1336084b07268236c3d5a1eed059e87cf4b6d60d5d040c8386416e2095705f082254173a0c7972008332418720ad50bc38b3fc17f60e35071895173a24316b306dd85eec1b16084b0b4d82e6c1c9a1e8d1ee7826cc2eba6a5f04c982a8c632db621840082b24197a8141296fbcd05c4420b5d2a799008c1c1a554f059e82c4411226407061682e0cd20e095af110c20041592f5c1068885c44112217570feb838dc156e09b70bdb85c04166efdc10f9ba0f05cf82096105a685d34197ab021040982e0c60221e8d071d85e2c3d35b021869a832f41b7617bb06c58212c2d360a2b043587a3418861e79066b99b641c32)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16710f38826a4151e0d8f78a06a22702a2f0894444c795daea1f089e844bcdc54ba1d089f9b8aff432113af094f84afc2517e20b4f053bbdc237e131657071bbdc233e1317b10407bdc235e1317570f3ba2fc42f1df709ca8482b354e120957063b984bb4e130801056485acdea12bd090fd8821c4e93e3b5f0415828ac11ba0d8b042585dec3fb617bb0f3987cf41a1624bade84ec0c46f760d8b05ed822f475ce08dd173d7d42610020ac9058889a6b2a130b350f8a85b24166aaff17d0482b3c3d9e084f06ab85d3cb9467b850468bdfc4a6b20a116368837ec100e0aad05fd8301da1e20ba704338259c3cce1e8b056a8318c15ea0ccd071a87c341b5216dd04567e82610020ac95a04a2fc41a2217110448826dc2f6e16d77e0882cdcb9467b85055682345efe2096129acb43c415e63dcf06c58266c1a1a174cda04c200415920cbd04388795c191e1e8f0f8087ddce93e5ca30415828ac1c56f7f106c58212c189609610b4d85eec2f36174d05a690b4410061e8d0f5685f8b5fe30ab70f87a2fc4199df7f18b6482cd577e20acf0f678213c2e9e7b853b2ea97c377e3ebf10bdb87a3d17e1ebf1f8f8a2fc4191e8df0c5f8ec0c5f3e20d8b05ed836ec117abdf1173d9e90cef866f84def8c5acc1366529f565885aec73fe6f84c6f8c7ddcf70a765d0b6482cd41c1ea5f19a43b17c733e20e3135047e7c760620d8b05ed8c50b33e30c010b64830c41c62cef106d47c7c6180216c9059a826dc2dae0b3704689ee14ecba16b10618838c41b520cd56778edbc419b2341972686dbc6166a535b6c7893ab3cde30c010b6482cd42d66e2d104d982bcdb7a2877106888595c2eae1fd7071b82adc136e17b70b6b8335df8220b370f8a9728cf70a08d10556b43c4a6b2765d0b58830c41c62174106d48336419aa535b0702b63c6170a0d8505bc82f1ca6d20c070b4585e9cf811d0f1859a82af43d660e3d06fd8201c120e0bfb06038341c138e0c2705d38259c17ce0897054b8799c3f2e0a17735871dc612229150c3b8e4ac4155ae2715ab88a80d96e20df779b872dc766e20b7779b8d3a4deae1b371859a822642eba08bd05ed820ec1b160c4b0bbd87eecc03e17b10f2b879dc101ed750fab8d93bcc03db571856485b24166a0cbd0b59bc9c534e20acf066782d3c3d9e084f0bc785d3c18ee0a770fc78355c3e2a7b853b2e93a4c690e0ad10718836a41752a67106c582f6c117a1f3d0f7982f742fc6d2b10f94699c6197a085b06ad828ec3e9a7ccf053e669c610020ac90b59a96c573629270f938c37dc129eeeb14938ce60cdf09e27184b0af1c42ede091152d88253b78e30b35055e87acd8f6208ef04f782fbc15ae1eef0bbb8373c19de7f8f0468a9ec454060b9d38cc8226473160dfb0bfd8201c17f61ffb060385d1c184e0ba704338259c122e0a9705938351c3cce1f9706668bc1419e60ad33e0487ccc1a063b86d3d8e96c43f1dc7b1859a824456362a5b105678333c169e084f0bc7829dc1aae1f153dc294d64b9460dfb04038241c17f60c0706838271c184e0ba704b382f9c112e0a970f3387e5c142e91b0d2d8c2004159216b37758ae6c63f6208713a4f96ba476be0a2b04b187bccba3db1b18f47bbac43d9d91b1e0d885d3c11a28eb0e0d8c20041592eeb10fd8821c42eba3b5ef758c32f4d53ed2b13d2163ac6166a0abd0f59838f4159ee6b197828333419e62ed70569824d4deba1733057a8294c19aa086306418b35365630b9d19eb74ac612c64088c958fa2c412c2fcb105bbae2c587a1fcb18488a12c559620a7706abb1b43596308010564ae2c410e21fc93a4f90b443fba082b06c587b6b09630df704a7ae2c6d53eb0312fae97283d1630b350f59a5cc413de0bef0f7785dbc19de7f8f057782bb411a20d310f588321c17f60b97052b8bc1419e609350571820f47c3d9731860082cd54ba2e33106a082d04151e0d8f0487823dc161e1f150576823441a627dfb25b487ac3c6630b35569882cbc3dbe0a3f059f8377c103efc910bef6b4c618020b35055eaff459262ce3106cc85e64175e17cf065785abd9fa208d10698825d4dc5a0e04e498c3004166a0abd0ffa82034137e1f3f050f832fd3da20aed0468834c43e321eb115ec986139c630b350f8a85b24166aec31058c87c6504620da9072382fec190eca31047f8247c15fe5ca2e518ec8c416fe639f044f6c8c7c462097f3dc28387bc4630aed501882344853182318f7f85ffc163e1f7f5e48879fbd863d4310f7f85ffc163e1f7f4cd0879fba863a4310fa78343d9061a431ec1882dfc12fe0e1f3dc2a9b43b0633111701887a3c3d9ec831d8188362c17b635fad818c262c12566f85354f780c78062a0318b8fb370380630abd0f599ca7cecb9bfd1859a8a80c113281517be8b3f46180291d1055e7df47ce22e7d105bfa000415fde7d1fde8a000412fe6fdb070f7ef4611fe6fdb048f76f46197a08dd185d822f417b61fdb06c58212c14760b9b053e82e0c8045c3d1859a823bc15ae177706e7833bc3f1e7f8f05779c66411a20899069882bb4bf5a0dfad2e8c30042d920b3507208250419220a910f48836dc10ee17370f6b822dc3e2aaf10c8e8c36641732179905d785f3c195e16af06989c55b3da31eb304df82efc18fe1f3f065fa7e04850e0ae333848321b4da30d31416871b46166a09110fa785d3c159e0ccf05a787b3c109e178f29ac87c541bf65ca3391678b4710a2a65167a8aa34305a316c9059a9d9749cba16b106d4835441c6ae4d104e394da417f60ae33dad7934618023357176b8388c12460a1734118341c15726618d468c2004159280d105888224412ae0b5d07068cedc6b160c2cc068c20041592612f0fd8821c418ee0b5d1daf73d465406fd510bab879dcc25dd751860087c3c191e1e8f0fbb9ab745dfe765d176b8388c12461fe7050b82fec1a0e0b070ba38271c3ece09073fae8afccd045fd51cea887f5c1bee612ecea8c2cd4113281515aa88244419aede50daa8e55441a22ce50caa8e954419ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5d04ee9d924182608133bc4a5e8419461ef3068590e2417061783296f879cc1c9a177b0fbd823ec141a16c106c585e2c109617810ff582fac15d61f21065087fb41bda5b1f3f0f87da4d7d60ae542f4a57a5cbd21edf6af4e0544169d95e9e78885e3bcbd389e9051f82cfdc58185e9860085b24166a0d71053b82e743dee08992e43627a703d2a1e906db82b5c17ae293706ab687a69b0edee94774607a6166a1ecf1c0ab3ba3bdd30b35637482b3c6cbacee9844ca23031dd30b35067787e3c15de2455044c82b14a2c9c6e99c0a82cd5118208990fa7b37042e9deae9c5409de24a9e60dbb123d87cf41b16b6a8c974ef3a4e3e60ac9065eab3a42d65fce9a12f829f379d30ac9065e85acdded2ace98614831cd51d20dbb0bdd87eec1b16084b062587b6c14760b9b041d829f4169a625f0f9e6a3a6197a08137fb487cf417b61fdb06c58212c14760b9b3764829f3fed3549d065e87b6c14763e0cf7b4c5acc5bfa08bd3b248304c3de673b5247665da615920cbd0b5985af528d279b53fb68d984117a1f3d66b487a8da3920c1304ca836ec177617bb21248362c2f16084b2e2187d2c16d60b9b7ad485d339ad30ac9059a832f42d6671f3064a87a54132a083705fb834bc15be1fdf061f824fc17920c290bd9831cc3fde0b6f0b62b09a4182608131f3d8328c1006166304ef85d3413360d9b05cd85e6c1b16178b04258312c13161edb053d87d2c13d608bb0f658306c16f61fdd39f5826b4a83a6e5d2b0e8393c1132599ee134c20041b7617bb06c58212c13161edb05cd82d342e9a1fdd054685c342f0194698b5982585e0d20c95041fb21a5150277892a798deec42f63d7ae434c7a8cec920c12f834c2b24166a16b35cd487a8c18260dbb05dd85eec3f760d8b0bc58212c1896098b049585a6c3e960b6b05cd820ec96ba746537c28d984117a1f3d72d4b76a43d2a0995041b82fdc1a5e1fdf061f824fc179217b3063982dbc138a5e1ceed4c2b24197a53072e21905941c9af5a9870185c34100a0a690528796a618020abd0bfa8283c15bebcc0dcd4c3004157ab1a90bfa8283c15be1ebf2ffdaf30363538aa906dd87eec1b160c4b04c5820ec96ba3661045e87cf56d52083705fb834bc3fbed6a8db54d710d1501d6a9856482cd42d661e9504ca830fc127e0bc90bd9831cc3fde0b6f0b629787315530d35065e8304c10263e7b05518200dfe52b4a9454085e74111e0daf6f9487f948f2e8ca98b7283794bb1db4a9869a82cd417ee0d2f0fef830fc127e09df0ff7b7ca48f2e4b5d06f28393c13160a9f044c8362c3d8a418f04cd82f6cef0e0bdeff94c20dc2d6e8a80ef94c2b242d66b329454087a54132a0c3f049f82f2418e60b6f1b2e9787413160b8b06c585e2c13360bdb0f4d839343e7a1ead20b26cca6159216b30fce831746cc217db0bc585b6ced51bd298564834d4166a0cbd0b5985f4def92179d0fce8217414ba0cb70b5b85c3c111e0daf041f87afc2dfe0dff0be4828a417660873059e82f6c2fb61fdb041d8362c2f16084b06258262c12560d5b051d82aec11760a2b05cd87eed0852094506a282d142e8a0bb5110085bbc3e2a5ca33dc2ab0a42d7ae22904b09be14dfb608cef114c2004197a0b4d0ba68200c2e1a17e30bc082a3411c5ac29865e829f498da177f53688258412220b4d046782e0cbf798429859a832f48be20c13040985bbc3e2ab02905a69e6d46fc1b029859a82584df0a08cf044c827157f926fdb11006ff26197a27410f51859fc14fa096366e085dfbef930ac9069a832f42d66cb89064a82a542d2a1e9504ca85f5c106e09f705fb834bc15be1fdf061f824fc17920c290bd9831cd09921ef905a2a25241c9ebec905b7a27242f6a171b064d82a6c1b160c4b0725828ec3f760c3b06098204c3e7a1ea3053e8258c63fd89c9869a820641232659ee8e4c32f43d460c13150485eec1c06084b2d026fb26197a17b9322eac1241032381562648277d7592784f065ea3e2410260b830bc1b81241699bac9859a832f412c216e10fb094fc46c1a0b8b0fdc859642f1620e5053e82fac10260d8304328fc642cc60963042f82f7c106a3111064382fec3f8e0d270b7c831138993598913a061326166a0cbd0ff7bb92512920e4f044a82e754a920b6f322e917c50f12b04957c482064702afb4978249662414fa0c1304098894417061783702483934169a17cd29f882cf4863e0b8afda4c2cd4157a1eb304efb7e2411a21efd0686a9e24153e175572a482584dcc2482b28cc918642dfa168b05698350c2f0e084705fd8301c471617a7064582bd3ca93c449065e695261a6a0b350b628bbfc7d6e599f37ed8246412c2671f0bda625261a6a0e190bda85c6c11360d8b04258262c14560b9b37c283524c33e0948f724c34d4166a09450ba287d14176a0b6f0f8a9ee14b946765704b094d64e1720dfb04038241c17f60c0706838321c138e0c2705d387e5c142e2f05176b9bd74153e612f05788277c1a9208d1292cb43c418560ad50bc59f3cc13d62160e224dec242e9a2791060987e6c1b160c0307258262c14d63b66f824d66247cf5b049859d97c7c1c966c5cf024c266c3f360d8b07258262c14d66836efc4c5e8d6f128f8906096be263e764d9f065d63e261b76469534846de26197a0a7d3d1695a4c1475a78984ac82e4c1c4987898f75827ac1b16178b04c587eac1b36799ee5c4c34d4166a0cbd67f0825141a8a0b450ba287d14176a08b50b5ab9bc42d7a1efd48c487f5c186e0df70bfb82cbc3dbe0a3f059f8207c2ede1f15059ab4624113209113b2e984bc1bbe525979b885f7ba3138bf104a764627f5120cd705bb823bc15ae1eef0bbb8373d5d128bf10fc76ba26166a1789150182265cd12612f79b8b0f43cd13612f0677a0005e6e20aeefd44e42245406c2894d44c3004166a0abd06cc82e642f3208d706bb82ebc2f9e09112c4f70a26180216c9059a824441132848940a8a2225e9120d1148a87d226c25e0c010b6482cd4122208995444a12261682) (ReplayFast.packedGroup 6 0x9579523c9792462861f3d0685b55e7ef72adb8cabcc34d4e90a08f11373715e77b7216b2c2bccc50c676e0aaf5460822bb32f30d350ba2823b5e2f1c9798fb489154e6b9f179869a82cd4157a1eb323cb82e3de4f20ce50b7283794185e1fcf31ae825841132168906e982e74dcc208c92e8c9d0642f0e2be705fd8314c10a61ea7140b85bf419e60c8b31c77c9e61446bc78d93cc2b241a6a16b30bda83894144a0d930f7893e3b78f3642d063c771e610021e6936878352358f3525735fd731e612560deb13b77d1e63cf64ac906bd751e6179217b30639b606348f30bdb0bed87f6c18760d8b0bc58212c1c96092b06f585a6c10b60d5b055d829ec2ef630830fa582dac13d6095b045d85bec14560b9b06bd82a6cf525f7b98bbd87dec1b16178b05ed87dac13b61f3d33f892dbc3d09dbb98495837ac10b60d5b0bbd8d90c61061fdb042582e6c87c5e3b98f75827ac1b16178b0bed8d90b7b7309f36edcdb9a59b720da315046b6e644f616b2e6dcd97ec179d8db99f5b92794f931b5b9b7308bb5c73165166f2dcf27641b861fc3186f828ec1c76093b06c585e2c1096082b0f55835ac2e36099b056d82f6c3f961e9b0595bc4e3fd73eeb97b9c6fae73d7208ed7b9c67ae611daeeb986e187f0c61be0a3b071d824ec1b16178b0425820ac3d560d6b0b8d8266c15b60bdb0fe587a6c16560a9d789c7cae6138e0bc705fd8301c1bf60e470b43ae2e3057374e9115e8391c1a8e0bfb06038271c100e0c17113b7d2e6ba3a491d115e8271c178e0bfb0603837ec2d0e4f86dc5cc8af49f0dd8b98b8d82a6c1b160e4b061d8d90b11730ac90b5983254152a1695041b827dc1c5e0d2f066f830fc1c7e093f04768c82d6e721ec37b9cc2a7593b1b739d59c82a7593b20dc30fe18c37c14760b3b06c58392c2e360a4b459c6ace6133a0c2364ec62ce61a6a9d39048c9d194cff2365d072782e74ae72398b3e4c9b984a2cd9d39869a82cd4138a853904b09c2e4ebb217b50f7282f9410be4f63054f614e61a6a0b3526279d95c10be0819044c85ed43dca0e4ef89cc200415920d35059aa90e410320c19050c838643d6ad7d9721cbc8e43e5217b10fd8829c43cae1e7706fb87c3c191e1e8f063b87c54138a091117af8383cdfb60b9d353387ddbe4730801056482cd41a220b110f888595c2eae1fd7055b8e55c12ae66d904e2b1dc43df21ff905ce82e8cd4ce0b36f21cec0e41591a4398564822f43e7a1f5d05ae85d749ed252d106ee85f75afb29039581cc38dc101e1f28c81cc2b25dfb21f2906888595c2eae1fd7055b85edd4fb1efd98bd88795c3cee0df70f8787a3d4fb1d7d985648335c16ee1f28d3ecc2cd527b29bd904db82cdd67b21f36cdecc2b24166a1f2906478383c1a1eb3d98f8a827159b8193d9840082b2412c261d356ec87ca43f620871052482e7418edadd9840082b241a6a0a81058887c441c021701336c9db9c3d1a175904a682fe43fda0ab506a46a766141ed5e8e4ecc200415920d355e9483394136a0db50f9a82ad5b4b20a81068885c4411220b290b948595c2eae1fd7071b82adc136e17b7070085c041b920829065ea2d65c9b216bd0b598343559b21f3d68908204cbc92594f068587dec1b16178b04cd8276c1c9a1ead0fee6b36617b61fdb2ae99e6d41b16084b0b4d9ee7bc9b30d35059a85accca9e0b3773ac82f6c2fb6083b41e08b7f4aba60d8b0bc58312c2dae1f5b051d85dec179616db0fdd87bb4f6ea0c132e3d85bcc143a1ec57e08821241bca0df0f3acc34d4166a08bd0baebf7043e6e0ac566e08335c2fcac3c104ab62d6612c2dd59065e85af4f36a1f3d0686b44842e9a081310e09653bbab30d35059a832f58cb20dbb0bdd87eec1b16084b062585f2c1ab60a3b05cd820ec14fa174d045e87cf4f99e1fed04ee87cdc1a62965904ab99b64173a7199044c8335c2ff616e506f287fec1bae09d7046385a24106a1fe92686659661a6a1ee505849b62b8cb316b306098204d90c29098ed2cc200415920d35604c85ec43f6208710538824a41a521e570f3b837dc101e1f0f064787a3c3e021fc941cc831dc102a17e50f7282f9416ee16f7067baa16412c20cbd32a78383d9f3216bd442c6a167b13262fb052462166166adf9906098328c3d461f771b2e85d5411a208d929ad87c13bf330dbb06c5829ec3ea678dee7ccc2cd41c1efb996c4c82584138aa8c106879574cce0e417afdccc2cd41b7617bb0fdd8362c10960c4b0bbd828ac10760a4904b08271551824ac7068760e661a6a0b35055e85acc2f12a6990b72837942dee0cf705ce85a241ba6654f31f58b7f4117a1f3d2d8f85d7413ba0d8b140b828ec2ef60bfb1ba6879cc958e1787054ba804418160d0f3c6f904fcc80e1749353885a0c2fe25bcd0b7e8314c3e660d753b9669a6616ee091132a7bca6410260b9d31f58b7f43e7a5b1f06c59653be5330dbb0bdd87eec1b16084b062585dec10360c9b041d85f4c173a63eb25638343d29327c87067b96794a33194998b7b830542d120dd3360882094cd5a08c8ec4cc32f42d660c130409aa185213216bd3cda885edc8c19099865e906d4a5be6ec8e04cc2cd4197a16b34bb4ab4642f3a16b70447836bc107e1ebf0b7f837fc17663661252e82f6c2fb61fdb041d8362c2f16084b06258262c147608bb05cd87eec96ba0c13040985bbc17060b4d04b0833148046bfc90bd16b466159216b3497482585d0320c950f4a82654106e0bf7069782b7c3fbe0c3f049f82f24185217b30639a38641c9ed21925ae8278413160b8b530c8362c2f163d5505ed836ec13b649850f9e638661a6a17e50f729115c10be365d5e0c69867b0320b6f25ae85b8410f2098b06c585d2c1ad61f3b06dd8294456220c12e90cc34d4166a0b6f6e0c87b9410be09c55e0cd6174989ddc19865e8393db032746504c582e2c14960d8b0bc58392c17b60dbb04ed82cec3e7afce9040976066166a089932cf7a06610020d35065e85accbff6eae92bab89cb456862dfd045e87cf4a60e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff7060785afc3f7e9984e152c34d41c320bb504ab82d3c171e0e4f046785e3d3a898ca5ce9282a75914ad8a56e9287e3c3ede09cf05bb8335c16decc44ec52c32642eae0d2f0f97af093914b0d350ba2a0294193217570f3b834bc3e5eac790bc76029610020cbd6da2a6c942dea1ef504fa837d417ea0c7d051b824dc3fee0c0f066f85afc3f7e0b010640826f57d099b258400832f5b68ad985054c85a643d32099905ab87d5c2cee0977071785cbc135ed104ee92c5ee51a499d258f5782afcac72834504676349615920d35059a85acdb68a09c5054ea7894152a17d7041b827dc17ee0e2f066f82b7c3fbe093f0727a22e593b21f1505a2826d4cd261fef47e29728c5ff19e258400834d4166adb45511285a043d020d110b2b838dc156e17b764ecb96e43e2a1ec305a285ad4136a16d73dc29728d244a096147e264897b68a58e94d8268897b68a95055e1285bd56849bc25869ab2765cb720dc30fe1826d59c8a5ae9063b6d096126e1ff7060785afc3f7ea284e212c23b5c04a8fc5064c85d5c3cee0d2f0f97836bc14de0dcf6722824441b3a178ef012c32543fae0df7049785b7c107e0d3f0bb7b391412220d9d04a763f17de8a1fe1050882445fb8a87c5043f82ffd6b8987c5f9e285bd41c6e080f0b9782b7c3d7e0b4f06ceab113e78bb5c50bce82adc3e1e09af0fef85afd338a0ccefee2c34443cae1f57041b824dc2d6e1fb706ab836759c89b5c5e462ba7142f62165704bb82fdc181e088f04c7829dd338b0d9d46227a7161802174106fd8201c120e0bfb06038341c138e0c2705d382a5c1a8e1f97050b88af5018a0c9d7fa282cd4197a16b36da2b2b141c260b130b6787c7c3e2a2ed717829bd742f3e0af1300a72b16166adb450f8a8bb5c5e0aecc507178337c1c9e1fef64ec9bd7461bec4c5054f7b316100284c50b4087a0412ae16d764ec9bd7461be09d76262d020c147584c58400b6d152a0ae28506c09d27ceff2c9d8e462c284c2f6e1e8f0637824fc3f7e0dff0f6783675e88980c5eda29192bfe8b1eaf055f827fcac72c9d8f7a2f6d1411de1f6f04e782fbc16ee0cd70b7782b5c1bde17770f7782dbc153ade84eda2c26dc191e17af061f836fc2dfe1fff0476834d5028a0bb551a2c2a759c89c345bcf98b59b068b0d9d64ec7f516153a08ed4cc2a751610020d35065e83064143281450f7a827d41bea0bf5049b87fdc181e16df0b5f836fc3f7e0b010640826f468020d8b04cda4513a28b09c556fc64517110a0a9d072668516153ad984e0a2c5bd5028b0a9d6cc2b96e37c8bae456cc285dbb3c8b0dcf05119d83b5c8b17b972dc7391618020d35055e82514168a174551228366417321799046b835dc165e0baf06e785f3dc48ad2450488b31142f1dd245859a87c5416f1e245b44f82cd3448b84455622bb115b88acc4504a777117208acc454a227b117988a0d56d622c2d3d988b66b964ec63117208af445ca229e90c1bc6c9d8ca22c7b3c14ee0acf0667b8a13088b178964ec8370c3d860de315018deedab0ae04550229026c1222904585f7a4e13c08b1edf54ec68116180216c90f59bae15a70a0d950fca85fdc147e0aa90bb78207c798e0ddf15e38921ce6d231fb06188271c614e0bfb066c89b5bd70b0abd0f5987c4c1b1e0bef05ce8d89ba70bc38549c2c27bc2eee1eef6f4270e16180216c9059a822656b0a16710f38826a4151e0b9d337282d236b0b5da77be8756161802094106db821dc15ae1ed704888c49c94b5d9858511b2763330b0801069a832f5c50ade850f7a827d41bea0bf5058083204137a1f6f0ba2afa17690a16b2ef42c2cd593b20dc30f619097461be0a230fc7828ec1276e5b9044a8362c1096094506f182f6c165608991bdd833bc173a398b3ed39c664c98e0aeef142c5ee5450bf0850400832f42d66beb90f7a827d41bea0bf5058083204137ab485c4429d90c13360b9b06c58212c2ef61fdb0bdd87cf4117a0c1304098342c5b2588858f619765be10b0d35059a82514168a16b504da87c55160a87055e948370c3d860de3212e8deed6e0a5da75fe86dc16109e174f3b2e8921cb946ab051a4361c16183efb05bdc29728db60b765d4d82e9b4573f2ab058b64b17c416698b0584b0b8c14a1727a4306f19d15bc60b0ac90b59af4a41b8630df051d824ec93d20d8b042582f6c165608fb045e9c3bc808d95058400832f417020c99054c85a643d3209990fab859dc12ee092f0b97826bc2f5ed105863783404110217bd054ea65e4139ee3f904b0834d4166a1f155e0282514168a16b504da82f3cc5b253592e519ee141bf60807048382fec180e0d0704e38309c174e1f97050b8bc145dae6f5d0fe7b8ee415e20a24de02cd97415920d35595882e3cf486d8050f6496b2557f208f105ed8352414920d8b0f7285f2c1611d805869a94d64120e0d07050b8bb5cec92e3b92d64bd1e5b172abf905ed85f6c3fb60d8b0bc58212c12560deb0b4d8216c1ab60abb053d85dec3e960b6b04ad822ec2df60b9b3d49abde4ae764dfcd5fcc5acc3e7a08bd18a1979241a16175d6abc78fe6166a17d30f8ab37e563f20b8f066282e75dbf38db956fcc2e756b71cdf98b64834d4166a094505a282f3cecba7b852e51a9b458be2b9f98f71838f41b6216b11a43835442dda3f2772686c7e61a6a0b350b9882715f9f2f4f9055a82f943dca1fcf0617a15e595f20bdb0bed9d21411e21f5d06c585e2c3eb61f4b065582dac2db61eed0f34933a45ebe0e50e57cdd9250af2a47905ed87f6c1b16084b0435b76e43d86af78fe7cc8af41c8e0d4705fd8301c138e0807060b93e13e9f30d353b24b8ee4b592d8b941bc87b0d2ef20bdb0bed8362c2f16092b0fad85dec3e960cab05b585b6c3ddacf790fe7abde4e90a08f10fae83554a6462f5f6e3c6bde798f26f62e7bcc34d415e2b279188b82955b7719779869a8d90c62863d7d19db8362c155e08af0ba5835ac62220aed795c90574a70a765d28ae82f3c3f9e0c55377460de62d66642d04098304d8af2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd35055eb6d143dca0be5262187d7c2f3e0dd32e8e92474457a09c705e39a81417f60c0706998314c3d4e1fe705cb85e9c2dfa09b93d8e69b561a6a0b35055e87acdb68a096129ac8284415620dfb04038241c17f60c0706838261c154e0ba705f382a5c18ae0d470fcb8285d66aa2f050f7282f943ebeb7550bcf653561a6a0b35055e87acdb68aab550f7282f943ebe179f7a5c94d6414220dfb04038241c17f60c0706838261c154e0ba705f382a5c18ae0d470fcb8285c457a2f055baae725418a608530b7e833cc13720a3524c17ed56166adb450b67927641132adf8d5aac3675e6aa096159aa7cd57b68a82b8d9aac20048f8a08bd0f9e9f69c17ba092b3d728362c1056099b06a48252419e21fed0bc082e841299d555869a82cd5b68a094505a285d14176a16b504da87c7c1bdea4650f8abec1312abd1550476b0a951e29d1558bc4a19542f62165704bb82fdc181e088f06c7bf15411da0b354ea282255ccaa96550bdca9e932cab8a550bbb7995612c209113efe85ddb0cab0b350be982255e4aa0c6f049f87efc1bfe8254c52af8e55cb71f255859a82265b8aa179d04d787f7c2d7e8255fb8abf1561a6a0bb551b2771561a6adb45682a823b528aa094505daa8d95472a16eeca2ac2cd5b68a84556a728273b08aba8554c2a82dbc2ddefeb8cc2ac2cd5b68ac814d42af6d14146e1ff7066f82afdfa89d055869a832f42e8a9b9506da8288d5f2a0c7d051b8337c157e9764d7cac2004197afb957dd282a642d320b570b3b838bc18f2470916567ee563d5efba4ddcac2ab415dac394cdcac34d52f4a0cb70f5782afd342a08ed0f9a82ad51951e395864ea6e93472b091156fc70e561a6abc950672836d43e6a0ab572ca832dc3d5e0abf04ff823b4aff20a9d6d2c79657932a17d707178337c1c7e8f15059a85e241132fba5570a7265610020cbd6da2bda543dea09f506fa82fd418fa0a370ffb85efc3f7e0b010640826f411da0a9d5f427da561002e6950b4082edd2229e695e34aa0455ee29c695859ab6d141426ea950bc4822650a29ea95869a82cd5b68a16cf0bf287b9417ca0def0faf85e7c138a4f03176b93d8b792b9c15468aae253392b0b35055e87acdb68a17330b698274c19e616fd046a87e8c15ea080b1bf29e733712b0b35678a85dd43eea22bd06a38301c100e909505dba3c53212b0cbd6da2823b51e2a66b50fde8284c2d1e16cf2fcb94d659b81cf15db8aa3c5611da8ca4fb8afee957d71b715859a832f42d66db450fde8284c1c260d130539859cc176e168f0fd985b3cb72e08ed06ce97e5c3d861f1504e291594a6b21fe106fd82fec190e467964bc9cd2415918d15859ab6d142f120899044aba45414260bb7428ad6e5c3d860a2306f792764cac9e915840082b25c22a16810f4082ca42e529115fdd2a5393c22b9a154bd2bf855022b08ed5dd27f857b68aae155f5c87fdc3f7efd44d70ac2b242d66db45054a85a543d2a099504fb8337c127e0bc90bd9831cccb3e0b6ecd0ac2b242d661f9d042e85c3c3d5e0abf06ff823b42e7a563922f8b27642dde0c9d0488a6e93382b0d35059ab6d1410320c19050c83864196a1eb5440a87abc157e09ff06ff8233c112a08ed50a285bbd902b091168a262056159216b37bf287a54132a17d704fb838bc19be0e3f049f85ecc18e60e4f6da2a2725f74a0b6efbf2c2cd4197a16b36da2b9794193a95e50fde821f414260e13058982edc2d1e3bc1049582cac1b16084b0f7587e2c4cae08ed24ae837bc93b209c527818bb5c82baf2b9047c9457410b20e250bcf65796173aa5e4f2f2ea7958bc9a5e58476b0a938bcbf9e54a72bcb93f3cb080174f285a043d02fba4f4f2c288d89c9a9e5865e85acc3f7a087d05098384c16260bb70b4785b3c7782092b05958362c109617ab0f758266c3f160b35044a823b58dca0a23054e9e67b8dcb0b356da2837bc93b209c527819e7cc5dae0cc92e8c9e103e5cb0801056482cd4197a9765054c85a642cee0b8f0f948225412560d8b0ba585eac1ad6c0e50511831e3a9cb62d968a265396100216810f40afae389cb08015c72826052ec9b8e58564832f43e52092b06c585d2c2f560d6b4872831f52ec990e5e7b28855d7d72c0e5859ab6d1418de6ee904e798b64179e09c5213d73d9610020cbd4bb282a642d320c78cbb2c23b53a89e765869a85cbc15be1ebf043fa6d94176ad7a4cdb2e8d95af49eb65864c85d5c11ae0d77069787cbc175e9e450bdcafae346cb0d35059a82514168a17450fa2822d42d6a09b54ab28373c11da8ca50b8aa6a232acb0c0150b282d042f62165704bb82fdc181e0d8f0bbb82cd411da8ca5672285e242e2a0911064ebda9342cb0ac9059a85acdb68aca650f4a826542fae083704fb838bc19be0adf0fef824fc179217b3063982dbc3fde08ed0f8a9728d194a178932cf72997e4ca08ed45527c99724ca0a370476b6a9324cbc26506888795d10c9c265859ab91941c6e0ab70bdb8335c2dae1f156da2823b5ba4a7b852e5182445b609e465e232a919612c2c424e232c2cd550ca1f15044a8855c16ee08ed43526a197e0ca1e8f4432c23b54689f065f032823bc11da81516e9278197bf4a1f0f0f77bf694193a08ed672277e97b68ab7a505bb87ddcb946d7510476b74936f4b08ed575275e9611dac144cbd2c23b4153a80a4d3d2c25dc181e17777dd2c23b54289bba585ab838bd2a099ba58b6482cd42f72fda50bd887aa42cae097705fb8223c11dac6a504e2bda93fb4bf5a5064a87f5c1bee092f0b6f820fd1b4b08ed73527d6962e6208ed465285e25f34a1eaf055f958e5ee71f9a5856485acdb68aa1a5054a85a543d2a09950beb827dc1c5e0cdf0fefb51e3434b8aa57f52828dd5549fea5ef5282515fd71dea5c75282adc3e1eaea5854eb3915cb718ea5eda2bb7e3ed4b16c96da2826a5868a1776f352e8d14153abe44e352c5e250d4b8ca506ce85b7d9549daa58b7a87cbc2dbeaaa5854ebca93954bce455f2262a9616ae9504f952f6d14126e) (ReplayFast.packedGroup 3 0x34d5d86a0c950feb837dc125e16df041f834fd346a0bb546d2668d7d86a0c950feb837dc125e16df041f834fd1b4aec35064a87f5c125e0b2f0f6f820fc1a7e9764f61afd0d41b5e0a6f7e2abad93e86bc4350fab820dc126e16b70fdba0953886be765065e85acd12aa1fbd043e8284c1c260d130539859cc176e168f04c782ffdaaaa1731069aacf5410320e1906da8b2b42d9e092b05958362c10961f8b5dea8258587aa49d9047682a74f8b9bbd5859a8225411da0a9d059ab6d1492bad14506f76cf5707aa0cff5dca835fc3eda5d00e1eac288c93b183d58bb699ad43d865d0106bf82cd414460def0f8a82715f6aa0d9d4a6aa9b55d3aab35537c28262cf5ca0d8b05ee95623d3ab))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b36 : f 36 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [73, 85, 86, 97, 106, 113, 128, 145, 175, 200, 212, 215, 249] := by
    by_contra hno
    have : (neg 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 73 : Nat) ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 175 ||| 2 ^ 200 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h73, h85, h86, h97, h106, h113, h128, h145, h175, h200, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b36 b42 b43 b48 b53 b56 b64 b72 b87 b100 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2ce04ce806703a761a9c029d0e4e024ee009c1f1d038e0ffec1ff80ffa1bfc0bfde03fc1dfd0d8e018ec1a38123a011c0e1dc1bf80bfa041c081d81fb06fb417d83bdbe09fc01fd02f600f6c3dd81dda0aec1efdc09d801da0f6c0b6d83bf075b412d802dbc1cd80cda026c1c6d81bf021b41f583b5b836b06bf41358035b0d560556872b032b7e04ac08ad00560f96c1e580e5a0afc02fdc0a58125a012c1e2d838b018b41458045bc3858185a042c002d87f306f341798079b8773073f41b98139b00e6036682b300b37c3998099a00cc1f4d81d302d343a9819fb813f029340898009b03c60dc682e3076378363026343d181d1b0d4605468123022370046047e803f03c36030c090d0fbe0706fe020c1c0d06060406c00183fea1bf40f7dc07e83bea0df405f5827d007d43de80debc15e819ea08f400f587dd03dd40ee836eb82dd00dd43ae80aeb04ba03be86df005d7c3ce80cea1c740c7582df021d400e80f6b86ed02ed4076806fb0eda06da816d026d7806d03ad40d68356b055a0ebe832d012d706be045a802d07cd60f3407350d9a019afc3a681a6a0534057d825f024d402683c6b805f038d40c68146b011a0e1a830d010d7820d07f540fa837ab05ea01ea879f007570f6a076a81b506b560ad402d50e6a066af8135023541cf801ab033e053e87d503d5703aa013e86d502d5603540d5504aa0f2af072a032a8295009561c540c55022a042ae00541f9503ca0dcac38f818fa047c0b95fe03941d9506ca02cac1328032a1e940e95c0d28352a0a94087d80a50725400f8192bc0928012a1f140f1581c506c543f78162b80c5074541a28122b010a0e0a83ef01ef7c1828082a0814001587f906ef41fc80fcb86f902f9407c81bcb00f20f7283b901b9786b900b9439c8177b0472007287d903d9703b205b280d9075960d64096500b20f32fc07781cca06641dbd82990099438c818cb81190219400c83f4b07d203d286e900e97836f076941b480b4b04d200d287a903a97035202de86a902a9602a409bd0e520652f806f012941148014b0f92079281c906c9705920192874903496052401250f120712f03120512870903096042408250f5e07e2e07c41bc505e2075ec07883b8a0dc405c5fc13883d8a1ac40ac580b1073141988098b8231003141e880e8b0da205a280d10751783510151412881c8b03220522809107117035e0d5e82af00af60c44084500220fc2f83e101e1437083b0b02c200c287a1072f70742034282a100a161c840c8502420782f03820d8282c107416050401050f020702e0cbc06050e020602c1008000a04bc1ff9f81fe06fe417f007f30efc06fc827e007e7045e0f7c83be01be61af80af9017c0e7cf067c027c823e07de607781b7905bc005ee1f3c0d7904bc00bcc1cf00cf20a781c79f003c0fdc83ee01ee61bb803b90edc06dce09b801b90f5c079ec1d700d721ab8073de02b81cb9025c045cc0170367a1f380f39c0e70367203381d39834e014e41273fc3c701c7206380a39808e070e418701073800e06f64167807b30eec06ec817602767807607b641db00db3019e0e9e834f00b670e6c029e83360136608d800d90fac07acf81d606d6416b0127b01ac0eac83560156704ac00ac87960396606580a59012c009ef062c022c8216001661f981e3d0dcc05cce1d98059904cc00ccc3d301c7a063c0699f86a602a640530147b024c011e870f002670f8c078c81c606c6603181d19068c050cf010c0e0c83060106608180c3d0ff407f4e1be8043d041e02f4c13d003d20ee81ce9f0474007487da03da60e680669001e0534e1fdc0fdd03ee0deec17b83b5205a81ea9e06a80aa901540e54c195007ba04a808a9c01503e5207281b2982ca0777406503a53f834a014a4125002530f140714818a028a70e140614810a020a600281fc907e403e4f0de405e480f2037761dc80dc902e404e4e01c805dd0f640764c0d9035920ac802c9f0e64066481320232600c81f4907a403a4e1b480b4901a402a4c129002921e480e49e06480a4901240e24c1890109200481f89c1f100f121b8803898762036240b101313f00c40f4483a200a261c880489044404eee01dc1edd0f840384c3a101a1205080909e1e0806090504076ec0db835ba1c080c09c081010121ff00ff181fc06fc417e007e3e0df005f100f80778c0de015e202f01cf1c19e009e20adc1f7183dc01dc436e006e3c1ae00ae202dc0171879c039c40ce014e38737009c419b818e302380438801c7f0fd807d8813701ec61bb00bb101d80ed8e05b009b1046e0f58c1d600d6200dc1f5de1ab00ab101580e58c1960096208b00f5dc0eb83e620f30073186cc02cc406603a63e0d30053100980f18c1c600c620a300231c386018620430083187f403f440fa037a3c17a007a21dd00dd181740274403a03da383b401b4435a036bb05680168873403347e04d008d10fa807a8c0ea036a20b501d51c1aa00aa20950015187940194414a004a3c08a010a200501f9183e401e443720172380e4076441b200b2305ae01ae875703a47c0d2001221f100f1181c406c44162006238744034440a20122300880f088384018478284008443820182306ae000883f801f870df005f080f8077860de005e104f000f0fe055c1ee107700370c35c015c202e01ce1c19c009c208e000e187d801d8436c016c3c06c01ac201601e6183180118410c000c3825707e8402b83cbb03d00dd080e807687c1b400b4209a001a187a803a841cb8054381280228401403e430790039086c802c8780c8074841a400a430490032e8297004870f1007108188028861c200c2102100410fc00403f820fc0025d86f002f0407803b83837001704138038bb062e022e80b0021778017023043f381f3b0fa00da081e702d0701a00dce8750035060540094105ce00a0f8790039040c80148301200e20801003e0703c00dc080e702e0603801d8102c004c0f00c00f4083a001a060a8002810ece0380e1b0005010f000100c080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdd05a183f241b6a109587b4838841e99171587de839cc1c060a6307be837cc16860fdd04364585619960eba8d0ac2d241f7a0e73041e832b41f920f6b067583b2c17960dfb07a383df41be60d03046e830b235cb08930972c298c1be51ce585ea8321229cb0db506254639616ba09bc8872c2d2412ea0fc90a5283f5434ca0bbc8ab2c7e941f79196585a183df222cb0f5d07e4479961f46166586298222a34cb0fbd06898222c1666090304514419621220e968fd2c2eb411260b43070183df23b4b0fbd07398324c152609e305f187512354b0b4905de82aa4109114a585a4839cc1ad60e47086c83f22364b1b4904a444c9616960acb06e583d2c1d960bcb05438351c1ff61c988e12c32743389142587a58272c19f61fc5864e84ee4177a13c585ae87716348a0dbc8ae2c3274330919c585a4839cc27720bbd06de82d74107a0fdd0c62c3f241be60ceb05e583d1a368b1789020044d1620020dfa8ea2c3df41f460df28ca2c33ac1fba0bcb07a3837ca348b0b490739835ac1c8e19b907e44411608020da1043083c02370b1ee1054044e1608020fa104d083c02330b0b49073982d2c15960f4b076582dec1ed60d4709dc82ef41b7a15b907e444c1617d208190594454161f160ff48c82c31541ae9110585ae8781617160df28b02c227417791a0587e4821c410911c0582008327410920f89063883bc41e011bf985bd83d2c1df612e90cbc467e61c2e0bf888fcc2dec19f60f4b04e583bec1c8e0d870e4c463e617620d48887cc3e241cd20dbc8bbcc28041ff20bf9066c836e41501197987de823ec19f60ecb04e58346c1b0e08f9067c82a4c192608c30ddcc220c1ef913b9864e83d74177915b985ae866e6187a0df288dcc36ac26711eb9820082d241df60dfb07fd83d2c1d960bcb055583dac1b9613398518838c416220f110c74444e608020fbd05a583bec1c8e1c9904c383b2c1a360cf9047c83e6410b20f01059c83df233b30b7b067d83d2c13960efb07238361c25d21c988c6cc3274177910d9856e837ca3eb30f4906ba83fa418320b288eacc3d641ff115598692835d232b30b5d0445445661f7a0e7306f183f8c24b30f7d0e2cc37cc1bf60ecb06a344166169209750774827a41f91139986b583dac19d60f4b076582f2c150e0dfb07a3872661f7a0e7305498324c18c60e630d8cc3df41dc60df28e8cc3d2c1c360cf88c8cc25d415aa0b9907fa83b6c1bb60f4b076583bec1a3612e905bc45fa62ad209868df4c4ba427d316d1076d477a6137a15e9841e83f2233d30f4b066583c6c1d361ae985028221225d30fbd049184b2229d30ccb045d463a61f920f51078047da628120efa8bb4c2dec30120cfa89b4c35d4146a08688ab4c3b2c148d1969885883a1222d309cb067d479a61d9608fa8b34c2de41b820cf88934c35d41a4a0ff88a34c3bb41751186987b882ca220d30b4b06e583d2c17960a8707fd85b822b530a010a8083d222353097308b8829cc18e60d530e54c3f4c181514a984a483e9c1cce08270453825dc1cee10f08e94c10041f7a0d39049c83df41e020ffb0914c2f2c1b951c29820083ef41e020b4b06e583d2c17960c2b070d83fec14c20f7d042c833e22d930f7104788440225930b2307be47326144a0d748a64c3d2412920d49050482dc416511b49870482ca226930f4b0543475261eda0bec8aa4c25441d6119498200825d41bd20ff5076d8376c1e960ecb05a58346c11f2178985d0831841e011389894482de41c360d1b07a583b2c1df609870b7044a2608021d090b7083bec1ff60f4b05e58386c1b9612088e84c1004150e098707a583b2c16960d1b0904c3c04170208f88a04c3d2c16f5180987a58272c1df60d870b7046fc615b20cd9020183ee4150119f185ed82a4c13960d868b78c3f1c1c4e08270493821dc16ee10f188b8831ca3ee31171053945dc622e20b8c8db8c361c1fea09cb05ed455c616520dd10c08445c61aea097306a58252c18151271843e8100c27a210708c38c209c154d107187a4835d410fa04030918832dc156e0ed105138249c1662099705b382944130a1be08c58c2a1c152510b1866583a6a3e631891054045cc61e920d75055383a9c104e0a2704b38325c1652093505c2448c61402087d07ac8236420630a810fe8c100c1e4e08a7075b44f46154e1dd18413822da2ba3093506224674614ea0b2888e8c38041b211ed187be85b461e960efa8d68c2d2c1e960c2a8e68c2214190a096306c8443462bc214508fa8c62042ea30a0107a4822dc156e0eb704138249c114e0aa707d382d9c1e4e16908a28c28041e920c17070b8245c104e0927059383f1c12ce09a7053385a461502094906a48230428211491860b82fe231230fc70848c209c182d1f118960821f22e230a0107a4822dc156e0eb704138249c114e0aa707d382d9c1e4e12608a08c2dc43f41181187a4835d412ce0e970df0c2ca414ea0cc48ef0c209c1d2d15e1860b86304104e09668f70c3024165116e18fb083ef235c30bf9066082a84150114e187dc8100a31c30d6d084044386150e0c928fb0c324c152609e3043183df23ac30eb905fc45586154e082707e3445861f7a0e23069183df234c30dd105944498612920d49054082dc410a21fa18594823a416611ba185a4839cc1b3a0b9d04de4668616920e730779827cc1f911aa185a4821fc17be0fc88a50c3d241d620ab1072882b4416511b2187e38389c104e0927055383e9c16ce094906a483d241d620ab107d4823a416511fc187368258c15251bc18500821f43882082707e38259c116e0a810c6084b061ff21cc1855185306194604028c60c28041e920e17048b8249c164e09a70533825241a9208a1060482cc41f520b288e20c28041f4e0c1704a483fe41df20ca30550866041501158185938245a3303087d07e383c9c104e08a7060b83adc1ff2188185518100a21030a0107a482ac41d6209d105e88540618a20e510880c2a0416520e27049382d9a24030a0107a48304414220b308800c3b2c1ed5) (ReplayFast.packedGroup 6 0xc55042a82cbc163e0ba1067c4476e0802135b058f8636c1b5a0bc1049083de231b7087d05ee820cc18e60bc308b644d6e19461eec8eadc28041aea0a23097482c7c10aa0bf90650853f238b7097506ba821f41f8a0b1f076882154398214fc8ecdc5bf43eb20fbf059885d8c242613230c8585a4c3616171b07a582a1c3635171b8e4983d2236370b4907a4835d41f7a0e7304b9848ac34d60be304f1837cc1efa0dd107688282c1f460b290794824d41f920d6b07a58231c2cd61da5051184ba4163e08550f768305c1c2e08270493825dc1eae0c0b08b8839d41719166b85ae840aa34d70b490f55846ac137a0add07e482dac11d60ccb04e583aec167609cd07d6446ae17ba17ca8f55c25d41aea0e7306f983f7437a60f4b0483844ac1f8a0b1f042a83274165e10d10c59444ae1f7a1da504498380c1ac5122b87a483d1c17960ceb0821440ae12ea0af50b3245f2e08020b4907a4825d41aea0fbd064e82cbc18aa10d10e9983e8c1efa0e4308c582ca41e520fc905b583dac11d60ccb07658272c1d760acb059d82734175a0b4305a68324c1e020fc5074082c7c37820ed109184462e1e920ad10474825241f4e0827066b820dc1c6e0ecd04768247236170f4906fd83b2c1ed610428c85c35d41ce6083d0b6983274165e0c55086886f4c1e960907054386bcc13f60dfb066583b2c1d760d3b06a38674a35e7040104ba83ef410fa0e730c5982f8c13c60df307be83b44128e0b47050185d44199609cb020182fac1c760ebb059d820cc139a0dad07a6838841ed20f35065a8237c16120c7904a48205434260fa68c59c3ef43a660d6305018380c24660c928e99c2c4c11260a230974848cc163e1a33846c83fe224670975043e83f14163e0ed10f7685d4429811bd38739824ec15760e470ce9c27341be60be307d645b4e29a60efb07a582dec31c914d38200825d41f7a0b5d04de82dec1ef6194307a58332c13c60deb051d824ec15760cc707be827341f460c530da1836b237270e2107b444e4e14ae0e5704138289c16ae0d770bb845a4e1e920b7b07a58724e1ad610428a49c39cc1df60dfb07a583b2c16f60f6b06a382ef421b21aa08889c2a1c34fa0f4b0a524684e104e0a568909c25d41aea0de905fa84164165e0d6b07b5833ac1e960ecb05e582a1c1bf60f470ed28288c25d20b1f062a83b4421a21eec8bb1c25d41ce60f1d099183bd417ea105906b582dac1ed608eb067583d2c19960ecb04e582f2c180e0a87046383aec1bf60b3b07a3827343b4a156508b084ba417c609e30451837cc16ba1d7c8991c2d241e920fbd0bc18750c13c60dd1059483ca42a860b7b07bd83d2c19960d6b06f5828ec12760abb077d8331c1f9209cd07be820f41f460dad05ae8100412ea0c530da1c222c16ea10948ea1c650c2a870b5d05de4650e1e920b7b07a5835ac12760abb04e683eb4107a10438d5083ca434c1178387398640c39060b7b07a5824ec15760e4704e683eb41fba0df28e41c39cc177a0dbd07ee820f41be60f4705e5833ac2a070f5d0d504640e16920f49073982f8c1be60dd1072383d1c16520f4b05e583ca416f60ceb07e4820f41b7919fd84ba83f8c136a0d448b7ec2efc18fe0fdf0e7ec7d6431c114fd85008259c16ce082704938305c1c4e11cc8ebec3ef41f46169d0549445f61c8e0df28f3ec41641b79167d86658251a34fb0a8706c383d2c13960d6b067d84164177917bd87e883efa377b0d7506c687d64176619bd8e668259a237b097f0a5e47af612ea0bf5082c854f419251cbd844482f92297b0a01063f8507415020fc704138305c3dd91d3d87a5831aa2a7b134906b5464f628120dbc889ec6d343c7b0dbd05de820f42c99123d850082a9c134e0827049383f1c1c2e11cc8deec28041aea087d047e8236433020ff905408385c122e1c5d04288249c164e0f8304d3829dc2199135d843e848c408060ff90848822da3cbb0b7b0543826f4195a08928e2ec2804182e0a17070b8209c144e092707e38325c134e0a81042883d643259169d84818222a353b0a01043e825cc283a0a8107e38209c182e0fb7043b83fe417f2123105ac82364104616f1043982fcc19a5141d87a4825cc10a20f5907fc8285c25da0a2706aa82354192e0b848f76c3fe417f209b9091844bb614020c17070b8209c124e0fc704b38269c2259136d88b083bec1e960b7b0b02445b611da0e1c8f36c280416c20ce107ef831fc12fe0b0f0836c2a043f5b0fc7071383c9c104e09270453821dc16ee0eb70a5645ab622c20a9d077d85024177914ad843e825cc2de21171041982f4c14e604030a96c354c1815192d8d66835d2225b0a810fac8214416611a2d8500821f412e60d9305c98217c10e60877053b8209c164e0fc7048b847363ab20a808f66c2a041db204028d66c3114161a0b308e66c209c10ed14cd8fac82cc2319b085506ba4433616620d8d053945d361dc20b2e8da6c39cc16f60cfb07a58272c1c8e0d870d724593616920e73046e833743189144d85a483ef4137a0cdd07e4835ac16d60f6b07a58332c1d960c07054383aec1bf6089308b08380c105a08a305a1826b2361b0fbd0f0682d0c201a09ad0b0a82daa3c1b0fbd07be8228c13f60d3306658371c1895100d87de82d0c1a861fb50625826ec13960bc68cfac3ef415760efb0cb2826b235eb0b4904ba839cc137a0bbd07ee820f4155a0df305318224c150e0e8707a58332c1ad608bb066383f24185a0fd5083ac2bb411151fb585a483374105a0fc906b4826b22b6b0e7305ae837ca236b0e7304de820f4195a0e2d079d822ec19760f4b06658272c1ad60e47050383b1c21ca0df2889ac3d2c1e760d5d0d1ac26f4195a0c2c8e1ac2d241ce60d6b0723837cc11ba09bd041e832b41f920c2d0754832ec11161ad584e583b1a25ab0d43062547356169209750739835ac1bd60a3b055d83bec1c8e1715044983a1c19960eeb045d876541be608dd04de82ef4125a083d07e483f5428d11d95820082d2412ea0fbd07ee826f410da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdfb07658351c1be608dd09b64a78614020f4904d8836c41c920f8e9b70c20f44dc30d5d04de4eb8672c20d030481844d4217d3ce1843e83f1c1e4e16f104138229c182e0eb705fc8bd86104604029bb0c21f412ce0b6704738209c124e08a7043b82adc1eee14be9cb0c3ef41efa08a3077d83d2c180d2e61869e82ca26cc308550f36499861aba09bd05de83f74107a0f1d1cc0874fc6b420b1e9c30c395c1029286187a4822dc196e0ab704138289c124e0aa706f382d9c64020b290784833a26b4315591cd0496861c960c0a9cd0c35d410aa26a1046783cfc19de0a7f0f3649a8645420def07f78287c7e4122a1843e825cc14fe20a107fe82e4c171e0fcf18804828618fe3f218500835d410fa09731a10832641d320baf05b78a2041ff20bd3060b8285c122e0827051382c9c12ee0c97053b8302c22e20d3505398322c1f09342187ef83a7c1e7e0d751de08d40424020a190e1283bda4f83087705394ef06119e11cf16e08f00247830fd704938385a5b830a0107de825cc16a22b811720822041eb20ff9060b8245c104e0b2704bb829dc22e20a7304298ad041e960a8704498380c1efa0e4309ae8354c76830bd306054ad0616920e7306b5837ac14760abb0723873541f920df30bef83aa435dd2e4185a483d2478820893054383d2c1ad63f809e20c2d241e920e730531837cc1e8e0bcb06758fe061f920f2905948280415a2106c95c0c28047a0216f107fc82fe41eb20ca105404e60616920963044982a1c1e960d6b072383f2435ea0e910e6a4ca06116e1e2f04138352c10ee0c729240c3ddc114e08e69440c28041aea087d064c82a6416de0def07f78287c1bf208551e80c305c38ee09169a80c269c331e092704dc867e26203087d04b98364c345a0873075c829dc2b020bf89900c7d6414a20b309e00c100416920fbd0739844f41e3a1b7f07a582d2c1ad60e4706f982374137a1af5041e873541f920ea90548847bc1e020f7d05608390c37ba135c8dbfc3ef4180e0a8704498380c14c60f7d072182d0c25be08bd0f37823641ff20c17048b8209c164e0977053b841bc18fe117105398354c355d12bf85138379c19d114bf8201845c42f1d10bf87398391c386a0df3046e846d23a7f0efb04fd837ec1e960ccb076582a1c17d60e3b075d83dac1a8e08930befc10041f7a0e730531837cc1fba1d9504de87ed41686186e896fc2d241ce609bd0a26836f43dee082d04b4826b4361a0ebb0b3e837ca22bf0fcd0dcf82ba420b20f6b0765837ec25d20b1f04a886f3c16611b9f86ba821f41e7a095107ef831fc369e0aa707538269c379e082705138249c163e0ad7045b825dc192e0dd7079b831dc25d20bcd077d83d2c22e20b7b0aa784fbc1b7a0be3041e8524a27df0b7b0a7782ef22bdf15c50cf7c6d1437f111ef87de8380c12061aef84498222c2cee0e868a77c3ef41ce6090705438224c1c0616ae89b7c3f243adf0f5d04de455be1816117106e9831ca3cdf087d020184d74269e08b68e37c3eb4135a186f861083d3220df0f4904b982d5411aa091f08de83ae417f21065066247abe144e0dd68b57c342c1ac51aaf843e825cc177a0f1d0f178100c11b20ff9060b8245c104e0b2704bb829dc205d1e2f84b9822dc156e08270493821dc16ee102f88b88302c17a60c728de7c269c331e123d049383ee433f111cf843e8259c16ce14fd04138249c182e0ab707fc82fe411b214e08da7c25442999134f841383ae42921154f878e87e3c14e6040304718354c14860c43062283cb4209f093506ee47e3e1e3a178f8419831ca371f0827049382a9c16ce1d9a8cc7c21f4154e09a704138249c116e0e170d198100a311f0e7506054423e1aea0b510a5b8288c25d20b1f042a869dc3eb21a0f0fdb82efa341f0fcd07a48244c1e7a0dd1076882ca4247a1eed052883ac41c2e0b6d049383f5a3def097507de839cc1126144d0701820b41efa156506a183aec13760ccb04e58251c178e14e506f9459de19960cc68d3bc259c21221d5a8e3bc209c164e0977053b843c23f6f0a0104a884adc19420bf9060b8385c104e092704b38269c3b3512b78a7e848f43b3514b78a1b864dc3b4a0a8704c383d2c1d960b4b068d843ea326f0e4706a383d2c1d960e1b0565843ea386f0f6d060e450de12ea0fbd07398639c17c609e307be8595c2dc21769043182a1c1d0e0f4b0665835ac1c8e08bb0663841641be608dd04de868d4107a0c830d5083f54111516578b0b8391c1e8e0f4b05e582dec150e0ceb082c8665c1b7a0bbd041e8540a332f0f1d0a738785c12ce0d6705b38239c104e0a2704938229c182e0877049b8389c186e0ab707bb841ea3c2f190b09154585e3b4a0a8707438361c1e960ccb04e582d2c1ad6093b055d8331c19f6105904e6873ec1e3a14e70c638642c2e3514e78dd3835d231cf0d75064987af4150e0e8706c383d2c199609cb05a5835ac1bd6093b055d8391c198e0cfb0e7d83c742b4e1ba7850c87094165d1da784f682ea22b4f0a0107a4837441da21ac70a538294410a211008a53c100414020b4907a4825d41ce60fcd0ae38209c1f8e0967054082ca41d020f29078083f24107a09bd0436823741c420df306da83da22b8f0913079e82a9c17ae0b6d075846b1e139a0fad041e85c6c318f096705b38239c104e0927045382d5c10ee0e27055b83ddc22e204010500825d41f7a087d0739825cc1da20a81074083c043c0e0fad05d683f74107a08bd05a6837cc35420f7d050583f5414060fa306058100c11160dd3042983eca3c0f0d7507de821f41ce6097305f18278c1be60f7d05058280c1f460c0b0201839d41ba60b8d07d98335410a619588e7dc36f41fba083d0889443ee1aea0fbd060a8315410aa0e9505ca82cbc163e08df072f86d1411f20cf9069c829641ef9107b8200828041aea0fbd043e845c438b61d5b0ed282a4c19260e4704a38351c168e09e307a58332c1d9609cb07be8386c1d760acb059d83b441406088304e682a0408060e8107808476c182a) (ReplayFast.packedGroup 6 0xb4904ba83ef41ce63fd9174c8346416320899068083d2c19f20f2b0435835ac1bd60a5b048d8346c19960ecb068383aac1bb6098707fa82a4c19260d6304c582e2c1fc60f0506ea82b941c620fc9066883fc41ed128798200839cc6bb23b3905b98c2e41d960fab068d82eec18f60dfb067c823e412320b3f14dcc25d41f7a0e7307be83e8c1cb20e83052c82a0c15260d8704e582f6c1fea0f0b07ea835c4386d30b984ba839cc1bb6098707fa82c2c15253b3987de839cc6fb22539073782bbc12fa23d8929cc3ef437f21ba11fec8a8e41e960e1b0543833e411060a92951cc3ef41ce60efb0723837cc6a122a2906ed8220c1d962039868d833e27fb30fbd0f688ba626fb30fbd073983b7c117e0e7d11ecc37cc5d322dd987a58391a6bb339d9059f8b36273b3040107de839cc1a320e6f0577833e41c360d1b07a583b2c1c8e09871a2c4b3661f7a0e730dfc86e845cb20f7d043182a4c54520a8707438261c1e960ccb0765824ec1c8e08bb068d837341be60cf9046e83a0c18592e59873983bec1bf60f4b076583b6c150e0d471a848d16625ca0a92922cc33e4110a0d1b050283b2c1c8a098706494de661e0e091b074388da257330fc302014ce6616d20dbc91ccc21f41f4e3e1912b88209c1b060837071b822dc6d320402974ccea6412e936998466823b416393a99870d83b6c120e0a87067c83fd415260b0506b14e26614020f49045b82adc1d6e082704938229c1f4e0b6707938352412920e0906848946670320b289c8cc302410620ce8988cc28042d920f489f0cc21f41f4e0e6704138229c116e0977073b845c418e611a906198100a70330b7105404a0661ad60b6b07a58332c16f60e7b051e836f277d30b090519852a267d30f53020148fa6171a0d3506054b7a61aea094907d38319c104e092704bb8eca41eae1171069a82e3275d331c902014aba614720f009974c20841e0122e9853d835ec1e9609cb070d82a1c190e23689874c2dec11f60cfb07a583b2c13960b07068d8361c46d308f90649825141025356986b582dac1e960ccb05bd839ec147a09bc9734c99a435393669871382a024cd317111ba44e9a60802094106ac4c9a615560a87051883ab41925346985b38249c1c4e0ab71204881a66e9211ce9fd4c25d412360d1b066583b2c16b60ddb17a448ea61a360ecb047d89b826b530401047c82e0416f129a99e1482ca2635309db05ed8faa6199609cb06838361c1ac60a929554c28841e0132a98b348100245530f4b06b54f2a6140208e106b0841b249530d0905404e2a61e9608c69454c23841ac20a809054c2e247e530bbd0f34839aa6e530ce105b082a027653097304bb8ed046411232986ba83054172a0faf07d88369272530b2912408302a625309910496484a61ce60abb0723837cc17c60fdd07d64a8a66a1212e90cf8488a6124e0d969e14c35d41466087504448205270530a0106ba821f4184a0ff905fc826e41d721ecc9de4c327410e213b907f683dec1996087a9ae4c259c165125c986ae8636273930f490982835d263930973073b83ddc2add2ec99964839ca6d930f99062c820d275930a15056a83fd265930b7b067d83d2c13960e4706c38c62271932409079387eb4114e0eb71ba44bd26106a0ff49ba4c730410f9274985a482a1c1b0e0f4b04e5835ac19f61de89aa4c24e414720bb49ca4c280410fa1bc107fc822043ea12e499824838b26c9317691304499263ac21eec9d24c739412e92a4987d38399c104e08a704bb839dc3ee1244984938269a70930d0f07a788c42609314e90743481261f7a0b7b067d83d2c13960efb06c38f42267130e73054383a1c1e960ccb07238331c11160df298c4cc2441125218985a483ef41ce60bbd05bd83dec19f60f4b06658272c1df60e47043d8331c1b0e12e9044982f8c13c6396106818240c3afa0ded07ce837ca7a130f7d04f18224a6a130b4904ba839cc1caa095507fa4842612ee0c0a9f04c34e41c720bb49b04c229412c9260990c88c02411de23109904c20dc1c6e08ed068e4b02611160aed06164902614020ae107b082a0260132a311b388dfc411de24709bf8c10041692097507de839cc19ea08ef08348b0c42dc20895070a82a1c1d0e0f4b06658201c108e0e470775822ec198e259106f98298c11ba09bd0445820f413a60fc91ac883c0456e20b391e284adc61f7a0c53057683df4346a0b4d0761495c61f4e0e6704138229c12ee0e771738c45c41f65367186b5888c41ce60d6b067583d2c17960a8707a38a24248e3040105a4825d41f7a1069161885b84150e0e8704c383d2c19960ecb06b5837ac157609c707758306c198e0d1b149883df413c6273107e483374137a0fdd17488298c1faa088b1ac883c0416720b790ed38294c1d220d589398c25d41f7a083d04de823745d220db51cc88312c158613889498c2d2410c62e311b7083f225c630cdd04de83f7441222e909518c3bec6522223187a58298c31612c31820082d2412ea259117488298c11ba0a9304de82a1c1d0e098706c3820f41e960ccb07658272c10560d6b046d83bec100e08470775822ec198e0e2b04ad82f6c1f920fd504458d6441e0226511b288278c169a2b51049983b0c1e7208b905da4ad4642a208b9076182394384a0aed0ed3830b411220aad19c84854613a60bb5079c83b0a6ca33c5107de4994612ea0fbd07fa83ccc58a23c51862983df258a3097504f182d3415da092d061682244155a239107618274c122a0b6519c8c25841a412391845c8709414a60a949ac8c2a443b4d259187ee89b8273230401046886e4c10d9219186de83f743c792e9187398ca441be616e109a48391a65230e73077d837ec1e960ecb05438351c51230c931848c2f8c1be5209185a4825d411ba09bd041e83f241faa16649988c6d1419f1231185a4839cc14463fe109748248c1df60dfb07a583b2c1e7608c706a3874fc17c60d130f1e837cc11ba09bd0f2e868d4342a0e2d0754841d27fc30fbd133082f8c13c60d131d70839cc22c2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe171c144f4763eb21080968ec35d412e60c17070b8209c124e097707ab845c447d1361d87de839cc15260c93068583e8c1c160bbd07be823ec1e860ecb0523822ca403b0efb07238769439320e9f04a885ef47bd933ed8543850941b0d3ded86ba83a7c11be0e5f058f898d41f6a0ab9061a82d64138a0c4511ea83a5a55db0d6308ac8256435d13ced874e82cba59db0bbd0d3e82dec1ef60a93064983d2c19960dbb077d8391c1876087b07b6810041f7a0e7310d683df41dc60df305318382c1bda0fed0720825324cdb040105a48344411520f0107e08362258db040105a48a734625a0b7b07bd823ec19f60f4b066583b2c13960d6b0695839ac13560fc90718828c414d20f91042083622435b0fbd078182c0c1bd936ad84b98295c12ee1ca905f24cab610fa2a491e56c2d4c1ea63ae89a56c3ef4696a0f4b05438311c15260c930559832cc16060f4313a64acb61cd6392c9996c4e4c1ae9232d820183d4c17652d2d8739835cc7369252d842083c02725b0b490e0286812625b0b49073982ef41b7a0b5d07ae869141e960aab05438c9a414620c9306b48a0b2705b0b530f174a0b61716281907e4480b614862f609fe6c39cc177a110506de49f36150e0d870d3e83d2c13960b5d07ae833ec3b8925cd856c82ee4080529cd820082d243d7224cd0e4c8391c1a8e0f4707a583b2c17960aab0565833ac267124cd820082d24150e0b8707a582f2c16960d6b08dc49d361f7a0e7307be896541df60b8b0c9e4b53610c60a630d8c495365c920a929ca6c3ef4167e1aa109a283df27c9b09c307e1827126c9b0b27077349936127a0b289d26c238c08052a4d84b9825dc19ee25a09e26c2d241aea0efb06fd83fec1e960ecb05e5824ac15d60f6b185c8372c16d2104507e482e44124a095110c6863e41751298d87e386e3c1c4d218d87d38319c104e092704b38269c16620b510ecd48a367daa0d6a9e46c3ef41c360a871246c23e411860c929446c3ef420b21ebd06b58230c4869370d8739895d4150e098707a583b2c1696093b151c8346c139a0af3067c8edd411f13e0d84ba839cc1ae60f7312fa82a4c150e0e8704c383d2c19960ecb05a5835ac11b60dbb077d8391c17560eeb043d8346c20b20cf9047c8a6e416ea211492fac25d41f7a0e7307d182c2c1a160f7d077d827ec1bf60ffb07a58332c1d960bcb05758386c1db60cdb07b58372c19f208f9082c89dd67c2a0ff49dbac10041f7a0c7d072c83c04104221291e72495d61f7a0e7305498324c54ea0c7d12ea82bcc1f160be312a24a9d61ce631a9183a8358c6a120ee304838b7641be52875849a82ca260eb0fbd07be8f7141df60a9307a58a8d2776b0f4906ba837441cea0b29049a82e326b6b0f7b1f54833ea736b0b4904ba839cc1a160f0b05498361c222609cb05ed833ec67320ff49e5ac9e9416912cb58f5783a9a696b0e4705a4839cc177a0dbd199a837cc294a0b6904858c2e42ad20ab2999ac39cc17160d8b064985fa41965253586ba83cf41aa208e306a6831141e5a0d350827498d61aea0825074f4a8d6120e0d62991ac35b412a20cb09e1ac25d41a2a0e15062f490d61e960e1b047c4a0d610fa097304898364c17260cfd0751821ca77ab0a0104a482d04149123d584138225a7bab0817074b829e4138925d587de8220c1f460cf9151c8fb561e960e1a976ac10041f7a0e730685893541a32081f067c837cc5bb20e1a926ac39cc6eaa08f9070d83d2c1c8e0e7f06f94dd5608020b4904ba83ef41ce608c304a28ce5419f20e1b048d83d2c19960d6b050d83c6c12760abb05838391c1d360d070409837cc14fa37950cd0832d416d20969065c824845b29379585a4833741352245906b14ce561f7a0883073f896525b2b0dad0416827324b2b0fbd092c839ca532b0ecb06fd4c65608020fbd054383a1c130e0d8707a58332c1d9609cb05a5835ac11b60efb072383bac1a360cfb067c823e437420d191df28b05416920fbd0739839fc422a0dc906f98f8245fca3dc4908ac56d47c2b040105a4826f416d20fc91aa483c0414820c4105d44b05616920fbd07398263c17920df31f0483df45fcb088305418e9924fcb244906334ef9612ea0e730425836d455ca09bc96f2c280436420ab105538269c104e092704b38319c6dcb09490a648242415012ae5868783d3c22ca0b489e72c2d2412ea0fbd07398ee9412aa0b75059f8a994150e098706c38f7141e960ecb04e5825f41ad60d1b067d833e43742088305418999410960db509b74999654723a6585ae8ce2254cb0b49073982a4c19260f8b187488ba46f321ba106658251c1be60d0b04de89e9616d20a3c9dd2c100412ea0fbd07398a1e419e60af306b9895146e4a1fc104b182a1c1d0e098706c383d2c19960ecb04e5822ec1a360bdb067c83fd41a320d05089c83e34109a0a2c9b92c2cfc1ce636c51ee28324c1716352511d4833e26a4b040105a4825d41f7a0d190dfc83df4137a0efb04fd837ec1ff60cdd07a58332c1d960bcb070d8356c1db60beb07b58372c11f20ff507e48db241e020821051083da27b8b040107de82a1c130e0f4b076583bec1a360f7d068c833e26d8b0b4904ba83ef410c60a93054383a1c130e0d8707a58332c1d9609cb049d82d6c11760d1b05ed8373419f20ff5074182964145a0ea9041a495161692097507de82cfc55f2097d050186fe46b0a0a8707438261c1b0e0f4b066583b2c13960dbb089c82d6c10f60d1b05ed833e41fea0e83052c82a0c106a0da90654870da6b0b040105a4825d41f7a0e7305498324c17460883063182c0c1e06098b05c5833e4137a0dbd070d8246c1a360f4b066583b2c16960d6b05cd8296c1f960c5b06ed83fd419aa0da907e48fea419da0ca507d282c944df20f0107408350412220a0106ba82c3c1e7e097f053f831fc1d3e0fbf04128afe4104e0fc71efc82c8415012bf985f38225c17b20c449efcc280410fa0fc7041b838dc116e0a8104768100c199a0833058e49be612720bf104f24abe60802) (ReplayFast.packedGroup 6 0xe031cb04b42e277215c505bd83dec11f60f4b066583b2c1ad60dbb043d838ac1cd60f6d1a694882e1ce60a9d1bf982dec53260f4b0a528444c1df60e470b568ff8a6fe70e73054e8bacc5fc52bf38200824041a0213b9047d83b2c1c560e6b07308fc0a63e708ef12e1487ce3eb232349f79c34e41ef92ef384ba891cc58e6227311798cbce1e2a25c29179c31fc79e70fdf13a94b3ce12ea0fbd0739832741eba087109dc8571467da0b7b07bd823ec1e960ccb0765835ac1b760efb0723821ec1c560e6b07b6876941fda34d3048182c5440920e0b1219489ce12de0eef1b194b1ce1a7e0bff1b19491ce12ea0fbd073983c746d660c9510a1810041f7a35b307918970c1a320b19172182de26b67040107398d24c1ae637930480834045f252eb386b98de4a6d67097507de839cc5c660e79073f823bc1eba087109dc8571467da0b7b07bd823ec1e960ccb0765835ac1b760efb043d838ac1cd60f6d1c818d34c17da0b1506418a48c48652e33873f8ca8a6c67097507398b78c11e60d731729823bc4ba60b151219c3ef4193a0f5d043884ee416f60f7b07a58332c1b76087b07c383db472060bed06418254a4ba713b905bd83dec11f60f4b066583b2c16960d6b06dd821ec1c560e6b07b6867bc69a70401064e83d7410e2392d105482fb41f0209c1073049d4e11be0b1f067783cfc161e08cf053f825fc3cda29529ca9c233c3cd92953851987eb457463d0114314b94e0802097507de82a74192a3793068c82c6412020d0117c983c8c16f23335068d879a41b792f939f0984ee26f270b4904ba839cc53260dbd05de8d2b410960da908b084fa41fe92993873982dec11f60cfb07a583b2c13960efb05238361c22c20cb304c58324a69270975073982a74192a111319898bf8c16f60f4b077d8391c22c23fe29989c100412020d011f0982ef4294a0f4b0615831ac42270e610d524f84e16f608fb07a583b2c10d60e2b0735820241cc20f889609c3c8c16f20e1b068d83d2c1d9608fb1a5a4ff8e6c3a0df297f1c25d41ce60a9d064a8444c177a3f83056e871625bc70fbd07398d88c42860fbd07398b28c6dc60e191c514db8e14020d75043e839cc65460f3f1d3183204141e1e6d064e83d7410e213b90692828cc16f60f7b1e808ae8c1e960ccb093482fe41b760e47043d82ee41eda0df3020183fb415b20a5306074e98e3f5a08df05198f404119e0fbd0739879b4674638a29431c28041aea087d0692849a46f470bf905dc836e43d992ba39940835d26747040104ba835d41f7a0d19044c8e90c1a4a087109dc85de41ef60faf066582c5418b60da49951c25d4163e08ef17114b28e1f7a0e7305f78e28e193a0f5d043884ee467da0b7b07bd83d2c19960dbb077d8391c10f60f6d06f983fb418a6292387058ad0c1ef9212384b38295c53512e23878a8d70a6c470f4906ba821f412e60d9305c983e4c171e0fcf18e182b7a70470d7505128331260470e7306f98391c1a8e0f4b076582a1c1bf612e91e4682a4c4baa25949ae1c2c7c4b8715ef09dc4e70e13120f6507fa4c70e10e6087704138259c14ae0b29043a872f2558708ef13a14cb0e1e92096704f3833a4165134c3860b8245c104e0b2704bb829dc7e87117105d94bd0e1f8e0827065349d0e27720c9d1ea14ad0e1f7a089304a182a4a7a870b7b067d83d2c13960b4b04d584e147605214387498264c72052e43868d83b2c11f613b89d21c25d41aea0ed506ea83ebc1b5e0e251b9e4910e38de04009c21c39cc177a0dbd056e878127f070a9d08b08d8746959278386d48541429492b83873982e2c1479238386ba8eff452060e7f068782cfc14fe0cef07ef823bc1e9e12e9077d83fec1e960bcb06358372c71062ffd05974920e12da0a309c41c25d41e2a3f031b814820e154a0ce49f81c21c4193a08489b81c70144bf9270386858691276070b490518838c44cda09a91f944b40e14d20f5112968362272070f5d1de44a40e14fe0cef1ffe82c7a7c070efb06fd83fec1e960ecb05e5831ac1ed60dcb1c964b00e16920975073986a8415520ca91bfe83af27ffb366106ba4bff618aa3ca89bfec3fd410960a3c9dfec25d41dd209e906f4897f457392dfd84d783b84105d25fd85918248c1cfe0d0f047783d3c72992efd9b94828026dfb0fd1191a49bf6104e0fc71bbe4abf61f121aa5073483f2279fb277d063f825fc161e0a7f079f833bc165e0fdf04678f2a26efb28a9050049df61e9237bd05fb8293c16de0def07f78287c185e086f193e8209c1f4e087714ee83ddc114e08e71ce4881f264fb0f4904b3825dc73921171126e839dc114e0e67103ec25241a920e090c344def610fa0973115e83ff41b260b9307f98202c171e0fcf07578357c10e60877073b8209c114e0fc704b38399c73923e5c915ec3cfc161e0b2f1fae829fc1cbe0c7f07ef882f61aea363d043e4bcf65cc20c0a9b9ec28041aea087d149e8c77422e20d4b04bb878bc104e0c1719ce4a4f61402087d043b8be7414ed2e3d87e8822c26c7b283d06c68e72412ce0b6704738209c124e08a7043b82adc50b9283d93ae845c464ba395d043e83e9c10ee3e5d053982d9c11ce0f5305a98249c114e0ab71d744a77622e224dc98eec29cc705a34dc9f6ec3c9c15012edd9ce48dd8412ce0f53041389f0265bb094906a4838241a1231189a6ecc17410f924dd84b9831cc14e60bd3106ec2d4c18153f5d87a4824a41a523e9c93aec25dc16ee0f7704138249c114e0fa707138239c7cb9395d84138259c116e3d9d1f2ec28041e92094906a4823c41ee21b84992ec21f41f8e0f2704138229c10ee0eb7142ecf2b414e5305d8639829cc106633e897cec209c164e08b7048b8ce72573b174d058f4ce761ff21bf105fc4f6761cce08a719564d6761df60dfb07a583b2c16f60f6b0f3e4fa761b9e0d4f14f083e9c1cce08270453822dc65593c9d87de8250c25a9349d820083ef41a320f19048087342413b0e6304454fc761cc63a48978ec2a9c134e0827049383f1c116e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7f05878237c5e2e0a3305848ff9c104e0fa706db8fa5c1492094905328e65e17ca0e5705138309c6ef93e9786ba821f412263f16934bc2c3c14fe2a9786ba8237c146633169e4bc24ec1b992c97870d8346c1e960ecb077d8391c130e1c989f8bc3634682d2f1787a4835d412e60875063a8e4a2662f305b12b88c45c104e087707d983c34161237e6988bc28041e920d7507e38259c14ae37eb0594821d4141208151dea88b9a682f39c9176e8359c1d460a2707e18e1827fcf0f4910cd825ca6fcf0a0106ba895c460b609491dea8eb9c104e087707d982434131a1171199682ddc102a092707908d9a275cf0a0107e38c72c45cf0f2105404f39e112e0c9704138289c12ce0ea710f94c39e17220ba89073c280415022f4304f04dd9e1aea0bbf074f83efc4c6a0f3f06b683f441432323516f289bf4154d31678c388dbf242cf1de105534f99e37f23a270544875bc1692097507de839cc117a3ca706b982e2c10960c93054383a1c130e0d8707a58332c1d9609cb06dd844e41836087b07c38346c17b60f6d067c83fd41daa0ca9044e8ca9c1d060a83060e4ca9e74d20953060e4f29e1f7a30231f068f2341e960b4b06b58236c14f60e4716938324c118608f9068d83b2c1bb633c69693c3a1c130e0d87066583b2c13960eeb068d82f6c19f22a27047c4e89e27720b2e9513c25d41ce60df307ea89dd2584f0fbd07398386c791a0cf904418ef1c1ae60f8b05c58d49454e93bc78739897d41be533c7877d876946b8e2b8304de4d71e1692097513c1839ca538f0b490d2282da461713ec7820083ef4698e0d19058c839bc15de0f791e63cae6c4f752cc7843a833a2698f0d75122d8bd1c182a0c55112d8b51c4bb52f4784ba8233c7c8e0e9d112d8b51c4bb63d47878a8f3b25a8f0975073983dcc15e60e2f078a8f8ea428f0b6305454f91e4bf6224704ce827bc1c7e0cbf06ff891ea448f0bdf07a4825d41aea087d04b98976c1a2a0e1510438317414ba0a8f06f782afc13fe0fff04af8337c14660b09068e838dc126e0d3704138289c114e0fa7043b8309c196e0d571dfd836341c1a0fb31a6e820541ea62b989043c280410fa0913170382a6413320b6f07f78287c1dfa0bfd0437829bc14660b0907f28295c54f60e569703c3d241aea097304bf8a3ec16aa0f5507078377c16be279b05848295c1cae0827051383e9c184e0a191dfdcddf412912bfb85338399c164e08a705db839dc506925fb84ba8896c59f632fb137d8a3ec127e38fb075749bee12ea0d6f1c7d830ba65f70975052a8e3ec125d2cfb84ba828fc155e38fb878a8976a51f70a0104ba821f41226247b06268293413be0cbf075f82bf41bfa25db078a834541c2a0d2f052f83d7c14660b09058e838dc126e2a7b84138289c1b6e087706bb83a8c53b9247b941d82a2410fe097505ef8976c1a2a0e1514dd49eee1ce60e1b068d83d2c1d9608fb04c382ef41b7a270305494a6ee65760a8706c3869f41e9609cb067d84f1275770a330584884ea65770c93054982d241aea0e731676835741a1636db06de8ff341e8e0bcb067583f2414fe0b0f072f8237c18d2083d051982c2414320fbf109dcda6c51353e3b87de8d4241db60ddb05ed83d2c1d9609cb077d8a8e41a360d87124683df250770975112d8f76c1c5e0f151a8483b6c1bb60f4b076582d2c61353ddb84ba8976c1e2a0b2e92edc6fe4177a0dbd07398b4b46046299b0d224db6e0802097507de839cc16f60f7b047d833ec37f219d907a58332c1d9609cb068a838546b6a0a1b06dd8391c1756087b068d8361c18fa0f6d06f98324c15260fe305818220c1e060f79040e832e41c020d70912dc25d4195e1ba1078a86fe248b70b490764827246f35305b86ba83634739219bd07d94de6e1eba2cec93cdc28cc16120be495cdc386c1a360f4b07658391c11f609871c218324a53370f4b05c5843824337096704bb8bcf46411369b9bbe835841f8e3119041383e9c14913c9b84ba82dd4632a0c93176a82a4a51372399196e4c26e08020e6b068d821241f120cf9047c829045551331b85a4831ac16f610f8968dcab0c1e522eca928dc29cc18e60bd30a968dd82423738991ba44f86e1f4e1dd1043e83e9c14ce0e6715248209c164e08a704bb8245c1cee117107fc82fe4405a0c7297f5c37041e0137eb9b72828024fd70c7506054efae10fa366b16f5849a44b9a0bf896f5c305c1c2e082704938259c134e1cfc90f5c3d241aea097307e38389c1e4e082704938229c16ae087705b382ddc1d6e0b290fac845c46e92087505d989dae171a0fd315b5c38d41815336b85bd823ec1e960ecb05a5835ac5659396b9ba48e0a252d70b6704938389c156e2efd10344d9ae116e0ab71d35c209c124e0aa705b3873f278d70f4906ba8244c1e7a0cef079f831fc161e08cf053f83f7c11de097f10e58b4ac177e0cdd179582c7c6e560d251ba483a7c116e0ab7075b8209c124e08a7055382f5c16ce0f27059487d645dfa23cb05b682f44127a3b2b05984bcae65e609749b95c47e460560bbc9d95c28041aea08510540829d450c12d2b86ba890ac163e0d251ba4822dc156e0eb704138249c114e0aa705b383c9c3eb22efd0c708b3cc1f7d242b873c8ca8a70570975078a82de260571fc107488258c150e254d07a582d2c12762c3106e648f2e14020d75049283ac415620851056882a026397212307a44872e12ea0c9511054bb2e79160c15020083ef46c960a9d1c65834641632081f16098832a71970fbd07398850c441520cb8200825d41aea0fbd068c8226412020d0104d7826541f5e0fb1076a8369418b60ccb0515829ac1ef621129b25cca2c44960d75042a826bc5a15224b92e18100412ea0d7507de834641632089905be82e541d2a0faf063783b544652085b062d83d2c19960a5b04238246c13b60f7b06bc83fd4156a14a5076982ef41d120ee49945c3ef442860e729e45c25d41f7a0e73177982454428631f315f98b42a7e17097507de839cc1ae60ab507ee8bb24793a) (ReplayFast.packedGroup 6 0xc1705ab82d9c16ee09f90fac845c4171a0a350732887aacf030d7504b98c4fc767e0c17070b87d64104e0927052b825dc1eae117113b58e2faeb030fbd07be8390c16867f0120c05660608020b491d818920c1c622d0307e4506061e7e097f053f833bc1fbe08cf063f82c3c163e0e5f046f83efc1aea0d250519821f491022efd07e38389c1e4e082704938229c10ee0b77075b845c4465948819df58c4fc177e2a3f074586d32fe030b493b80820f49e032d1b07e45dc06135a3c9d089e827328e030b3f04778a7fc86016b0199b587f1414e20f4b06358212286030d75079f825fc14fe0cef047783f7c119e0c7f058783efc7bfe0b1f069298402a20315611ebf5840608020d7504b98215466d61fc50cc2897241b7a0f4b05df831ac6636084907c48967c14e20c71140c8397c1e020e8b06f88237c14663bff1ba48e3fc5dfa0fc707138209c124e087705bb845c418160b5305d94effe1d6e366b045383c9c5df93dff9e7f8c7fc6b3935ff87e686d3c16a2132294ffccdac384931ff84ba83f1479fe1bf9077d837ec1e960ecb063583dac4b3d3cff84ba839e41f8a12e914cf4e3fe1aea0d251df54c3fe1f6a0b8c907fc3d241aea0c3505ac82e3413f20a7505a2880dc16513d7f86ba82894606d357f87e38e9ac1c4d397f85bd8cdac1e960b4b0da24f9fe1ad60f6b07a583b2c18d60acb0da28212244ff1f5904b38209c154e2e3c923fc2a6c1d360f4b066582d2c1ad60a6b16df4defe150e098707a583b2c16960d6b07358b6fe368a392c9adfc3c4c150e3cbf04c34a6fe1fa2320098dfc2a9c379e3ebf8413822dc6e9136bf8b7e83efa4d7f0b49046e833744b2a0c3d07e44f2fe1e960ecb05a5892fe368a309a9c5fc35d412e634c305a98302c18ea0b8d063283792767f0a01043e8259c16ce082704938305c1c4e0ab71bd183fe2627f087d07fc82fe42ef20ad905dc87f42747f0e0506624a8fe182e34c304138c75a787f087f161fc25d46f362ced05ae825741aba3ced19f68b1b4330a0c93054982b8c174631df05bd8cdac1e960915058a88074177d31df820082d241e92097506ba836f43f8a1c251fe683d2c128e0b4707a3824ac18d6081b054d8241c199609cb05e5839ec19360ceb15c18e4b418d20e69060a833d4119e0b1506c482ec418e20f0106c88abb415820c6307ef83cfc12fe0a7f0587831fc163e0cef05df8397c1d3e15a90aac8a5ac186a0b59062282ca43eb20a971b26821a24b3f2afd05a44e67e1cf2299f9f6383c7417be08ef043f8df5c18fe097506778d53c182a0f15068a8385445de3649059783f7c423e08de9f8fc35d414920d490704834246efa08e110bb83f1c1a4e0a35041382c9c10ae0f971b044847e161e08cf079f8397c1aea35ef06c6838347392096706b38209c144e0db7043b8395c10fa09130584828cc102a305b063983f0c1ea60ea29ef7c21f413fa28349af7c25fc16120a3307df829fc47320a4904a483dc4552e0b5305328bc5c732d22ef85a48eebc23f2139907e4831a4165e0fdf05878233c1aea0a19079f8397c4d9e0bbf046f835d414fe0b0905198eaec6d36094907df83e9c10ce2571041e8209c144e0b5304de8ff9c15ce095d0728828d41ee208689837c2a9c134e08270493825dc18ee2e709dd7c2d247f9e0fc906b583dac19d60f4b076582f2c1c360b7b048382a1c1bf60f47064982a4c3b4a0ae30597828041e920d7516978233c5a9e0a1107088203c1e1e0a0f064782864124a0fb51197cdbf442ce0ec49697c3d241ce6097305aa83d5411aa0a9f05af8e8bc137a0b8b1ab44e8be1aea0fbd07398342c1ac6088307bc89e6c104a083904ab888a415893fcf863483f7c119e0b2f058783cfc4d9e0e9f06ba829fc177e08df072f825441432092505848da6c431a32dc9367c21f412e60d9305c9827f415be0d5f15fd8c16c1612369b196e4c33e19120879040a4fd3e1f7a087d05d183e8c188a0f7d06ec8aeda469f0a2707534f53e18ce37ea96a7cdd9c11bd354f820082d241aea1bf9115b8c8dc1f920c69195b8883c193a3e8f1dbb826f416d2083d185c83b2c15960fab068d82eec18f60dfb067c823e453720b39069c83c0418b20e5f059782c3c119e0fdf046f836546ecd3e8f84ba835d460460db5061e82cbc161e097f046783f7c14fe0f3f05df83154421e0d7504928286412a2218d196e8397c4a1e0c9305f183efc1ada2e0e9287c261c59ee0ecb052c880e2421f25751b868b3da5c1f0a0107a486c84431a2e7719db83522441f097507de839cc4c12300f166c835cc40ed300f820083ef418fa3c8d07a582d2c12760dcd18fb825d4117a3b771811836d459ee0ee306494c7de137a1a4514e38298c1d96254d068d833e411f20c41059c83c0259ef0fbd05438261c7b8a0f4b076583b8c138e0d1b062582b0c11f13b7784ba839cc1ae60d0b07858f26c36e20a9292bbc21f412e609a306d183b1242ef0a01088083d225cef0967193b8209c10a20aa707584c9de1402096705b38209c124e0aa7071382ac413a20a80903bc36d4187a36c507be8d4943a320efa95dbc390c080533b78594825247b6f0b7112544b6de19f235b7847c8296418b21d2894dbc3d241aea0aa707538209c144e0967064b85744165132b79d9b89cda456f0e73164b844e419f20f4b042c82a1c791a0c93054987f041cc62e36939bc3274145d3b37854483a7c1ce62c97089c833e41e96085905438f23419261fc11f068b8de4b2a0f8b1fec498de18be085907cc874a2646f0d6b067583d2c17960a8707a38324c584e0a92981bc3f441961203786ba8249414a20b849bebc2d2412ea08c907948f99c182a0f15068a8385418fe0cef04678eb5a63af087d04b9822dc12ee040304698302a75af0a0107a4835d410fa2257062682934121e0ddf075f836fc14be0f5f069782c2414660b1d071b824dc1a6e082705138229c1f4e087706b3835dc1aae0b291ce4845c410ea0a4907d98299417c922578597825fc1cbe0fdf134b83d4c16a6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c3f249857dc6270a29ccb7b8c2d24107a5a7107e455dc61d3e0cef046783cfc161e0d7504929d1c411de0b2f053f9e9c4a8620e7907ef959c418fe5c210c66925c4379e11cf1b5f525c610fa097306c982e4c11fe0eff0dde863845bd61d61091e559c61d423c3f063f9ccc2f4e368e10ce2569c6169208c907948f1ac8181527185bd88aa48241427198df9488431c15c7198df9488431c20fbeba38c10041aea0fbd054493ac41a320b1904b783bbc17de0c1f20d899ec41cf22dfd050c8d1a41d3a4c90b3d8c25d41aea09af1f6382de41d420d15070a83ebc18de0c3506ba828641aea0fb5074e89d7422e20b8d05ab83d5c104e092707e38259c7a9d41b186ba830541f2a0b7904d753ac61d3a6730bb58c10041d820cd0b358c3d241aea09730406824d41a6a0b29060582cf41c9542b1850083f1c1d2e0a81075c82712e9630897064b8209c144e08b7050b87c42d1630a0107a4835d413620db106678253c159e0a1904928dbf44fca0c48b398c233c161e0fdf063f83cfc19de4330b998c3d3c8661533186ae9954417794331b6e8829fca8627e310c6685564165e0e9f04bf9a4c4caa225c8b498da0c492632efd07938229c1d6e37490f365f8c612ea0d7506f4841643d7a0eaf0517855641ad60f6b067583d2c1d960bcb0543837ec1e8e174d05499d34410aa6830aa18c25d4f0620de905975e0c6165e58318ae294482d06331bf2910825d4e7a20de9082c83cbc1ad60f6b0675863841e960ecb05e5822bc150e0dfb07a387692e7a3296b059782efc2dfa0c9d1aff83efadba30d7505449e34415d210590f5e835ac1ed60ceb057183d2c1d960bcb0543837ec1e8e0a930ed282e8c18aa74d13b30855642e9a52d1316897c441f3d52d1be888217ac5a3709106cf8267c31c2366b1ba48bc72e9a30fbd16a6839cac9a30fa71f5f8f86af1a348d12c68c3a84733e2b9ca468d43441d3d70d19abf8e5aaa1a30d75053f825fca5220c550492835d4e6a20bbf050c950428ea30d7504b983114171a0ce30c475cd461aea0fcd06ae8d9241f7e0a1932a893546137a0bdd1c4c97942caa30fbd073982dec19f60f4b04e583bec1c8e0d8705498b53419255e5185009064488a20d4907d38319c104e092707e3820dc1c6e09a704769514417a20e0905988247410a20ccd0540551461e9229bf059451146ab220a0106ba821f41e7a094916f483e9c10ce080d04868209c144e0fc7041b838dc64123b29079b823dc11da0833048e8100c199a0d5307b182a0415160b7104ee5564614020f4907048342416520b71054083f1c104e0aa714df506461402096705b38209c124e0aa707d38389c12920d49068482a0411820fd1059854a461aea0f9507129b24468d239c8b648cd1a49923211b1f0d825241a920a0107a4838241a121fad128c5c2461aea0a19086897c44fa224610af88c35d410fa097306d183dfc15fe09510c7083f44154e3ce70413821141d2e080d12bb5f4461aea087d04b98364c172608ff077f8c40412a20fd11b7e8f39c154e09a704138249c1d2e0c7707d9824341e1a09c5057c831128c23346918df9b0441afe264907e88328c15462e691ca483ae420e16c118da783b444cd22648aa08c2544163e0a0114cf8863412920d4922709db8465ba0b090704834241cbe3c3538f0835b41f7e63e1054083f1c531a082705a882a9c166163e187a4825d41d020b7105948259c104e0aa705988423c65220b5d04ea8f134137971e1850083d241d621b21055382a04104e0b711ae45db8619f668e104e583efc1b0e0d6d0c708d5fc15262e77075382e8c7cba0a2707f3953841c1229b6aa70c2804bec2087ca270c28041e921fad2eb05a38616f60cfb07a58272c1df60e4706c387692bec30b8337b0c330417b14f6185119dd8614020f4906ba829fc12fe0e9f062a8249412a21fad10c6825241a925d6187048342415020b71066082ca412ce0f671bb08209c164e0aa7044b8275c166e0ed70c7082f344a694e61851188e0aecc309750574823d41dea0df5082c835ac16d60f6b067583d2c19960ecb05e58386c10b60a87072d82b2c1bf60f473f508288c19260a930ed287264f7420ea13e9083c7c113e0e1f06b682544a202377cbdd0c2efc163e097f06ba83ef414fe0fbf131a83a7c1ada357f04a88b9dc18aa218d1f2e8b53c12920e5f05789ca841efa0f43046182792fd434ea10ed284ba4163d4ea1ab5082c7aed4309251b7e55a8625d20a930e4c9f4841d420a7f265082efae543040107de82c0c110632a90432825c41e014ca186ba898d41d3e097f07df8638412a20c5505538269c431a2d4f141e8209c124e094906a48397c12ee0c77057882ec422e20c73053982b4c10a609e504bc82192fa430fbd067c8a23437714d2194ca84ba2ea430e0910bb5548617aa209cb290c361c22d21cfabc90c97f416460923061e89652e2433bff1ba454486163e1b4514cf5048616f608fb067d83d2c1d9609cb05a5839ac135613852cc05688616920c3d2780528865bd6357f1c145488652d61f58b110c25d4178a3f1cbe10c49c41df15c21863f835d410fa0ca30551829fc119e0f3f04bf833bc1fbe0b0f07df82efc08060d251dff57f0612ea4701060a827d41eea0f15064a82c54122a5d4129e08288cfa8153c1853f82c7c19de0b0f07ef835d41a4a0f3f0467825fc18fe0fbd043e823bc167e0e5f046f828cc4ea62c3f19f6870943f8a25c92fa08224c1f7e0f4b05df8c4fc1c060c071dff8bbf411460fc707138390c104e09270201821dc16ee0f531fa156306184e0e2705138249c132e0b171d1f50306169208c9168d57d061f7a087d060b8d30c104e0f53045b8cfb43f8a0403044983d2c1c860e0306038228afa8333ed0649575061f7a0b7b047d833ec1e960ecb04e5835ac12760abb077d8271c1c0e0d8706498224c14460e032b20835f41145564186ba9d6041c320df70627825bc1ede0eef05f78307c135e0c6f07d783ed415720c2506ba99e045dfa0fc707138209c124e) (ReplayFast.packedGroup 6 0x87d04b98366418b20a590622874a411c60ce30ca48100c181609d5072183a2c4b2949d985a483d2412ea087d04b9950646dfa0aa704138259c116e09770594831a41f920fb1076a993641b320c4504718338c08060c0b050982cf41ba62a4cb26cc25d419f2091b068d82c6c19960ecb04e58316c1bb6096b1ce183692deb30e05074f8345c17325d693ccc8209c1f620aa72b2c83a8421015359b04c825fc177e0fbf072f8237c1e7e6a59074f82e64bad2799907d8959641d421b45084082d2c154e0f4b04138386cd9d208391c155596608020cf92ab48386c87320b1ab52cc280410fa09512e0c95064108a08430671961641e8220e705ec827441fce234f191a561661e92097308408b9dc154e0b29041382f441d2e097706058384c1d895799858d833e2cf330d6b07b583d2c1d960e1b05658cc44368a35b6b1ccd96647045439987a58272c19220b4b04b583c041be20988b2ccc3b1414260a78bcccc100412ea0ad505cc975a4f53249192ab48386c12366c9907a58332c1e560d2b08e883342f5331b45063082d2c15960f4b0765824ac1536089b06c886ba2d9330b49070d82c6c1e9609cb06b5837ac12d60fc9228c827c4197a0f88b04cc25fc177e0fbf079f8394410fa09730bde8f5fc154e0ea704138289c1d2e08b704bb823dc1d8a0a1307098100c18160d53076e8851aca330cb52b145146612ea0cb504f883da2d2331d3d05a55246611f20cf905cc898dac233040104ba839cc11f20cf907c4831ac1e960b4b06f58391c1be60db507fa83da46d9232e8b10cc35b42a9142198736945a43d795c19aa0c9b5a2d8330c9d1bdf9eba4d031541987a48225c79ce082705e88d722d03365e9020097fa4368a3311047c83e6455d15fe984ba83ef41ce60b4b05658372c1e960ecb05e583b6c118e0d4707fd83fd4136a0df305ae8398c1e26088b06f18f142cbd3097507de839cc17aa42e905bc8cc441c720acb06e583b2c17960d4707fd837cc1efa0fe306318d6faf5d30e1b058d83d2c13960b4b06b5825ac5b7d42e9842c82c1422b20f12b674c3d2412ce1570ba74c100411f235a9067282704e91158e9876d8276c1bb60f4b066583b2c16960f1b05cd83a6c18b60d1b2bb4c100417320b791954833e41e020d8104c090ca4110a0b25061c82812bad3496904ba5b5a612a20b84a6b4c3a841222556984ba82e6415aa0cf9070d867a412354969845a830e432315169ba6882a4ac2d30975097483c547bfe0ffb2734c48a43689766987a482ac4154e082704b38993465856a69849e8cb0a94d30b4907ef8e26421a255293f948288ce952686904e782f3c19920dc912fe922a41c9d686984bf823bc1f7e0a7f3fd4922a4ecc17fa984ba839cc3f5a3be9141e8237c1cbe0ad522d49b6a41be60e6305ae8294c111608c707a583becab516da986a383b2c1bf655a989748e0a4163d45a984ba83f7417c60ab52b1483b6c1e960a3b049d82aec138e09cd1e4e8910aed530ab506f955aa61ce66ca93554836f4328a5ca8b554c39cc16f619d907a58391c138e3f0b06f9572a6d6520b48b654c398c16ba2188ba54c2d241d1e0d8f056482f244bfa0ff72454d5724992264d107fc958246ec17f29820082d2412ea5b2905808378417c20fe10408924a2b65308ef29945aca6177a0dbd07ae857a2a653139907a79f4a286530b9906d25f4a620b20f492664820a41e525a28aa94c3d241ada18e13ac4820a41ca263c8a494c223c8d920a87074383d2c19962129074d8398c17aa0a84ab14ceb2412e9662985a49472411925bf0ad14c2d2423f2139907e4833bc320a0d7528e483cfc177e0e513c1483efc1ada0a2531e45e0a616920fbd073991b244e92083d054382d741e961bd3051d824ec15760e4704e3825a4139a0df305f18312c135a0cc3122158f261d6209a704938319c1a92094906849c782ab930a0106ba83494c9a2374906a4825243f5a3db6a8e4c25d46c9209630fe083574a6620a87074399e24137966c9867798b228d930a93063182a4c19260e6305f18278c4b2962c985878233cf9930c7f26645732612120a0910bb533261fbe0d75050c83cfc8912097f053f9e124177e190531c48e264eb120d6d07df9a3846e920b1f1ccf9ad241f4e08270e649b522d6930949196e82c24f7e20e5f1e1a83a04b01278d0b6a4c2d241e92087d04b3820dc1c6e09770594831a41c12094904339c224144e1399047b83f241eba09bd05ee8c8241b86040308c58260c16620d2d08b8835d41eba08ed04de82f741a3a32c31d9483acc101a0a8abc24c2d2412ea65511b249e344a6620d5d04b187f04b7e209bd054383a1c1192678987a58332c348a093b045d8331c17aa0dcd160458e26177e19053ac49262418a21cc907585d6261e920aa704d38209c124e0967063386c9293130a0105a483d241aea7bf104a483e9c18ce708904138249c23f2139907e38259c134e0a8105948528418d20ad1050683f2465860bdd0eb75d22608020f010d688298289130a7f04bf835d418aa38993f845c2261aea0e9f04928254443197f09bc68847e427320b4907a4825d410fa20bd1df48397c11be0a15056a9242408063761041982ca418d20e0907e4825241eba0fa704de8209c17ba3208a484c35d410fa08fd050191824163e0d250868993447292560984a483b64f7e14609820083ef4733e0b9932f8960241a720e8106c083df4f7e20efb04a483d2c5492085b042982192f013251b04b9560260802132517f5997c2e01365f1069c937c2c0130a010540885dc184e0bd1049e84afaefe30a01043e83334119a1030bdf8c3424ea415bf185a484e643f82096307e482a1c19ba0e9107a58f25c4a994df1964b82e64655279f0b2f8cb25c17320b78bcf8c100412ea1fc104b182e6415aa1c2907438260432d15ef1864e93bc2dde309d506f953bc6798e53312bb8847e427320dbd099297dc414fe6f712c18839e4119e0d75069282c3c1e7e0cef063f83f7c1aea097f05df83efc10aa3bff1ba4928841d42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55152e8ac29b41cda0fbf283282efaaa2b097506ba83d3c1a4a5ef105118327488ca56e505df9c85479e640c10fd68dcf41cbe0ad53532958a4ad521aa1055a8a062942b0bd536545c8561d3e31bf14b58d7fcb8e17c1586ba834949fca78150536839b41d3e5c7105df5e05679da0d75326882cbc1d3e0f4f050c84344129243310511945929fcb65e507368f3b4c9a20d75059783d3c143210d106a482524fbca79253b325f79614020a2305fc83fe415420cc108365979683ca0a6d06ba82cbc177e0a191e76929a2a3cb0bbf389083efa83cb0d75059782efcb94a0fbea772c3a0c129976e58d6a8266aadcb27cd06ae897242b8a0b7b07bd949c41e960ccb06b5837ac12760dbb077d8391c138e0d2b045d821ec198e70e50638839343a9170e5820082d2412ea0fbd073983c0486ca0df32d10903041f920db50778931941ed20f7d04688380c1a065fa4a1b2c25d41f7a0a6315a183df4f94a0d0307ea82f5462517965873982dec94ca0f4b07ee845f2a2cb0a0107fc82fe41eb208d905508f3841501766587a4835d4165e7cc9041483ca4ea496a65b28c825d294cb0fbd05bd8bb241e960d130701824ec139a19f4a632c25d41b6a3c9caa32c2d7414a65524a232c3b6c1fb60f4b05e582bec3f897065872982192a0cb0d253652581961aea0a1904929c312bf4b0dcd06165be96ef4a0dd1143a5de9614020f49076883744165273a507ac87cc48d4973a586ba9d2c4406e08c507a283be41c2e2d1d04938252c1eae3bb4a2d2c3a74719179a584a88b8f2b34b0fd107a4835d4637e29bf059882ca410a20a7523528305c5a3a0827070990ac28d4b0a0113248dd2419460aa3075b9f084114e0eb91f6e5f29616ba1e64ae52c2864be496ca59dff8b7ace1a174a584ba835d41bd2105907c783dac19d60c55076582f2c1bf60f470ed29a2c2be4b0e9d2a945bc9614325528a792c45c48ea17725860595c961c7a0bd3070e51c961e920d7507a799b2410520c290514838a41e5208192d14833bc1e7e6dd0ba92c2064b4515525aa90825d2ca4b0bbd135f836f2f24b5125082c5649616ba0f5d2492c37cc1b6a0fc8a892c35ac1ed60ceb07a583b2c17960a8706fd83d1c8431662584ba834541c2a0e5f046f9109412ce0827055383e9ca84a0e5106289732479da0948aa12c3cc417a26824a212c3d24904a08293412cf3b47575482587a482ca417a20a091e76825241f4e0827353453f166afe366b16f586384154e09a704138249c12ce0c671e7697b12c78b0f4906ba825ccb38a0b2907b883944146a136905c683b744fd559c586ba825cc17a20a09043a833a4171a0b3d15b557b16140209751f2e8dfac12920d49072f8237c142a62c5058f8dd2435c21268b162c39e4b70942c5873699544cc515cc584ba835d4120a092529c282c7c9a8a0d15072f9c314fb0a0bbeb862cd5fc12a2366b0c70835b4154e0ea704d38369c5cee082705138249c164e0b9704db825dc192e0c5706338235c22e242451f2e535169d620c6d07368b9dc177e16fd1abf825446cd60aa707538269c1b4e082705138249c164e0b9704db825dc192e0c5706338235c22e25b8521229b6141cbd42458500835d410fa0973061a82e348ea209d906ec82a0408060acd23c292a141ee208a504b28312416a60db304d982a8418160a4b061151e161e9219d106ba56e166fd63e5d046f98c141cbd538594b58c6fc2dfa7d8587369b6e4dba16d8587a4835d41cf25285046f93ac418da0e6d173b85bf4154e0da7041382c9c172e0977046b83c9422e24a850594821d414120b8d069a8dab2950b0d75049a8c3faa50b0d652a42839b4bde2399f38049b6e4dba20b2eaa42dcc14e10a090507df829b4bde24eb105975c21616920975074f83efc9af20a6d2364832d4bde258d109cc994841f920b2f078e83ca4f9917305845682efcc60b0d6d04bf825d4d3f25ef133cc9e8141d3e6f5905cc82b54bad279990bde83ca41f624db9326c82a9c368a082705a5860441e960839070d82de2f40b0b4904ba8241412a271b9063482324196a0f4906ba9bfe41d4218e1173b82a9c1d4e0da705948209c144e0b27049a825dc15ce0fe7064b917e2dff3097516db9b2641a360b5107658c8d479ce0ddb055383a9c1b4e0ff504138289c164e0cd504b3825dc15ce0fe722fcc23dc11ae11713c3c5a7e6e9f20ea116db8386c12360d1b07a58332c1d960f1b072383a6c1bb672f9074f82cbc6efa316707e35cbe612ea0e7305cc975a4ac520a05055a988841be574f986ba86384154e0ea704d38369c104e0a27049382c9c12ce09e7040b8345c1d2e0977067b82e9c15ce0fe7064b823dc18ce08d708b8999e41c0a657905c683cd41d3e4d7984ba82b54b1d25628b2bcc35d4101a0a0106ba825cc165e17bd31cc83b1470460881070982a8418160c49059a833c2ccf30f4906ba825cc12a20b2f3c3c820341a6a0935060582ca417a20b3d1c8c991e41c263dd4b23cc304c1ba666b0bc3cc35d4b0f30b8d23a8828041e920d7504b9829d41cea0b29060583b7419c60a8b04348354cdec17bb986ba82234151a0c0d068682e541d2a0c552adc82cbabb73098105c85b6e61e3a5330a6dcc42049ad23d7eaadcd7bc418da0a6d0736829fca6b250b907df5c6e61692097507e483ec41daa7cb9326c8316414b21d29047c865241c36091b055a83d2c199614a5069583bac61cd7cb984ba839cc368a0c6105a582b2c1e960ecb049582bac1db60d4705c8904e2a1730b4904ba839cc12fe0bbf072f8237c1e7e679937ac8241412a27a390da283184169608cb056583d2c19960ecb049582bac1db608ab05f58351c17220a453b589b8e41f920fb1076a904e617520ff5056e9daa2dc7309750739832d48a320ff5061e9bbc2f4730b4904ba927641e520fc9065a827c4b87217bd0658570e612ea0aa707538209c144e08b704bb8325c148a4bd9067c8386c1a360b1b364c83d2c1d9609cb07958296c1bb6096b066883fd413120939104152f6612ea) (ReplayFast.packedGroup 6 0x41b52e6a83b2c16560f6b04f58226c1b360f5b056d8376c1a8e0ac73b568397c186a227f0500825d41aea087d04b9829fc31c22e77055383a9c1b4e0827051382c9c106e0e3704bb8325c11ae08ed08b882e348ea20f3523c28376413b20ff507948100c1502083505668282cee4976ad84ba835d414fe0ca5375a85ef4dcea08b11e7383fd4154e0ea706d383354104e0a2705938259c12ee0ae707f3823dc11ae1f5908b8961e2a15b634d04ba835d41ce60973053f83274f5d2247f1cbf9b064f8ea5cd50bde83b2c144a0cab07b583fac11360f5b056d8376c1a8e0ff52b9a82f541baa7d35072f837cc354208df0745831a414660fb53d6a82a9c60de082705a9884228c5b0fdf063f830c4a39a097506ba829fc161e097f059782864c85a0fbf0536920b4ecc9642d84ba829fc115a4fcd2162920b6144620bd072f8345415aa0b99383a8efa411bd4fcd84ba829fc177e49cd051184ba4417a0efb06fd82fec1cbe0f4b07658272c1a2a0ad505cc9c1d410b60edb07b58351c1f360b253cba5273614fe1cc927e25473618620d750587825fc1d3e0b2f049282864f99a0fbf05369b74425d20efb07a582dec859a384905df50b361f9a4f4cbe66c29fc115a5cc5097483bec1e960b7b3866829fc177e0e6d06ae93542e19b0fcd063f93d341aea0e9f059782494de494f4d86ba83a7c1f7e0b2f0536828649ec250d0b5a6c29fc1d3e0e5f303282cbac69b0c9d3f5a84ba2fa9b0e7904679b5361fbe0e333aa6c25d41aea0a7f063f823bc1a1e087f05ef82cfc1a4a775505e29cbd2fc9b0fdf064e833bc9c9b0d0f079f82c3c1e9e740ca326c25d41bd20bf5057b834bc105e0e2f0657830bceb197c4d873f82c7c14020f3f0ba682d8419c208cf06778343c10fe0fdf058782f7c18fe0f4f074f823bc15020fc707138209c124e0aa705b387d64e71a0c9d3a065ce3614da0e6d0bde83efc646a0bbeaec6c35d4163e085536065d63612ea0ae906f4837d4167e598d87a4835d412e65a0d073c9e234ca1a0b55046a82d3c20b20d6b07b5833acfcea0f4b076582f2c153e0a8706fd83d1c124a12e90ed29e4943d7a0c3f041f82b8c1fa2232ebc46c3d241aea0973042e839741d9e105906b583dac19d67e7507a583b2c17960b9f0543837ec1e8e0925097487694f24a0a93067f82dfc17460d6d04a882cb4596a36fcb286c3d3c20b20d6b07b59f9d41e960ecb070d82a1c1bf612e93c9282a4cfa420ea105879d294165e3ced3b30568361fbe0c7f0597835d41c660c5504bf8233c161e6c0d853f9dd54163d740d8467829fc12fe0c7f20fa82cfc12ea500d07e282c7aa01b0d7534fa82c7c8daa0b2f062a967d4144612e9049182c8c1df60dfb1ace83d2c1d960b7b046383dac177a3ced329282efc79fa0a193bb0951941eba7920acfacf3b48e4969f5875082c7c533e46d51e769398283eb0e792b7a835d41c660855059f9dd52adeb097506ba83714178a09f5042a9d3d4e5eb0e9f14b594884637e59a535ba83d24df4a0d74ba7ac3a84167e174d074f8bbf452d6522107e38389c1e4e082704938229c182e089705ab82ddc1d6e11711ba4883fcd6020e5eb5bac244c1e7a0ab1059886d3c10a20b6d11e091a92daeb0c690ad48f5faeaeb09750739835cc1b6a2f48bcbac2d2412ea0e7307fa82e941b4a0a53073892492fceb0f6b269084e62dceb0b4904ba83ef41ce60b75359a832d4156a0fc906f9821c4f9727ca51f79823e2f8eb0975064e8e5fcb9aa0ecb07b582b6c12f60d472f6a9acd4806a7fd4b83ac25d4ff6a0ff50df4935e2ff6b0975055a96ed412460b230974896541df638a92a3256ed6b1d277d504ba924d41ce553b586ba87d641fd2096706b383d9c104e0a27059382a9c132e0f170458838142b5208791c11546d612ea0f15360c506d6193a7eb587fd939a47c056eb5820082d2412ea0e730202992d41fea0eb504da83f241be60fb1056e9db541752096b05c88272c18c20c412bcc592d6169209750739827541daa0df307e4867f4187a0a693d74829c4c23242d5348c86d12ae6b0975056a9cbe4d66a0ff4ad9ac310417216b3585a4839ccbdaa0ebd042582da417697d3585a4825d41ce60bd506ea837cc1f920c3d04f891464ed626118a49ac2ad49c6a0f4b078d8391c1be672f93b72951929c6b0c2b070d8216cdbaa2db6a31ac25d411ea0ef5055e841641ad60b6b07b583d2c19960ecb06158386c10b6083b07dd8396c17760dfb16db9375493a97035bfea83af43ed212e8a01ac2ad479697fd584ba837a4b9aa1e69075e5df561df60dfb05fd83fec1e960ecb04e582f2c1c360a9b042d8226c1f360dcb2bb45b75616f24dd5820083ef412f20dc1069c829841efa0d81383252756e9d20b791ad4826941d4a62d50e1b57b56169209752c92839caedab040105d4976e4109146d5b0b493bc2f5ab3d1d04588359c2b520a27072b8c33ac5ab4ee507de50b5612ea0de905c457356159624beb66ac35d4141a090d084082a9c1d4e0da704138289c164e096704f3825dc15ce08d731e257d561aea0925310c53d567c9a087cbbaadb2541d420d7507a791154b0aa0c6d0536839b41f7e0bbf06929479416c20ce1177e8effc1f8e0c2707138209c144e09270553821dc132e0b67058b82ddc3eb211711ca98dbf41c0a0d75043e825cc2f7a3d7f0728856a414ea0cc507629802413720e13050e8100c18160d5305d95115612ea0de90ba6561568b4a097507de821f4165e5ef105118a40c1e3a15592fe082b8c12863961050195b94177e0ce1177e83f1c184e0e2707938209c144e0927045382a9c17ce0c17044b82d5c10ee099705b382c5c16ee0eb70fac845c40806083305d99aa5441fe36fd072f83efc162a29feb54ac38141aea097304dc82b1413f20e75106e83f62d92b09753e0a837a41aea4315078e98c541e9e0d252f788288c8e2a0e9f18df8a5acadca0bbf0b7e971c422be0b510bb151c5612ea56e505df9b2941f7e19c5250a9e592c62b5d1506ba50c561aea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3e030974552f61aea0a89050c831541cfe68bd8687821fcdbba0e79047782f7c167e0a7f3ece823841ac2377d07e38309c1c4e0d2704138289c124e0b27055383e9c19ce0db7043b824dc16ce0b77051b8f3b47bde117104ba83d3cafba763d07fa83cd4daea73dd07949efc4c011763d84b9829fca07a73dd0634885dc2b52783d192e8c46426d20edd04768302c10fa0a7f34128fc7cae4a0d833bf85e0f612ea0d75072f82b54ed420e9ea81ec3d2412ea0d7507948375416520e9f05e894972afbb0edb06ed83d2c1d960efb068d84ba4a2b973dd85a483f244bfa0d6b07a58386ca2b96ddd847782f7cf3ba0ee1068f8327cbb1979dd858f9f534137e6b9ca4eec25d415d20ee904f4837a41dea087f05ef93b7679da0e7f07198343c08020b4906ba83ef4b1ba0d19058c8213c105e0fc9062a835ac1e96092b070d82a6c8eba25fd05bc56376eb1a0b4906ba82cbc1e9e0b3f062a83f24ceba0d6b12fe83d2c1c36435cb3aec25fcd819475d86ba829fc183e349d04d78b7f41b5e0d25213850d76a2ba1cc91abf86384154e09a704138249c12ce0c671f2e8dfac1cbe4635046f545761aea0a7f0750835846efa08f907e3820e4104e17bd0553828946dfa58c11ebf829d42b51525d84928c8d2c4bb0d75049e82f4411122cc6b62ec25d41f7a51b5042c9f1d41efa0ff5046182c141e25485dad9a81002e0bb097506e282f141f8a0cef046782c3cf89a0d7523ce82154163d479d84bf83cfcda9a0b1eb5cec3cfc1fbe0b0f04bf831fc1c666c0cbecec25d41cf20fc52ab683c741fbe09752726831b414da0e6d04b683efc177e0b0f04bf831fc1a1e0f4f079f9ea7425d23d4720da8f3b2f53b097506ba94474194a0d15338e83a3414320b2f3d74891fc72fe41b52e6a829c41d963e7f0595827ac11360d9b07ad82b6c1bb60d47056395c741d3e09513b5655c76a36a5734b38ec35d4b63a69ed074f56c761e920d75053f82494beaa2e77294282a9c1b4e08df041382c9c12ee08d708b892a141652087505e882224ecd1511d84ba835d414fe0e5f3c769f7b4120a092504a897d54186a2e7735a68d9ac154e0ea706d383c54f5d237bf20da97354104e0a27059383b2c12ee0c97046b83dac1eb60ddb0443845c4171a4751079a91e141b320ff5079492a1470561aa1041a8237c1a7275751fa7830e410260f12bef6c25d414fe0e9f2cf683c541c2a0b2f046f9b354cc4959ed86ba9a7b6144a0a7f0c7082a9c1b4e08270593825dc11ae1171337693f14165d66ed84ba835d4f5d25cd528da9f1d41d960cab07b583fac1eb60ddb06a383fd419aa7d3505c683ed411bd78ed84ba835d414fe0e0d0746828643eb20b2f04b383c54f5d25cd5041383b2c154e0cab07b583fac1eb60ddb06a39e6941d3e6c193e3a85ef41fea53b53e9a8237aaadb0d0f079f83d3c12ea0d75231683c54161e097f063f83f7cfc9a0c310636829b41cda0fbf05df942b41d3e095104928d5fc6cd6634d064e9eba472fe) (ReplayFast.packedGroup 4 0xa6d073682f7c177e4edd07df5e40e17be598cac81c21fc11de5603059f8343c17be7d9d1bbe83d3cb8060a6d23fe83efaac070d0f05ef82cfc1e9e7d9d1bbe9700c18da0a6d073683efcd17a0bbeae01c29fca01a58d1078e8288c3f59640395ce9d534163d780384ba83f34f3fa0c1506fa821fc17be0b3f0687839fc11de0975071991ff41e2a675ca3fed9d7412ea0e15068a835d4fb3a0b2f050c8ddf4184e0a2706f38237c1cbe097f053f98974d04979fda4ee838cca97a0d752b3e836341c1a0b0d064683a343eb2096706b382d9c11ce082705138249c114e0897043b8265c156e0f770687821fc165e0e7f05ef823bc1e9e0b3f04bf97634fb3a0ea10698824c4dcfa5d7d043e829fc836a0c9d3d748defcb9aa0cf9047c83b2c1b320ddb362e83a7cf0120c4527aa8e932bafb0f1d2e6a83b2c1bb6098720da9eba419f208f906cc820e4d8ba0e9f06228271417460ae31adf5b9f614462383078e9d2f2acfb0e7f043f82cbc1a1e0bdf047783d3cfc9a0b3f04bf976341cf24c7d31a69eee298fb7d9d07509bef49cc20c9d2e6a83b2c16560f6b04f58376c12f608fb04c398ef41ae96fbd86ba83c74e97a5cd5076582cac1ed609eb06ed825ec11f6098731ded06d4f5d20cf9047c83664d8ba0e9f242e8249412a27abd06349ce3414fe0aa707538369c536e173104138289c164e0d8504bb8325c11ae4f24bd5ec2d241f922c03079483d74a832703505d48ae0c19aa0f1305d183112e97b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc6d0536839b412da08cf063f82efcf0060fbead41d193411de087f05ef9f934165d628385448233c1aea0e33062a825fc1aea0c31050c831fcb1057883b441825d2b107488332015a20e17ea705ca441c25d41cf20fc52c8183ba413d20ef506fa897f4167e040107de821fcfa060d19058c827dc109e0e6f05bc88a3420b17d0386879e40c18da) (ReplayFast.packedGroup 0 0xfdf067782c3c1e7e0e7f31419e20cb506)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b36 : f 36 = false) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [72, 85, 86, 97, 106, 113, 128, 145, 175, 200, 212, 215, 249] := by
    by_contra hno
    have : (pos 36 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 72 : Nat) ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 175 ||| 2 ^ 200 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h72, h85, h86, h97, h106, h113, h128, h145, h175, h200, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b36 b42 b43 b48 b53 b56 b64 b72 b87 b100 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
