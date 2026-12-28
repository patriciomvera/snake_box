import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 13087318147) (.fork (leaf 13087334531) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 110511187370119)) (.fork (leaf 110511187370117) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806)))) (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177464438922)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768329) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 101715094462601) (leaf 101715094446217)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 123708011454623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 56628540137479) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125901) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 61027123585063)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 47834057990151) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197556295) (leaf 61028197523471)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 123709085556937) (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 134704470319253)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426915254343) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 135804116164759)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15772475619)))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 148707174052606756504830124) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4325665)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4325721)))))) (.fork (.fork (.fork (.fork (leaf 4342105) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4309349) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (leaf 117657945423896)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11677319203) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1597475))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 14227767331) (leaf 14362001443)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 11543666732) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 12080537652)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 1532011) (leaf 1532019)))) (.fork (.fork (leaf 16643981371) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 16643981379)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (leaf 136353669906516)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b3067948aa616a20d510f114b2a62e4209589a54c34941b8a0d83052187bac3bd617b30f39857cc17962db104324aca611261e8b04c585ecc3ce61eeb0f8d880c272530d2504498254c188a3e29868987864183617b30f454e8a6111209e51970830ea445317c305c94f0a62e6a16b49614c224c2be617f30bd9835cc3dd60c1b044d8290c1a260d8304a982e4a579308e10bea878ac1a560a7306b9857ac2d160a4318e4c7964183121c98439858aa7d930d2b06b985a2c143126c984cc85912759317f10692827142e4a0d090b4487d4a69931e831fa48306c2f66178b06b4835627e930d1d04498244c1a260b3d0431835642f161f8b0bd9821cc5b120b1b16584a52611260bb3063985ecc14e60c1b16c485c6c65612a498bd982eca649328710fb8489261a3a2f890b1e8244c1836091b0bd9835cc2be609f313c44be265362207113c4cb6c411e13b8985c98218c1865338984a482192471309810498834225b130d1d0f758306c148629898b1e8244a63130d1d04498f2241486163d05418244c55130b93060d88a262f660d1a9e44c224c3dd615eb0bd9829cc1a36161b05c98218c12252f098f2482d626e1309810598859441a112b09844982ecc18e617b3053987bac1836171b05218c42612260bd305c94f82611263ff10bd9857cc1a362db105c9823c42de609f30539835cc2bd6091b052182f4c12253ff18449833cc3dd60c1b04788290c12262db105e985fcc17260d73044d4e7c61a4a0dc506c189bc243e30d1d14188224a5de31fc3041182b424de30d1d05ac85e2c3f1617b3043987bac1836096b05218a3c61a2630f18bae8317241e30d1d044985d741b86337105c94edc614e615eb14b84cdc61a4a0dc506c18290c16b21eeb0bd985e2a52e30b8306ba8790a42e30d1d0449857cc17e617f30bd9829cc1ae61eeb060d835ac113624309238c2d6470e30c990f0c4a1c669621e831038c224c19e616f304f985ecc14e60d73068d857ac12362ab096d8c5fc41a4a0dc904e483422536308930af985fcc2f660d730f758306c11362ab185218cac612260d1304318b2c62ca60b929a58c347419e63f91068e827cc5fa20d730bae8246c1a2527318bf88349411260a890b44821941b8a0b9306e18cf827263080104b085d8413012131868e8224c17660c7304b985ecc14e60d730f758306c2e36176b1218c344c18ba28318bae8370c40630a4306c182e4a5fa30d1d0449833cc2de609f30bd9829cc1ae61e6b068d857ac12360c5d05218344c1b062ed186e182e4a6da317f106928347419e60c1b04788344c1b921fc306848317417e630d18539835aa41a317b30539879ac1a3615eb10904ed46163a1fdd19284cd462efa235185be830fa7aa30c01059282c742d2a0a950620835743f420861049a822f413b20dd9041c8346264a30c3d04e94894640a20d249e28c5ecc176609809a28c200418e60c8b1428c8084130130518fec8349240a30bd905eb4fe4618ba2f918bd9879aa6f230a4313c8ce8442c353b918b318317257230bc306894ce462e6a1eb491c8c964414353d918bd98306a5b230c1b0bd985d2a4b2308730f554e6461926084319504c6461a0609d290c8c322c18313e918bcd85f6a5d230b1d065e822f416653a91914082fc43c720bb90b184f246164a0c93061d824ec3d360a5b05038309c3dce09e5048e878741ada29e09588c7fc4164a0ac918f0827941ada0907048e8296c124d31118fea884462bd60a730f154b846143209431308c322c74230a730af54a8465b0208889908c7fc4164a0c930b1d8781c2c4e0ae71670822243c3a0ac905f6827943da60c529df0c5b043f312be18f038279267c308030fa948f863faa0c190695835cc2d1525e1848e8a1843d6929e186998314a63c31ff105928324c17da0ac906298279411ce32e18f4d8281a45c3179b0b134f38617da0c529670c589c15ce3101048e4e386163a172705b3835747ec30b13065e87c4a6ec3179b057d49d86164a0db3060082c74123a0c2705138589c3d360d9b0bcd8349c2e8e0b670f8982c4c197a0d5d040a828543c1922618bba8247278c30c450fa94b1861a4a089317c08a704128528619fe087e1a60c308730fc5825627f430d6b17d0c29cc2e3537a18ff882c9419260c3b065d8239c54413da1859282d1413a2096d0624858747f820b3a90d0c888416493ea1859287b9462020a1d1d50c239c55431e9b06134ca8611a617029150c359c1b3617469650c347411260bb317908bb0251430d1d0449857cc51822f218bd987bf413fa28809d90c2c743dba17dd0f8948c861b8a09589e90c20ac185617b3043987bac12d60b1b1090cbe045f813e218ff882c9419260b6d06b68a88611120c531110c2ec43c4a16c89610c2004680217f09210c29cc18e538218f0c8226414313021859a829d240430969060c4ff061b360a2697e0c3474112623c104fe8c70460820b9291e0c34941a3a08930b218790c3dfa29c1845982e4a63830d1d0449827f462812ec186928347411260bb30639825cc2f660a7306b987bac2e36176b16a04a3061a4a0d1d0449857cc17e617f30bd9829cc1ae61eeb06b58226c5a832f8105c9822cc60821e4318a0c7a0c18b921418ff882c943f920c290444499061bb617db0f4d85e6c11ce16271620cc4043c3934418b9183572488317f1044987824172530418692822cc1006094297c0c34943e660d830f214ee063be20bf10fd888e0617a20c409ec0c21cc13d52d818f4d830ea6b030c5d12c0c26047303176b06b9825ca630317b3060d8244a7d030b89048e4ba063d36179b0b4d85f6c55030c410fd8877c245030c0105cd85f6c188217b10ef84e2063d36169a9440c7bac2c85308186928781416fa0a189780c34943f0a17f904324ec0618020b9b0bed877c417e217b11a80c3744188125018692837141b0617589880c2c9460020c929f00c300417361f7b057d831043c720dd106dc48806100217f10b378d00613020d090639829cc17e530018b59826cc18a5) (ReplayFast.packedGroup 6 0x2d550f418a52413021f21045082c84575208631e3a885d42f66178b133a8356242eb0893060d8344c2ca63638933ac224c3d160d1b0f0c889d614060b929e3ac290c2bd60a731a28491d610020d2504498b754666a2eb512328d2a417262f1506e189e94168217411d4a87a2c3cd61e1918e082e6414863d8105c54bad6100217f1068e8e4a45852318915848aca41a1228590f0c834c4166209810f8c87d0451323969062e8290c4cd21e6a999ac224c61d2363505a98326470e21e8b0bd98232c18361645059c8344a6c6b17f1069283474112624651f6a85ecc2be61e8b0bc5879ac15360d090f0c83174638209c50f24835241406175905c982cf418652dd59d2a88b5448ca3ed50bd98b254100635549f6ac349411261ecb060d821941a260dc5165848b5610020d1d044982d4c6aaa17b305f58306c1a260b390bae8788c72d20b5116aa8a5247e920b2104c04b556522a22c49aaac5fc41a3a08930af98346c592a0d0905c985c743c9239f09d2ac20042fe20d1d1cca8b0a41a1209310f24834c41662337119ca85ecc17662c9504c085c743e822d9899cac224c18362d8904898344c12a623189ccac3494112624651a5482e4c5e2a0dc3164a8ea562f661ecb16c482194138a2f68964ac5fc41a4a15f30bc5879ac1a1231c104e28bc225e2b0d2506898306c1436161b0bd9821cc14e615f3064d8372c75920864948ac20041a3a08930b8087c047fca1efd04fe87a4c14861eeb0af585ecc14e61feb0b798586c11e226a904894ff9610020d1d062e8a1c43cd6096b047885ecc10e61f210f9885cc416420c1b0fc58206c4a023aa89772c20041a3a22650ef28a594100217f1068e8224c190217e10ff08255c18120c5d14388e7c43cd60d6b067885ecc14e60b73060d85c6c1a260b930f7a8bc9252cb1ed711624c59611260d13060d8286c2f660873068d8326c3ea60b929132c7b5c7b493c658596832547431346584e98314a48cb17f106928346c113617b306b987b2c2fe6310493d2c224c178609530be18cc1415a13da5840085fc41a3a0893121c8dc94150217e10ff08255c18120c5d14388e7c43cd60d6b067885ecc14e60b73060d85c6c1a260b9305e18bc962f860ad09b92c20042fe20d25068e8224c458a0be517a285f541456162b0f15824ac1a5617b30439829cc3ce60d730af987fac199617eb06e5857ac3de61e1b0b45823c419e2091306898c7141a1209c5069882cc410ca0ce304a982ce41b0616451a7c8290a638b17f106928224c12a21e5105448788c10ca165315e448b1610020d1d044982604176621310bd987bf413fa1eeb05214bd16100217f106928347411261fff0af287f943d2e1f770b0f8297c3cbe0d5f05af8237c1b3e3c7904e18ca14630a36390bd98346c17260dc51ec282194151217850422833c415e61ef30439879cc1a160a8b11c2c7ea414313d8584e58372c10e60a730bf585bcc7471318584498594c1786085f0596888e419e233990b794ca162fe20d2504498f814178609530be18cc1415a20cf1067985bcc2f660a730af98372c620933058bf88349416e617730bd9821cc2be609cb1882c3424138a08649f02c5fc41126280505c98346c113617b306b9833cc183617f304788c4e4122528058bf8834941b8a0d8310fc833c419e616f30bd9829cc2be61e8b0bc58372c2bd60d0904328c9e4148521f98692893e42f661f0b046587b2c3dd60865052182ce42c8a34f9854c8286249f317f10af987a2c2f160d0912bc8d2a414863e090af58792414e60b590645878643e320a1892bcc5fc41a4a327904328372c14e616f30645823c43c92382105ac4c9e670e20c9105ac4f1e62fe20d2504498344c18360a1b0b0d8246c74d217b30439829cc1ae60a510fb9857cc3d16178b068d85dcc3d560dcb0af5827cc11e220b90684827143c9208651a5c82e4c1b06247105214d2e61a4a08930ba987e1413ea0ad0905cc5fc41a4a080904a882a2410be0865059682b143d621f0d0bcf832542cda3a18949ccc72410c931398684834c416622318971cc2a2410c93639867982fac74730cf104a8879443c4522398bcf82944192a166d17f4490e612ea0c17051b8c0e610022ca104c04ff661a3a171d0f8e82274193a0a9d1a348d2c4426208f106788ed64100217f1068087cc42e62285905448c3641a260c1b050d8586c2f66087305398346c19360dcb13984c3661a3a0dc30bae8afa46952231904894ed66100217f104c085f843fc20c091cf88d96410461fc3107882b441a3617b305b94d96611260d13060d8586c2f660a73068d857ac172608031ecc4e1662c7209f8942cc20041a02093117b44fe662d360b9b0f4d85e6c184e0ae716204ce6614e615eb1eccc2e0c14852d99840085fc41a3a08931a58823c419e216510ba08bda43c920d3105988a2642eba080318748d2661a2639f115444e26645120b92944ccc4641b862be9048988c641b060a430af58ac6614e633198645828624633089305c98338c1636251984398206a72331e73054582862623308010689897a41236174106b98ada27433341910a08b3842f3609470fa38ffa268330c3b0b1d87a6c2f360b4704a38ffa615ea090c97f4c5c3443520b4716c08850257d30c1b0b0d85ecc14e60d1b0af5887c24bd30d130b6e8286c10e61f6a90f4c2c74192a166d1f5083074184e16270f4d85e6c118e0d270b43879341aba0cbd051a4c3a61a3a175d06018f8a25ed317f110b8834224ed308351db4c844412852b6984f9833c266d30b83137848da616e60c1b17788344a6ad339691fa489bc272d3089306c18c70442d33fa105c94f9a62f161e6b18e082d624cd317b30f754e9a61836091b0bd9835cc2be609f31dd44d1a6100217f10b408364417221e0904078783c649137a994d8881c477532db106784aea612261f3d060d85ecc19d52da984cd8366c3db525a98f4d8366c130e1f8719c8486a659c2170d0bcd87d1a6d5317b30f8549aa62e622aa89d54c338c12252aa98f988338a6553)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df1046487d247e471e1d04f28dc8e124e0a5b04834ec8e164a176514914cc8e3c0a0d25060282bba5a470b1d069a8d08c3dba0d5c9491c3394620208e70b7387a6c10b60ddb063d821ec17e20b1914114f08e1baa3b710f154d08e163a1635055e834d2504732c306004c08e3c360d129011c5b7c169a1ede97e1c7fc42d360b9b0f4d85e6c1bb60c270b1d82fc454fa091c92e1c20f4160539c385f88fa4459c131c3860085ab417e21df10f0e87f042ce2178d0b1a4cb0e138217c10fcc4f30e164a0c93061d828ec3d360d9b05038309c180e09e50f0e834cc12493b438ff88324c17363f990bcd857b42c760ae716708b9b4111131439e7682002428708010fb08adf25c870913060d85ecc1096174b061c82de244870c010ff88e5f418820dd1139e82fc41bb60bdb0f4d8366c1876177b067d8219c11121e390bdc825b42eda0db904348268a53070d25068e8224c1686174305ff87fbc19660b7d0f0282b143cd21e1316c888df2490717f106928224c2d0a099f0659821925e071e3906dc4dc0e1bb617db041d87a6c2f360a5b06938239c2c4e1f67181e4e40e150e16870f4387a6c2f36085b06938239c2c4e1767181e4c80e1a4a0d310b62835e25807177d05ea4d00e2be60bf30bd9829cc3e160d6b1bae828625ffb171b11f64dff63f6608730b854eff61a3a0bb30639825cc2f660a7306b987c2c3dd6171b0bb58286447da2efd862e82374128526fd85038781c120e1e9b0bcd8296c1a4e08e705b38249c607928fd84fe8590a61fb0b1d062d8c9f414b608fd0fbe87c9c1ab92b7d86b08260266fb307d11bec347411261743046182de24afb0c6906dc4e5f63fe2169b05cd87a6c2f360ddb0b1d8b38417e22a7d85c48222264fb169b05cd8fe643d36179b04b382b9c7eda2ce0983ecb6b42e95207d8bbe82f7a7f7b1ff90feb4bef6164a0dd7041c82f5a777b0801069285cc41a620981161082ecc1b922c3c9cdec2ecc18e617b30539833cc17e627889b5ec22242bda2e6c9d5ec25cc13012abd8400825ac16d6176b0439879cc1ae61f4b0525825cc7e7920bd96ee820027e7b0981061c85cc41af1273d8ff88b384123a179b06138289c3ef61e9b06cd878e418760b3b1ab6822243fa20c489b1ec33cc5f223adc9d1ecdd7476ba0dc9111ec79ac76ba2c3d8bd9825447b59243d865082602707b0cf11d7682a2a607b0b1d0556824743c3a3f6d13eec7df411fa0d5c95eec7c8c1ab933dd8f5688f761ba20bf09eeec35d43c6d2ddd85d9889b4130125dd8bf88eb745f3a31dd8af982fcc2f660a730f85831cc69b93add867987bcc2f661e7305d982a2c69bb0c19126ec20041a3a0d6910108837618ba3bad04c04bd7618060c5c9baec347414fa37ec9daec5fc43cd60d6b0bd9829cc19e60bf317ce4957610020d1d0f3082d841302303904b9829f412fa3a5d86b98a9762ed60c5c992ec224c3cd60d6b0bd9829cc3dd6171b17c0889d458c1205d8554826027f3b08dd062e4be761a122db10598823c2773b160506924ae7615163aed047848e7614da17f49ecec2004106a1fd5174e8245412aa258098cec7d743c7a0c5c9f4ec245413012e9d868e820d43faa1e150f2a83172653b0d1d0f3e831f418b92c9d8b9a836d2693b23ed1144828aa713b17b30af94a27618a6309d8bb689872413b0d5d174885c4a5e3b0b75049b4dc764842171a938ec222c10e60b8a958ec3064663b0b93114487c2a7a3b26690af94b47610861fd1100e49476163a0c930f718578c423b0c5306ae82b9c2f361726930ec7fb42c393a1d864985a6c17361e9b0bcd8279c15ce3464920ec25b4103a281d867a82132603b0843100ec31241222177497f6c8bb459c137ed84be831724fdb08e706294efb63d5a0aad0f474cfb618e6098091f6c349411261f3314e04d7b61a36171b0bd9829cc3e1634510554828625ddb17b3054d4dbb616260cf90bdc4ebb63ce61ef29576c5954130132ed849987fb245db179b0b434f3b616c21e6111628a524130138ed8af68314a51db0d75062a8adb43c853f6d864987c4c2e260cd31db6c58cc18a52b6d8f7585ecc16561f2b18104b5b62c3609129ab6c300413360cfb06208370413820db89f36c7f0c18b92e6d8bb68314a6cdb0bc3069b499b61bb61e9b0b7d4a9b64c821df09936c81b41001226d8400834741126178b0f3583174638215fd1036cb2a416b13fad868e8224c3dfa09fd05214eeb61b520a1895d6c29cc191533ad84b682222475b311104a14f6b619e60cf096d6c5ecc6b5b1f0b060c496b62cda3c649cd6c20042fe20d25068e8224c5e1a1ec9045282a941b9209c91646890b415020be10bf087f8412ae16011a968ecb42e3a175d04018d262765b08931f3485ecc18360d130b298d5a26a5b222d1f3485ecc12161f0b06c587bac18360d9905218344c72d217c311c2488b61a3a171d19b44b0b6123a3aa10629490b61a3a2db10af9877cc17e617f30bd9821cc14e60d73067987c2c14561eeb060d823cc1ad6089b04898344c138636cd0f8e887c26d9b08010ff882c941a3a0893064987ffc7b321efd0b2982e4c1ba6086317c08298c18c60c5d04ba87bbc18be1de505f287a5c3eee161f052f8797c16be08df048087c042faa1eb106cf87dc4185a0a51050c85e7c115217391100834144b1a0c53047387b9c3d360a5b047d8309c12761fb90bb2825145b1b1e1d1ac6c77b41111258d8592835b41a8a2ce11bb087ee27d1b1ff105928324c104a0c2504448314c12763c8d852d87b9a591b0801068e824a41a52091716d882e0c60c21df29786c20041a3a3d0d0f0085c04153a099d17724f4361a3a0893137a88fd4701a34f504fe857f43e3a169d05218b5543dd615eb0bd9829cc2de608f10678859445929380d840085fc42fc21fe104ab858041a023fd9177287a0c6f223f4891fac20042fe20d1d044987bf469ea17e10ff0858041a023fd91a648bb924deb0801068e8779412021f01064e87a747b4934f584008a1c411e20cf1123a859447fb2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98105b08c2027d7708011c9d85fc26d7708010bf8834941a3a08931c2d82e4c3d8a0a6304898306c1436161b0bd9821cc14e615f30f3582e2c2dd60dcb062e8c62474760865189d8e4ee1b2217910f9c4c4ee100217f116d882f843fc216990b014e8ee60360d24951dc224c2c961e4b0bd9821cc3cd60d1b050d8e1aa507708010bf88349466b61e8105c885e44101e28db0fec8db6c5eb62f2b1aedc224c3e160a8b0bd9879cc3cd60d1b0f0d8e1aa6db727131e4587fa43e160c8b0bd9829cc2e961e6b0af58842c3ef128db86898786c3ce60a8b17954bd6e79161fe91b9987c2c4512244099adc20041a4a0893154d82a0412ae2b9b0fec87fa43e160c8b054585ecc14e61e730f358346c2bd61e1b06898244c42163d929c2dc34741a36171b0bd9829cc18360d6b06898a8cc12252b9b86928224c79161fd90ff487c2c151617b30f398212c3cd60d1b0f0d828e45166271305c94aa6e1a4a349b0fec87fa44c223fac9a4dc5fc41a4a0d1d0449894ac4156201b064e87f643fd21f0b04458322c151617b30439829cc3ce615f304258346c2dd60dcb0af58786c5b620a3904898cf8c4e260d0905c982f1417a6086505218c06e170a1602900dc224c53d62db10af982fcc2fe62b730bd9829cc1ae62713060d835ac1136386a94f5c20042fe20d2504498c5ac1a260c1b050d8246c2f66087306b982ecc2be60c0b04258346c3c9609f3051c89c4c1172361305c985c942f0a0d51068482604126208f10b1087bb41691316b844985f0c1046286b051c8212c18960a4b0bd9829cc3ce60c1b0b8d82dac70d728b305c94a1ae2fe20d25068e8224c65560913060d8246c2f660d730af9879ac1a360a9b04f98317417260a8317d985c942f0a0b390619834241a9217709955c347449560863062e8e2ac3cd524ab9f958224a715717b30f858bcaa61572aa1061d482ae6e562f2a9f95c9a2c17252f2b9145834926e5708930f8582a2c2f661e73068d8786c1a2636730489494ae74163c8b051b8349451960d13060d8286c2c36091b0bd9821cc14e60d7305d9857cc2e961e6b068d8d0cc101615eb04f98b6c46796172505228ee4a67970d1d04498a72c3cc60a63062e8cccc172529cb8400834941a3a0893172187de43e4a1ec50b9882e4c130233331b45831741aa6168305214a32e10020d2504498892c12262e43060d8286c12361725045287b142f66087306b982ecc2e960d1b1a198202c13e61f7905c985cc43ca6368b04c04892e2fe20d25068e8224c3cc60a631e398b6c44d160b9304a98794c1b860c5d0f35825ac2f660873067987fcc3e161f4b1901834246d162abd0f9287fa26d172a73040049a2e1a4a0d1b0bd987c2c45171fd90ff44f22e1a4a0d1d04498d3cc3fb21fe90f858322c151617b30539879cc3cd60d1b0af58786c7a170d1304898842c1726390b85e98218c61e20a429085c34741126165306e18958c14853a0b86928347411260c3904258312c149617b30539879cc3d961eeb060d82fcc2e360b6b06898244c5b623ef305c98298c17a608631a79831742eba1fd905214fbce1a4a0d1d04498254c2ca60dc314798d3cc18ba1fd916c44d3ce164a1eef0682859ba51e70d25053c87f6410c93f738416830b42dbd377386498239c3fce255295b9c224c2be60bf30bf985ecc14e60d73060d8312c11360d130489828e46ce717c31ec9499ce76861ded1fcc4a9ce2ca21e890b20833c278e70d1d044982fcc2fe60a7306b9835ac11363fb39768831725f6708010bf88347412260c1b050d8246c2f66087306b982ecc2be61e6b06758792c13e608b90f9c8208c3ca20d51062e8342413020a83049887cf41a4208f09459c34741a26091304118218c18b93733869287b1414c631811dc94ccce100217f106e18200c1a2625e918b28286c18da168904398e9a43f96393106a085c52546708231919c798c18b922338bb68274a786726d31fa98593a686717f10af985d2c64060d089819c2c9419261e0705738a54c13c927d38fbd827ec2c721ef899e9c314c3c4a09e49ee9ca844140d2dd38449857cc2fe617b306b987bac1836089b18848790a6da73153044949b4e45a60b249d69c7b6419b20dbd0fc148b4e198a1fc51dc98253a69a71ff105928f24411120a2515888fc8a7ea708930bc58346c60252753868d8ed4e4cd21e4295a9c32f41ab9335396098346a46a70c8b0ff44f54e10ca09130be985f124aa70b3306294e54e18c60b9294a9c5d1418a531538f758306c1286165306894d94e15ce265397368b38274a7084904f24a94e11261f0b064582a2c2f660a730f398346c2bd61e1b0f218fe4e12860d13048982f4c59613b93844985d2c1a360b791ec9c298c17252d938ff882c94192608490fa28c64e71da161c90c9c5e6c2c753e938692829443da21e4f05028b84a552716d106204ca4e18020c930b168ed0c188216d105f88e70c1bb626410bb687a6c2bda27ec9389c5f0c68263a1306894cc4e11260c5506ea828ac3c5617b305398346c2bd60b931f09c260c3c852e1386118d84e1a260ab91d09c286c542708730f254c84e18021fa106d082762582717b30b254d04e1a4a0a050be187e141171301385c9834941b06232097f1c30043be20bf104d88d40257c70ac910f14cf8e1a4a0893050285e141a260913043285f0c2fa60b9290f1c7fc4164a0c930fa4878943be20ddb0bed87a6c2f3608e70b138938e18a61e6d0b0e4a38e3c0a0d249871c8d8c3c86094317c08e58c183617b30f358346c5f8123638af58898c14e60c6316b64958e2c7a0c5c9cb1c347411260913068982f4c2c7a366d0bae8e98e17263fa1062e4c98e17ba0d5c9131c224c3dd615eb0bd9829cc1a36161b15c882e4a40c70d1d05d9825cc2f660d73051587bac2ed60dd504a187d7418b935a3862a8f08a4b470c411cd1c26c4152216c898d1c306c41a2161a9f51c3494100a0963048949a8e76423aa38bd18e38255471e370fa682cda45470acd069b4f28e3fe20b25190885e6c2fb6) (ReplayFast.packedGroup 6 0xb9305e18584a725f0bb3063985ecc14e61eeb17fe8250a6c5f171b0bb58d1da745f0a2b0f158b53c2f660a730f358346c2bd634769c17c850c3fa9282f85d98933c18e5202f852a831727f9f08010692834741966094311d689da43dd617b305d9879ac14aa0c5d14e7c345455d931cf868e8200c3eba175d041a8b43c5a9d3acf86928224c17263de705e9828143c4616129267c5ecc14e61eeb0b8d8853a419f0c5d06b58bd3e14e6171b11f349d3e10e60a730bf58586c2c262d6713074b53e14561e2b0bd9829cc1a3615eb10a7c8fb43c853e4f968b87baa5c9f0d2506598c93c529221429527cf224792d324f868e8224c431e2b8f05498813c709f0c5d1ef38ed4c3cd5204f868e8ee3c2eba0d1313c7cb45c18353b8f95848850a571f0d1d044982e4c6da617b30f358beec18ba0d1313c88c102431f0d1d068d85c6c2f660a730f758306c1ad628f104a14f23e18ba2f9105154d23e1a3a089315878317412d60d6b0439829cc1036171b06718d83a561f0d1d040185d74463216129687c224c1456092b0bd9879cc1a361e1b05c982f4c2c25360f96588584a4c1f16530f114e83e51c61eb69507c20043c861eeb0bd982ecc3e5609810b10829d2501f0b4906844c03e1a4a16051ffbc34943c0a0a4e9bfbc3474106a319d0fea4afde1a3a08350fea822543c7a3f910be5497de1836161b14fbc5ecc14e61e6b068d857ac58ed36f78421893dc2c393af78ff882c7410860bed06648c0cc1a323ad2927bc59b42ee938f78f6c82b6417421690907bc3004163a08430620835742c720afd16bb8249413d215f896bbc7ba414c208d90bde4e5de18020b1d068682434187a2a77062482f04116a0b94953bc2c9419260ad304a28368a58ef1e431a3bc3474112609830b4182e4c60820c5c9fdbc5da418b92fb78ff88e2dc11120c3b049d87a6c14b60c270f73824743c3a20d706494a6de2cda0d950486486de3f621fec9f5bc2c746e6e0c929b5bc7fc412ce3b3715084aade163a0c930f8982c4c197a0ac30b198304a716f0c0105cd85f6c3be20bf104d888e026e6f0cc3056182c4a766f1ff105b387d9c2f360a5b0b13820ec3c3a08c90ef84a4de18021ff1058e8324c6422179b0b6d85f6c17760c6705b389a8c3be20bf104d8823241b6217490b18878742f820c27051387a6c1b3617bb04bd8239c14f60c53062c82c645dae31d7858985c4c13ba17a2976bc324c15c60a330ef48276255af0c1305894cb5e7d020bf0916bc7fc413121f8905f88247471af22e10bed4a35e1626179b05b34835e3cda160d0629858cc16252757862a8f95a76af17f1044983754145617b30af9836ac1a360d0905c982ac416c60a8c9f2bcf15c66252e57868d85c6c2f660a730515831cc44af21431ece4f15e693a0dd4962bc20041a4a0d1d06598250c3dd609eb0af585ecc10e60a7305d987a2c3cd60b8b0f158586c692e0d130489833745d2e1de505f2837525d2f0d1d062e834f42cc623ad0afb8215c42853c979ef38790a592f332306924d25e100217f105cc87a6417c20918904bc5fc45b620cf10478825441a120b311bd3821fc3f7e23ec968bca92442853517868c825ec1b4e3ad2948bc366c133531178bd182c4a422f0d1d1d0b8344c122608231dc84e85e442e0d1c950bc3474516622178b3e821f418b92c179913826da682f3f730596822fa702f0ca90b014a05e14e60bf316d84805e1b3615e69ff3c32542cda16b49bf3c309c123927e7859287d1444652be78bd98346c47cf098305c94f79e1a3a0893137382e4c1a36171b0bd9829cc18360d6b12b18244a4dcf0d1d044982a0c17a60c5d12b38244a59cf214304d48286249cf1ea904c04e39e628639ac9473c224c3cd60d1b1c354fd9e100217f106c885e4419713b6786898e84c19713367843182e4a46cf0d270f4d8329a5acf0d2505028244a4acf3d910f354e59e10020d1d05d987a2c2f161e6b062e85ea4175209810f0c8c9b244cf3f9d05214f19e2fe208930fff87a141412160905e48920a40cf17f1044982614147137a78bf8834941492338895d3c347413e6207106b9858f41236091292d3c347411260cf30b79827cc2f660a7306b9879ac2bd6091b1c858244a454f283b051b8d29a594f383d050c4d29e1a4a25c706898306c1436161b0f0d8246c2f6608730539879cc1ae60bb30af98212c3c9615eb0545827cc7c4e1fd91fd64f89e778e342719138c144182e3a4710634c89e100217f106c882e442ee13427869282c94154a2fc71f5d879dc1a0a0a7697e3c28e45b6208b914234ef1e19ae0d250fec8200461020b6905b08b61a4b8f3051066b820047e0e3ac71fd68aeec2bd60921158c4eb1e10023f8714238e91c418e2db105f98d00c14e6092105b08cfb2418f08011da3824843e422b9d050c4ed1e100229470bd987c2c61020b6118a1826046ffa0ce894a3c200417660b0b04c0833a416c23d0c9323c95ec10013a47840083474167a29490fb48244c13021e1b05b08e462508f0b250f8b834142e2d3f87840085f0c104635db18408248416c2358714a48b61e182e09809ac3c20042fe20d25068e8224c18ba096b06b585dac10e60a7306b985c2c2e360973067482e4c1302396906e285f843fc226f09f83c2da42ed22bbb118385f0c10462a3b1b5d48c1e1a4a3007045283724139236070bd987c2c61020b61060b8b0826c0f084b0ba58beec18720a63048985de43c3609711c8c4901e3c3a091d0ef68daf2600f08010bf8834941a3a08931ebd82f843fc2160106048abec122609790531879e45f7617b3067987b2c2ee2086511b48254c74c52afb86928347411260c1b050d8586c2f6608730539879ac5f760b8b06658372c18ba0a930f62821942eba26c89ebdc20045cf6091312bdc306c3c3617b30f3982ecc151631ba973dc20041a4a089304bc8298c3cf22fbb0bd9833cc3d9608f1043282d8412a609811b8e82e4a5f770d1d0449879ac1a363fb295ddc200412ae3fad0f75857ac2f660a7305d98322c6377)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x266d04fc5c586163a0c930fff9228412ba1ec3042987d5c15fe6a013c5097a8498c2173f05ba8be7c2ffe3eb705b38dadc2f360b6d0b138247298c317f10ff882c941a3a163d059e8790c3dd617b30af985e2ceb423eb70bff943042cc6081f063f821c43be20ddb0f4d830ec2df609f90662820943f8a08890fd7832242eb20c9106845d68618021ff104b387d9c3d360a5b0b4d830ec10760bf10ef89400499420c7eaf50c30043fe2083f158f8284c7d6e09670fb387a6c14b6169b061d820ec17e21df12800831fca9424ca18bb19e304103d54a1868e83174cd024100bc50c5ab43d5a205f041f52286f8420d1d0fff9a804dc42165722909bc862dfe09ad0696832b41bbe17bf055f98c8418ba1e6b0bd9828ac44ad63218400834742c7a0d3d38c08b53c3faa09810b108a3b28a430d1d0fff8be7c2c7a0d3d0b318b53cc24317bf04968377c783e1fd4b710c34942d5a162d0f569330440be72c10f6f568861a4a1fff0b3f858b43d5a0bbf396085dfaf8431ff1064987ffc95820dad05d68315c1b9e167f0fc99a8042c3a0c2705138589c3d360d9b0bcd85a6c10ce17db05b382fc43be275c10ef7821c476020bbf0bb79b7042efe4101051e8bd7adb830d2505028e77aeb8308010600834941a3a0b1d286085dfc5ebe3fbf0589828f414ba09df062e912043cd60c410ffc85ecc14421f0b05159720413014ac184eb90b02e5831e051cef54b063be2266d0afc50b063ffe6b810f9b90304d1814cc1902f830fae9830c930bc98c272c9832aa10f0e5130676022c96bc60c36c42f623ffeb460dc3045f3e4100b860c7adca1830d2504028ccfa81830a3d37a08798c3d6d6f41902f87adc11261663043182e4c14a6444120a098d04e6831fd7043882cdac6830b250649877c41bb617db0f4d85e6c2ef616fb04738781c18a61fd70612827e413ca1eb90b1c50506164a0c9305f88376c2fb61e9b0bcd836ec2df608c704738314c3fae0b370612821c42bda54410efc8ddcc2bd21f59136f551062bda08d50f265110618020b250649827bc3dbe08710ef88376c3d3616fb0f838231c11ce0c530af6830943c9a1df9063085b52d7030a1321009a804fe020c170f1b834749d02163d069e8b53c705d558185928324c3c0e162705738279453c2161cb8c0c20041a3a163d069e8b53c1baa0d410fea53a061a3a0c5d135f99a063cd617b30f85828ac3dd61e43069287fe442865c811ece8afdab90308010fb0820d411820a18aa40c2fc4a0021df0a240c2f441ba217a2ac40c30043fe208890b3885b443db6291706205fc0682020a3d17af85e6c2c7679012e8082fc43be20c01398094c04188173018bd887f5aa6031ff10b68822241b621fd6ae80c2c741bb6083b0f4d8296c1a4e1f671daf5e406163a169b062d87a6c14b609670f938ed7a82030d1d0449831743cd6096b0bd9821cc3dd6081b0f2182f4c11c56a01868e825cc505e0d730b1e8a97284031fff1fdf8c9fc2f36163b0f038371c104e1627177f82fc43be22fff0f9b5c0061b6236bea800c30043fe21fb11f5f4fffe6d7e0c4097ffc30043fe20b2506498e9fc16ea32ff0620826c43f6208891cffc2e241b12161d04f28fbfe1a661fec977fc20ec4efe0a5b0fbe87d9c2e2532ff8ff882c9419260bf10ef882f442da208890fa48232413ca161d1bbfc7b4c19d9277f858e8376c10761e9b052d8349c3ece0d5d047e85c4a72ff0d1d068d85c6c2f660a730f75835ac4ac61e429d3fc7fc46e0621de993fc2c742d360c5b0f4d8296c12ce1f2713ee85c4a60ff0b6306b189afa7f7f0b6717af87df42e2527bf860087fc411ce0ae70f7387a6c2f360a5b06ed82e6c12760bf10ef88fafe18820bb11b5fc5b44111126bf868e8224c18ba373f0f3582f4c76a52cbf8bf8834943f0a2f010511829e42d8a0cb90fa8834226e7f0d1d062e87d8c4a32096a999fc798c4bbd233f8b2a87f527a7f1ff10b4d82e6c3d36179b06ed858ec17e21df104e88d8fe17620888931fc2c9417f20c85058287c14487e25df0f5b4d0fe7c3e0d78921fc34742c7a1e430f75857ac2f660a73068d8586c3d6e08930f318218c1a26222906374d77e4bee091292efc917c112539df8b318318c6b3d31df8fd88310243bf0bf1167082e24642136df85ba82bda4dbf1ff105928324c2c760abb0f038589c15ce0c530b12857b4434209e516c9822225ebf0b1d0b9382d9c76bf0d5d0b89827741625235f86ae8f57e3d360d2696afc59b4192a091d06138289c3d360d9b04c387e1c7851365f845185f4416260bf10fb38296c10753c5f84638b17e3d360dda9a2fc8b842c39245f9acf82a4c60bd285f8f368274a60bf384f068e4817e182e2b1e9fcfc97dc1a252f9f86928347418ba1e6b0bd987bac3c861e051b698f79a6b3f218f15c74967e793e09831b4f83474475a1fd518e78f23a6d3f0c551fe783494691e2c6f04028ae3a793f0801068e8b53c505e1e43041a87f543dd616550bd9826043cd60d15062e4ac7e116e0d250f5b832cc665e2aef108f85c6c14e60c7310a14847e5c3e27ee9f0fc5b141a112e1f868e8224c77de163d054182e4c2ca639ee9e0fc200414aa168316a78790c1baa1eeb06a085ecc541e0b2b059a49fbe57de3bef94178850a57df0d1d04498a7bc1006175d05c982f4c73df278f0b094a7be1a3a0c5d0bb5835cc12e621429b77c224c2ca60d530bfa4abbe1a3a31cf16378bebc56de0c5d0f3585ecc14561eeb05f58306c3faa1e431d6783154415d2b6f868e8224c62de2d4f0f2187f5413d615eb069e89d3a62df0d1d0449878f42c7a0a830fea82e4c125616530f398786c2c252c6f868d85c6c2f660a73051587bac1ad63faf9bfb8790a5f5f0d1d04498a6bc3faa0a2b04958b53c2f661e730f358786c7a5e0c5c94d7c20041a3a2aaf06aa878f45a9e282f1f4e820d2555f0d1d062e879ac2f660a2b0f758306c7b3a1e431d97882be1a4a089305498db4c100a348e9d97c34943c0a3de69997ce4bc42863fce9e97c2a0c2c7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf134c8877c285930b1d052e99d24b51209230bb69132497220b12a264d8e24764209d31d0e8279c2bce1de70f4d8366c2f360c3b053382f6c9822738905f859d263fe20b25064985e4caf221e330b19827943c0e09070bcd8296c2fb6092705f882e242c396549860087fc4164a0b1d064988b5ce0622fc304f2831048a620bf10ef887b44171209d106d085ec43f622ce1048e85e6c184e0a2704dd85c9c18ce1e670f4d8366c2f76097b0403829ece0920a5d17af878cc18257049858e8324c1aba38e105348ea8c11a616590bc9834649a621ebd20985ee26a5820924adc4c224c18e62f4f14175ce263be25001060958e26180209670fb387a6c14b6169b0533820ec18821df10fd885ec4182569898fbe85c4c2f7a09670f4d8229a83130b1d06498314cb51208e70573829743d36179b0fd38ea8ab5130c0106498314c11ce0ce7057387a6c1b36179b06ed8599c1736228117af877c463be0c12ac44c2f043f2968898491823f43e25708985de878d2a11317b91b76878e281130b253d7882fc41bb60bdb0bed87a6c1b36179b047382cec2bce1e0704f28e83c3dae1eb7228493382ba130b1d06498210c14b21f990b698970a8a130d252298825d43fb20801068e938243bca0be5050f8357c3ebe7ff0a704c2adc106e6608ab04cfebc12856609a5048203c40be0bdf05ba834fa94130d1d0649930242eda0c5306e98d67c2e3a5170a604c3124ab020937065a8274c13863f9eac04c7fc4163a08430bb687e24e7e225c30fcc5ffc62f3e0b7505b68367c1892558106ea832d414a627e716a78270c5a1d73f18ff882c941926176d0fc48314c14b21625058c5d7c61a3a08930f358346c15363b89062e5a7c6164a0c930bb682db418a616250f575fbc61a2609130411922429de31f6d0b865dbc616221f6d062459bc63f0a0a6ca378df3c41a497af18ff8829442da21ed105c48274413124cf126705f3c63f0a0b850b018c62299e308010692834743d6e4d713eb882814116e4f713cb8877943fca085f3fb8c308c1a2623910efa53dc61a3a08930fff82d0c3e86169304df8344c143608730f55831ac86e30a6d0afa5f5c619de08ef0b379e5c29ae30801068e878a416523e930b675e5c6b0e256713638905c460a25171866b922446bbd4171869287f649ce208231fcf539c61ade1fc31fcf559c61a4a1ea504028281414de0a7706378817c45021e6f0bcd8b38416ea096eb638c5fc41126168504c285c7c14de0c231db3561c618020b2504ba9c0c45f86091d16708279418820c27051385e6c8a621e9b06cd85c1c2d0e17270ef88261c3f0e08613758834941a3a0b1d049b85cd4856217d704da828143fba0d5d051e831743cd617b3060d8344c18460d36b758c2d74c56216350b0a87e542e6a2c9704da87ff42fae082304d4897a2c56317952158cce44126d7cb18b6e85ae411d61e7306a55d2c63c8652911c4c87baa89631ff1059283624168a0bf1068c8376c3d3617baa058cf28cdba17f3186498589c15ce3ce10b0e5dcc6549e25deab98c7fc4164a0c930b0e821241712096d0bb682794dd2217a30629831a4184a2f02a698c30042f621fa10b6c824928a630c9306ed85f6c4c821e9b0bcd834cc11ce2652a098c30043fe20b1d064982fc43be216d10f6882e2413a20c41048e8b3842f620c270bcd87a6c13b60c6705b38bd7c1876097b040385c4c90a208bd24c885e4c124970318ff88781c120e179b052d85f6c124e32d6a7e8c300487a232111b5b85e6c2db617db2a6882fc4f9220d8117db858c287a31ff106c48212473856dd18ff88324c111232111b5b830ec7922179b058987a6c2fb61ec7061382fc4123a0cd30b06833b29da31ff13e6885e6cab020b8904b682fc417b6083b06cd8296c10ce1f67188b5f3462fb60c6705b382fc4b4220b12aa68c3004163a0c9305cd85f6c18ce0b6717af8310417e20b13052e82b4c89016f51868e82c74112617132e80828f42d7a0c5d056c879ac1ad617b3053987bac2e3609430f2182e4c17060a030497595463fe20b253f2885e6c2fb61df10fa48232413ca37230b0e5f9463fe20b250f038589c13ca0ac90b0e599463fe20b2518f0911442f3617db1c5b877c43e9209e50b038241c1b360a5b04e38249c19da161ca228c2c9419261e0705738cf4a90a30b1d2bc882c4c14ba17a2a028c7fc41712081d05b682fc4dd221f2eabc8c7fc45ebe5d010bcd82fc417125580a5c8c7fc412ce0b670fb387a6c2f360a5b0b4d830ec2f8e1627041d82fc43be20b8934c8d40044c394991860082fc43be250012c4092a441b4216d8b748c7fc417b617db06cd85e6c14f61627052c87e242c394a91860087e842ce152918f21830cc5dda1eeabe48c7fc417e209b905898259c3d3664918b4d830ec5fc60888ac48c300481221ff0a448c7e8c4c7e397f065b9084281230bb10fd8822241876163b0f4d85e6c1bb60b9b19ee83102b6231ff10ef88376c3d360c3b0b238231c11120cf50ef6829329a231ff50b0e5d44618021ff105038581c3c0e1e9b06cd85e6c2d360c3b043385f6c16ce0bf10ef882c4c89020c4104d8822243da25a1184e885e8ad4231df106ed87a6c2ef616fb1c2c50846164a716104b29ed84a8214c1185f8973843be154118ff882c9419261fff350096f84175a17ad0b3f968841b66177f2860877bc5f3e166305df821c43be23c5f052656f8618020b25058e87ffcb3c217290f9485f3c1b6631010f178339ca1820d9b06a787bec3df159e185929d38499c20db318808239c15ce1ee70f4d85e6c14b60ddb05cd824ec17e21df1280097384c5c21eb6b970cbf8c3da20888b170d43045f3e16630af7573863fe270011140533863ffe1f36ba70c34743ffe48e12c708595cde4158e185929a3861b661eb6a470c34745f3e163d069e8598c5a9e67610b56858b43dbe08571c1759d863ffe165730905ed861a4a0b25058e8324c3ffe1ec3057f836cc2ffe50c1040f995842c5a72c1063f595865f3e1663063f821c43be2) (ReplayFast.packedGroup 6 0x1ffd0457832a4170a7cb10b5c831745f22164aa602c224c14c6397f05c959016163a1fff04218587459c20aed0bc6825d4f6f209d505ba8b25c9ef20d5d05d1829a4147a27e7182887ff43e0609430fcc87bac13d615eb0b0c85ecc10e60a73042587cac3cd60d1b0f2585eac2c360dcd0be69a3e4adf25ef9045b92be2bdf30d1d044982d0c2e861e12ab7cc5fc41126168504c2829bc18460cb8a57cc20041a3a089305c99b3e412520b291e195b3e61a3a0c5d0fe18784c14c61e770637828e492b168f984008347411260be50bf28287c1abe1f5f11f3821d29ef30b1d1da8878d413ba1edd13f35ede6ef72697922bc90de419be085f05668367a86f30d2536bc858bceaf16d798692955e4eaf31fd928bc555e62d9e0acd0467515e617fe09bf056687f7ad2f3099f0b8f82b34123d5179869293ee4174627e70ffe8250c725e1eeb04f5857ac2f660873053998ee43c960c8b3fdc8c644592e70793c3c85b7c3cde172f0fe182ea4170a16b8bc3cc2b343dee1f971673835bae0f3170f046b830fc59ce0aeebfdcc7cfc147e0acd056f53ee616ba47b8bbdcc57fc17be0acd0b5f51ee61a3a089331dc85ecc3dd61e430b418833ac7730d1d0449879ac1a360a9b062e82e4c15060c333af88c1fc183d59b98f018b272d3730c930f19906e2e3730c0105038ba043c0d41b985928324cb9721df106ed85f6c3d36179b0b238231c3c0e162704f2834cc149a0cf52670825b42c395cb9860087fc43ffe1fb1062085a6c7a7e1e9b3f9c8376c184e178d05f882e242c3a1f36bf9cc3004164a0c93249c87a6c1bb60a070ef8827943f620d33299c83102e6735839267054ce613361f9b1e9f8366c10b60cc706a38a072ea730c0104b387d9c3d360a5b0b4d820ec55014939860085a6c2c8e08c70620833d43f62164cb71cc2c7413c66389211c83572cc730d270b9387c9c3d36179b052d8376c2c760c5b2a40508e6124644c90589570e6164a0c930bed974042f361e3315f0510e63ffe0911049f560e6163a0c9335cc9f7642da20bf106ed82f6c2fb6083b0f4d8366c2f360a5b0be38349c11ce0b3b0af38311c2c4e1f673d4c9b262fbb30b25064990b24c9b2179333a482b8cea224ed104f287b442c4a0d3305f88376c17b617db041d87a6c1b36179b052d85eec2ef608e70f5d829ec19f609a704338589cab021f67058c9422416da58091cc895cc2c9b358590bb698362f1b30b1d0ef8960a446be0ddab86cc2dbc1a9a0d6eb06cdc7241926582925c89cda48c3208d33b2c55d66180209e30fd885c4c18821f7d21ac989643fe1535984df8353410fd435986008210c2eea0847052387a6c10b6169b0be38789c188221b70b0e5256613520ab8b8acc20041286392f0af58850c13020a7305548cc62ecb30c010ff8834dc126e0b750f1b83534166e1fb10620989662d360b9b0f4d85e6c1bb60d070bc38361c17e2179504c48b272b0b30c930629975a415ce68a90bcd88a0280b31e9b042385dd2bf330d3706a682cda9f330d9f042f8353418bd679986929022499c21fd93ecc5ae66164a703132a4827942da2453105f85f666164a40990b6882fc41bb60bdb0bed820ec3d360d9b0bcd8296c2f8e0d27047382cec2bce1e0706238589c3ece09e522989f264f5330c930bc999d2415c65581177f98a6616da4299842185dd2f9330b1d06499b26618a6176d324c9e2641ab9649984918ec8413a57899ba608278c5dfe301ca44cc2c742bc617130b5e857e281331ff105928324cca92097521649b8642f26674905719d4449da209e50f68830942c4a0bf106ed82f6c2fb61e9b06cd85e6c2f76177b0f5d829ec19f609a72ac082c643c721f8905b6974244af96e19b8e4828f4b0521e310f6b968628c330d230451975a2b4330c17055b8324c98322281043885e6c104e162705738a272983368a92eb48294c2eda08b7066b9a062b03336df047b5a0662fe20d2504499cba42d0a0985050f85bbc14de17f92af4974a4113e0a212a149cfa4123e4be985ba82c7ae7d34b9139b48315413862063045c8850c3c9621c90fea557a618021ff106498278c3f620c410b4d82e6c64fe3d3f0f4d85e6c1bb60d070bc38259c1b0e0bf10bca9cda4131208d3164e82c7ae5d30801060083474fad21de505f287f943dde7b6904f187ec41882169b193f8f4fc3d360d9f042f8376c12ce0dd505f89cda42c560a5104e1821cc3d561df4bdb4d48a417e20a5104e89d4a2e6d33f61058e54da61882161d155085a6afad344a922b4575a61926418906298274411ce2c5f05f8515a618021ff106499a1a414420c412e9485a6c17363d3f04f187a6c2f364189193f8376c2d760c7b068385e1c12ce0d870bb682fc414d2179505898262411a61659164e82b7c12de45a9065487cbad0d30c010ff88324c8e5209e30fd893b441882176d0b4d82e6c7a7e327f0f4d85e6c1bb60d070bc38259c1b0e0bf10bca82c4c131208d3164e946a412de542922d4c224cb71221431e4f828641306331ca8d4c30043fe20c9304f187ec42e260b132768831043efa0cd306918234c2d360b9b0f4d85e6c1bb60d070bc38361c17e217950b9a826241b6a0adea254c34943ff20c0506375a2a619261ed105f88376c17b61e9b06cd85dec11ce0cfb0f1c8314c164617b8a394c2cdca4520bf104e89f4a41a6e080113ab96e247d397d29978e878daba530c0106208b6a42ce175298400834743bca0be50ff28217c18be462906cf87df4972217130f8987e8c13860c8d0efa836ac2f6616aaa314c224c1baa3b5705158b53c3fa63898a914c324c1bb617db0f4d85e6c2f8e08e70b138a272a8530801068e826a43d523580ac14c300419261df106ed85f6c10761e9b0bcd8296c2d361647046385f1c11ce16270fb38310418a6176d0b0e87fb413c66dc905898348c19e96dc984f182b542c9975c98bf8834943ff21fe90f8585ecc2be6174b1a1f5c726163a0d5d2d448349c164e17270f9385db43d360d9b0bcd8296c1bb60c270fe3858ec18b6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc20a3dac2eac53ee17aaaddac7ffc15ea17bf05a682afcc76b090d068687a541b455db5840085fc41a4a0d1d04498f48451420b8306848790c138a0c910f75877ac2f661e730bc587cac1a360bcb0bac82e4c10ca17c30b248784c3cea0b3d0446832842ea942b5858e8210c5dfe0ae306ae8ec8411fa1f13061e836d43eea0d34b45ad42d45b264ce0b85ace3dc180150b5857a97cd499c140b5861e9fcd61bba1f12af9ac3494192643d10b0e825d42c660933241a9a0d4edaa1fd9040085fc4aa6a663504408320412121757102f8265aaa6b08010692834743bca085d050f8357c3ebe0cdf062f8367c165e166f1ad189d5c140a0a03162b598d6a86a083706008e3dc3d6e0ab7069287b5c116e0cd7158f85abc2dbe1e6f05028c38aa86b1ecf0f6f8227c10fe15f7102f5a0d663ae0b1ca41ac3004163a0843299285c4cba020abd0b5e82b643df21775182887a44536e0c410510829843c620a37060b82adc106e0801068e967543c520929059482edceb92094eaceac22dc89520cd70f1b8375cdea20c0338ac5fb56cf32733926aa9cb54fea976d5bd6a829fc3dbe0acd045f5eb5695aa0c3f06a6836fa95ab1f4d10115cb5685aa1eb72c6a82cda85ab09d104b682fc41bb617db0f4d85e6c2f8e16273a6095602b1ab0b4d069b5a356126a163506ee87e52a1ab0a3f0f9f82d342c7d7f558fff85bfc2f7e1f4d05a68377c157e09d105f88376c17b61e9b06cd8591c2e8e0af5049f832543eda090ca6aac2c943e1a663926929db943f6208712bca9fe5413ca0cc526708324c90aa16d105f882f6c2fb60d9b0bcd82cec2e8e1627222a9f1542eda096d0629878cca7297c558600831242c3a0bc10fc682634121a5394a22ac324c9fca6ee50f198314a90ab0c9334dc96f1418a6176d30925fe563c0e71b90bcd85b442fb60bf0abcac211c188e1e9b0bcd85a6c187617db280082fc2a72b0b25068e8ca4c16ea0975374a85894d3725f151128828dc14820d9d0bce8255c101e1f1d0b4e8feb4175e2669105e5ba5619260843062996f142eda16d105f88376c17b617db0fed87a6c1b36179b042d85dec167609a704338579c2c4e1e870f1c831242c3a1e111ab685e349ef21f0305d18274abe2b1ff1059282c741926084306e985e4c2c4a69b91128829042da20bf106ed82f6c2fb61e9b06cd85e6c2f7616470463829ec134e5581058c821b43f125d09120e8220c172e1f5506ae82d74146e0b1f3d0a91856530617aebd0ac7b5cd3e228a1260a90854147e64150f9f5085619ae17f1181c87c441a114c15844982e4c72d22752b20ac2f0cb02a0a032028560561a4a09430f75827ac2f6608730f458f9a419363c610f0c53f9619265de50bc99a6e42da20bf10bed85e6c99c2558104b682db43d6e22a3056f5779619261fff062996f142da20bf105ed85f6c1b36179b059d8311cddca16ff06ef98c94159a0abeb772d14c42eda301cbb72c2c94192608430ef88376c17b617db0fed87a6c1b36179b042d85a6c12b61f5b06dd85eec12f6177b0b7d8201c2c8e08c706d38299c16761ebb067d82c1c2e8e08670af38781c188e16270f4382794198a4ce12298825d4ef4a6565062996f142eda16d1062482444e2ca1774b2b2c324c2f260d332ac08293412da0cf4b8b2c3004163a0c93062996f142eda0d810b6885a4418920bc10f08837041a3264650b2693de43c6a0cf506ae85c342d7a08bd0b5185b642c727b88b232c2c7410861f5506ae87e0cbf4a09250af4857e42c720aa30fdc57e96164a1fc50ef485b62ef4b0c01058e8324c10861fa30f198314c14a6176d0b0e82bb43d1a0b8d2cd285b441892091105e085dd43c6a4f7915a95669618020c4128d282754f24951a5844994c94d2f277b922bc962943da272a505d18274c3ffa30512a528250c57ce1eeab952c3494164a0b1d052e8204c3f8a64a505ec82e0ca94b74b1044959296135e16af0566821bab14b0b25058e83124bf0a4f25052e8204c3f8a0af90f48829829e4b0b1d0421835743fc61e390634836e42eea0ba3065a8274aa64b09d11cbb58c9619260c532de2823b488720c48a692c239c4f7e1e9b0fd88376c3be179258bb69d094c24a1df105ed8805cbc496125860087ec43f1a5368af12c3004163a0ddb05ed87f6c8a621e9b06cd8216c16ea169b058387a1c188208d527bc835743f2a0cbd0f1a5d0963ffe16f504e88373417e2086b05ed85f6c1ae60d9b0bcd8246c2e8e16270b0e87a343d6e0d0d04e185a8c592e1e12ade2c3004192649850ef88376c17b617db0fed87a6c1b36179b042d85a6c12b617bb04bd85dec2df6080704c38231c2f8e08a706d38239c16760cfb058387e1c2e8e08670af38311c2c4e16a706208314c14a66cc50f5b82adc9e896cc5868e8224c3ffe1efd04fe87dfc8a62554504ba8275411aa0c43249c857ac2dea0a730bd5837329e8b1fff3da282a7c8a624be92aa25ed16163a1fff2bc2955141bbe0acd055f8274411da404506ae82b542fda1e4caaa2c2c741086176d229885874dc8a0c4904e8924e415aa0d5d1da8966e42ee96e45860087fc4163a084304c497e141a324445249c82b542f420c6106ae87e0c2db209252960858e4154609d3041e87ee2888b39770b469011441ee16a30b868274c156a0b94a022ced441946170cafc2c210c16221774a7c2c5a0c14aa0874abc2c7ffc13aa08d5249c879342dea09d104768373418920bab0bd585ecc14e60d1b0af58224c172630510bf688b5c12ea3e12a4c2c30043fe20d25064987ffc3f620871062089efc2d36099b05cd8f4fc18a61e9b06cd85e6c14a60ddb0b5d831ec150e1787061387a9c3f4e09e70fe38361c17e20a510f6882e24131264050fbf833fc179e1e5f0b7f82afc17de1f6f0566820141846650506ef5ac1611264c050f098306c2c3617b305398346cc77215eb05c987f4c3c856505858e87ffc127e7e050b9a85fb41b6a53390f0187d541ab97e05869283474163a1fff0b0a8ed441aba0ba3051e8e8746322) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff105e88e2dc188208890430830ec2c6a1e9b05068df9a99bb78dd3a6ec3004163a0c4104309a352f1bb0c0106c087f04684616350f6a82ec410e2500118558c70adebb0d250ffc8307aeebb64910ff855d763fe20b2506d887f1474515b5d95098222ad6bb0ceb0f9e52d763fe20b25064990574c13a761d0444830ec1476093b0f4d8366c14b60a07061387f1c3dce09e50b129447449c5415d8ff882c74192608433bce823243e921749342e9a2742c3a0c27051387a6c1b36169b0bdd825ec1b4e0bfb17f18346419b208c50f6c836f42f261f82b42ec2c94163a0c93042182794cca20a070bc987a6c2f763516bbcec30043fe20b25058e8324c10860889061d828ec2c761e3b049d87a6c1b36179b042d8296c15b616bb047d8281c3d8e0c27046d87b6c1af60c070fe382e9c3ef6087b0f7383464e93a09e50fe285894a23a16710629858741b020da126988334c75221f83052e831a2e93b0b25064983194cc3a70b5197685872d13b451d330e8bf8c71021ec6b04ec324c2fa2671d1c5b90c742f361ed30bfd82312ce3b1ff10444830ec14761e9b06cd877ec184e1fc7368e50c763fe208c91a2f8e2dada3b0c930be8823142f261e6d130e5147619261ed3330e82314178e0a5b0ffd544767dfe0c92b08ec5f8cd421411d84128204afc3b0a251d7b82794cc3a161cbb0ed99443cda6550b30ecddfc1925461d8ff88349416120c89300687ccc11660cb3065285a941b4a17a50fd29a03499c2481d0f5b510763fe20d89042485e24fc99481daf069fe34f49a08b73cb69cdb4f7da67ed35f685d5c90da1fdeb3f6c245c90da08cebdf6c2a5c90da0d9eb5f6c5fc43fe20d1d058e8224c96da1e6f048f8265c17260d1b0b8d8226c2f660a7306b987c2c2c960c730625835ac2fe60d0925768270c84da0bf10b68827441b1216df21648588cb1d94aed8ff883474163a48ed0f6f93494ff2a6f4d052885b441b1216b92164826a4b1db0d5d051e8317291db08010b7693db4deda09810ba08790414316f6d86589adb29edb0801065c85ae414721ea9055882604d6db08912c6652db6182e486cb9b6c20042d021e810f078910414ee0d1b0b8d85ecc14e6164b06b5979b2f2db1ed105f88376c2fb6426d0f4d85e6c11ce0c472196579b63fe20d1d058e8faec7ece09c3066e83174147a0d5d213682fc42da20d892164509b61bb60bdb0bed820ec3d360d9b0bcd8296c11ce15e70b1387d9c9259486dab669d8b417e20ddb05ed85f6c10761e9b06cd85e6c14b6169b0b238239c2e8e15e706238589c3ece0af524968270c865a0ab7060082c74108662ad0b7a825b4121a172306ae828f42eea0a3706ca83104144240ad302685ecc16e61f0b0b2585f5c100254290b5c828643c820cd0b156d02b4f65a404d0400834741a36171b0bd9829cc3e160a2b0639835acdc1a1de505f293e641ba940ad84008347411261e29059482d3c3c9e504d045c51cb61ad66e0cbd96c224c14de166f05b7835bce1b22e5705c950cb6164a0c9304a282c8c8a994d2d865c8592c3c9617b3043982ecc3cd6088b3706524b6163a0c9339b482c4c1aba728d1d90970e44fce0c52bb16c7fc4163a0a510b6887b44171209d106c490b241aba0a3d041b8224c192655cd05c98346c2e3617b3053987c2c2c960c730625835acaf9a53cd04e18e384e6d2179b2ac085e4c972157cd868e8793c2cde0b6f06b79c36418ba1e1513ab54f3610020d1d0b5c832e43c522067043c95134dc1955cd868e8224c3ffe0b430fa18230c19de09bf29ac832e412960b4b0539835cc14d609ab21b855b363fe20b1d064993494ff2a6f4d0b6887b44171209d106c490b24ea720d5d04f19cda49da208d30bc995d64f1b158cd8bf88224c17260b1b044d821cc1ae60a0b0bf98a03ade9b0b25064982fc41bb60bdb0bed820ec3d360d9b0bcd8296c2d360b3b0af38311c2c4e1f6716c982794f29a176d22a6dea6418a5794d86008324c2c3a5581069999264ddca31df3c6c5f93617e20bdb0bed8366c2f360b3b0b138b64c18917a4d8ff882c9419260d270593998e43d360d9b06ed8281c184e1fc71cff82fc2a89b0801068e8779417ca0a1f27cc8317c8c521eeea826ccd4c1725604d868d90136106e23ecbfc6c2dd49b1a0d27059385c9c3e4e1e9b06cd85e6c14b60ddb050387b1c184e1fc70b1d8316c17e22fff0ef853636164a688d06ed82f6c2fb61fdb041d8bbfc3d360d9b0bcd8216c14b617c7047382cec160e1e070b1387a1c3ece728d04f29a8342da26c8cb946c7fc4164a0c93042487d1476da161cb646c7fc419260b8906c485874ab021633371c9d302d11b1ff1058e82fc43be216d105c4827441b1242c906ae87df4e61a1e9b068382a1c12ce1f95384485c4ae61b0c01064985a6c187617c72800831043f4208613486858743fda09330b199a622d21b0a270b138366c2f360b070b4387e543c695e0da1e89ae62dc1b0801068e8b39c42860c5d060c828643ed224e6b506c3004164a0b1d0649831943c660c53344483574e6d20bbd0fbe8348c19a61e352c4483122d01b0975267090f44d7321eb6b006c7fc41a4a0b2506499fb541b0a0c6506c482124128a0b450fa285e2489620bf106ed82f6c2fb61fdb041d87a6c1b36179b042d8296c2d36095b0fad825ec2ef616fb04c38591c118e0d2704738596c16760b070fc385d1c10ce0c470b1387a1c3ece163906298374cd16a09d5267a85f641bad4cf58fff913d412ea43d10f9b513d6e1ea7f750fff82a7c97d243d0b87ac7ffc19fe43d105ba82cfafeeb0c9320ba90f445b26161d05ba82bd42c660933385a8bbfc146e63b50f6b822dca1aa6975069285c3c2bee0877063b829dc4bee325d05028845ad2eb1f3f04b783494140a617592fb9fbc282eb1fff0fbf8595c2fee0bcf0f2f87dbc18020d25058e8324c3ffe173512fb90ad42dfe0a053f78976d41b5e5bb50f8691ed41b9a16f50611833d43c261fa3049f9c2d42f06093306ae82134152a08d506da83104107a) (ReplayFast.packedGroup 6 0x17b306b987c2c14560973060c87f54b902243cb7b1c5c4c9ec767630f895dd8e2e266b630f8959d8e163a0c930b718278c9c056b63858e8324c2e460d2306ae82b8c18a57d63858e85c9c16ce17130f898278c688165638f75857ac2f660a730f358322cdc1971638bf8834943cd60d6b0bd9829cc3d960bf316d88c412acc70b4504f25998e61a2375ca331c20042fe217e10408859d294c71ff105928324c3e8a084916165f18e1a4a1fd904708790c505e4062aa31d7e1414b16463869282e945b623d1d0f215a18e12e63930a431c5df41b3d706384c196e243c8640638af59f68caa455fa385928324c12da091d06138289c3d360d9b04738579c18a61f4506919926471c143a39b298324afb472bad2c515768e2be60bf30bd9829cc3e160c7306b59d28af3471ff10649822242c62093b052d87b9c18a60d230f3687832dd4742a3059253a8eb1225b10bb51c259c3ece1e9b052d85a6c1876083b2a4052a8e14fe177f052793494620142a3abe18289460655ca38fbd82bec3c720bb8ba51c3474ca0664a3860c9628c7f6d78a3846487fb2b1470801060c8eeb4d70570a3858e8324ccc724d252c488314c3be20b2306ed82f6c10761e9b06cd8296c2ef60cfb0fb3878e43e267369193182ee2ba470b7532a15b48e1a6e25f724115d48efc460bf0aa91c34743dd615eb0bd9829cc17661e6b06458850c18ba1769060c5f88ee5c21ff0af11c7fc4716e09d104445d88e164a1fc52bae827943be23e910f035a88ee686179b0bed82d9cb68562238f14824a43fd17c238ef18bd7ab847702334e15b08e19264d251e9f983f418a617db0f368d17ab0470d250f6285de290470c230f095c08e3fe21e6d0b0e877b4111209d1220e901129f8709470fa39b70aaf871ff10649858ec2c4e0ae704448b9b42c3973c386ed82f6c3d360d9b0b2385d1cdb870af505865370e3d360966bae1c2a842d9155c38ff88a9b459c21ded0bb682222d3870c010fff85bd42fa273430f3685a8c1b9a170d04e987ee413aa08210f9a82e52f5870d2504db94b0cf9860da5272154b0e1a4a0b7104d287dc2f9870cf30b7987bcc2f660a730f39879ac2bd6092b2b045630e3fe26f8306495230e18021ff1177f8fefc64fe179b0ef882fc42c7609d105e899d0e111209b106205ed0e19aa0c40ada1c2fc413a22fb6a5a1d740c3e2573438ff88324c2c76162705738b3843c3a1e6d04b69de0aaa877a4332a1c7fc46e0639032a2182fc43be2179b0b1d8589c59c21e1d05c48232411114e43869287e9447da0d1b19548b05af4874c4306005690e3fe20a870b4387a6c2f360c3b0b138b3843c3a0b6d1ac65310e19c20ae106205510e2e4e0b672d815110e3fe20c93069385c9c3d36179b0613858ec15ce2ce10f0e9be0e16da0d6d3bc1cf38411115783868e85da417d20c5d0b1185ae2d7070b6904c052e0e11260d9304ab8203c7f5a3d1d16d85760e10020bb305858346c130223ed05a8833c4594e0af30b7987bcc6c7a08730539879cc3d5616eb0af582a2cad070c1905a8820041a3a0a011dd68230415520ce9049e8290c6dde1602ae41c20041a3a08b10478833cc3de617b30f3982ecc3cd60a8b060c82da42ed220dca041c20042ea20cf11653833cc3d523c50ab81c7aa41352470384c09ec0e3ed20c5cad81c2c74ba063fbf0f89824d41a6a0bbd061e83572ba0727dd058e5b40e1a3a091306898598c7cd9650384008798416c20980ac81c20042ed6223d06b98798416c23abca081c2c74192615e30f719380e1aba092306295580e116e1ed71bae5180e16fa0cdebd01c2df43d6d5a0385be87cfad407177d0f1b5280e3fe20b251b5b8c8442f360b9b0b6d85f6c3cce0bf10ef88bedcd3fa0c010ff88324c9fa273fd05d88bf8c1b6208c90b188787413820a2706cd82fec97fa179305699cda418254bfd949b82312e7fb1ff106498222418760a3b0f4d8366c184e1fc70f0e87e342c661fecbcfedf0f47bba71fcb4fec279479463dd2b8fed87f43d6d51fd95f187fc2c3fb0d25065994ef43dae40fd0ff894bf411120c3b0b1d87a6c2f360ddb05cd983f4554552fd9c5b85e6c188e16271908923f4b1fa1ded1b7b553f6163a0be30599826f43c9958fd856f87d342c7d48fd8b36858743bda2aa2b07ecee04180140fd8692931f451c61fd939be820dcf6fa080f102f82f7af6fb4e7d373e823dcc2ea1e6eb9bec20041a3a08930ef282f94143e0d5f06cf837545a9e0a2b0f15824ac2f660a730f398346c2bd61e1b1fc9505f63c160bcb1e33579f6a23a09e4b73ec335c40bd4e7d8ff885f4417e20ddb0bed87a6c2f360c3b06238c84411127c7d0b3690a62f8fb0b253f9883514caa14c7d86928347411261f9d05a185d0c2eae1e0f0fef8584c18361e1b0bd9879cc17660a8b04958781410020d250fec9720442860c1904c0832843fa953bd866b82adcfb7943bd8f2082602fb7b28e30f6b834943fb251bcbadec224c1a260913108b85f0cb37b0c6310b45a6f62d062ba8a4dec7884124208f8a8dec20041a3a0893041b9a2f4edaa64bd0ef282f941abe0d9f042f8317c1baa23630515824ac128617b30f398346c3c360d1304898594c72a564bdaa1a822dcf17b39df1aef562f616ba0d5cb45ec200418021ff1068e9e4f43d360ddb05f8877c414a20bb10fd8822242c76179b05cd831041ba24d3d0ef287f941b3e085f0b3782b34fee14d3daa9e88a8c3c6d553d902f879bc17be6174bc9ec7fc418760cbb044483004163a0bb10ef6877c4b6220ddb0f4d87c1c2c8e08c70533833d4189a0bbd291e85e842da9523d859285b244342411cbe1ec335c156e4c3cb61ede37463bd4c3d860087fc4164a2f1d190885e6c173616db04ed85f6c2e0e0c870b4385c9c17e21df13d6e93374f1ba22810620858c413621fb1043083684127208890b1a828ec3c763c9106cd8216c18ca0d7b043d8f5443dae08370f5b8a38ca3bb0d25065982cdc1a6e1fd705eb8258c169a0ac50f348b90a8dbb0b4d11b15eb761802))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e430f75857ac2f660a731cb388d4ac2970b250fb294a2afc97087b1ea85792e1a3a0bb304b985ecc1ae61f0b0f7585dac5dfa0a18b525d212c3fe20c9306d687eb4193e091d3bc58309c144e0cbf0f4d8366c192a0d270fc38b48c2d69484babc582a148096778b0f8f5012e2cda091d061387a6c1a4e62b2bbc5c7b349715578ba22198accb716171f258556e2e3d9a083725c5d642ce06648b3060d8246c2f660d7305d9827ccb315758b865b82adc182e0cd7045b9262ab3172db10f66984ca93171737069299accc3e641f3222185e6cba0609db0bed8321c2d0e62b32c458c68c3d6e0cb3147194a2e8516590b069b50a2e180216d7069b877c417e2690b05a695c2ac9170d250b029f7cc149d588b8f5b8349419664b0b1471830041a6e2fbd0b6b877c417e2670b2b85db0f4166d670ba36e82d3412860a0306019dcc296170d2504829842c5b620d372c8587b341836091b381985ecc1ae60bb33c85c27ccc265590b8f669a42e1a260bc30fe19dcc2a2170b4d3c5e5842e2be60bf30bf985ecc14e60d730f75835ac11362c76a305c79ac1a363476ad05c2c94163a0843041c9802c98a608bd0b598c4043f060ce706cd82e9aa81708930f218250c14060c0335829301410662a8924115802e18020b252629877c412ca176518808239c19ce1e9b06cd831ec1af63213062085a541a2245f2a1f9c7bf451f97df38692878142efe55f30bcd987caabe70bf922609bd728be70b1d1a118b48c1aba0bdd0b2c5c7ce164a16e51d91587ce15ce7af2a0f9dbecccd663101047382b9c3d36179b054385c9cb9657af398809dccab5e708932b39889d295e7347714175cbce163a172705b38fefcba0615e315ee87c4a99e715f305f985fcc2f660a7306b987bac1ad6089b1bae8b1daa1e71ff105928324c1b5a0bad052b82fdc1b9e165f04bf82dfc3c7e0b8f05ba83214183a0c2735398589a86e70c010ff882c943f0208410fc8821442e12160f058785bdc1b6e0b7506428dc0c2be1617384bd835ec3d360d9b0613828ec19ce5b92ab39c34743c86094305418bd72b4e70c8522995a9ce3d36179b0b4d9e90cbf6562739a018342284e71e6b06b585dac2f660a7306b9833cc17e6097326e95e1ce3fe20c930bc9835b4f146161ca839c2c7419261723069188472bf6716872a215bece16ea44433b9999acc2f3616872e595eece19261f130b898348c76d973b38ff88324c2bda1ded0629822241a4627e6a6d9c26543c1975b38b4d82e6c18b679010f4d85e6c14b60967057387c9c9ec561b38b36832543c197eb385928324c3d660ab306295dace123a286105da59ace17363f990bcd858ec15ce58c316705cace3d8a0864a959df2cc164962b3864a8b48c5abd7cb38f829d48ab9670c01058e834d4126a0a950b4a9ed0c1ab978b38600827841b021ee0a459c57cc5ba617b31b69582cef4860b7505cd85e6cee656f338ff8858ece4a577338b1d8589c15ce6b9316705ecce98a65252ad99c79a411f16b33847085df476d22c02a999c224c2efa2c0305158af9c5a9d6d3386498589c15ce24e2aa99d0e8c642165338514914ce61fa5542bc99c309c2c4e1e9b0bcd830ec2fb66dd2b099d940c18326c33050c578ce1002092121de95e0aec67169b05cd8316c3d36179b052d8259c15ce1f272e818c9fc3e266b6333b19274ad86708010478833c43e42174104c0510ce10026223068e560ce1a4a1fd9040c9c0ce1a4a1e051529580ce1bb6093b36e95ff4e10020d1d05d9879acb1a577d3868e828ac3c56092b0bd9829cc3ce61e6b0af58786c18ba29890f215f74e2c161ecb1e335b74e3e5a5c52a6e9c23c419e208010bf8879441aa22388ace9c79b41a46170ca4e9c7fc4164a163b0fdd82dec3c0e0dc704138589c2f4e52d32d6982224144a3af6ad69c7fc4164a0b0905a2979f2a5a70b2506499ba8c2c3a17930b129598c19d974d3840085fc43e623708a269c311c2eea7342ac69c31741aaa0980a469c34941966745330298977a81a708010692834743ff25953372985ecc3e161eeb0f218a5c42d060c5d04b585dac10e60d730b85825cc428608350fea8595413020ce9046082062b2a7715310a19054a92a7615338a9d6e241006392eb0a9ce4c482a70801041a8a73c3fa96e53868e87cac3cd66253062e5994ee8a60d1d30299138c18b96a53a30e9e7f294a70a551ac05c94efe620888a929d1874c3f962538b418295414e97c53b62982c92b8a75e2305f85b14e190a6542a629d1874f8797453868e9a14c128627690af582b7456316853868e87d7411ba3ec9041a5814e1a3a6f930f1e824f447c16f93868e8790c5a9e15eb0fea829cc2e7a2190adc9c2474d72758c30f0e52e4e1a3a0893049e82a0c2c7a0c190f8582a2c2f661e73068d8786c172616530f095664e12861e4325f18280c3fa63a62b0c9c5fc41a3a08933a49824242eae5a9304a18790c97c60a03106756a4e1a3a1eeb0af585ecc14e61f2b0f358322c18ba0c19049e9198ae9276613055b96c4ac92720971cde8eef43e1a37a70f585224e1146166d0be89824e4ec2099517f45fc4e1a4a0ca905c282864b6ba08b8ab89c200418320a1905b488172b62753133589c34743dd666e31fc854c4e3c86168304008347418ba1e6b04b5835ac2ed617b30439829cc1ae61f0b045585cac12e60c19050c82cd415527ce304c05384e164a17050442831bacc2708010bf88224c172217910f048783c16024fe30f35825ac1ad6325d0bd9821cc14e61f0b0f7585c2c3e96171b060c8250c3c864be30501833a448820bd32c1153f8e1a3a0c5d25f187bac2f660b2b0f9582cd49f094be3868e8224c12861e430501824f415062b1cb6f1dcda49bc716bd3af1c228c4fa555e38bf8834941a3a0893062e82a0c127a0c190f858322c2f660a73068d8372c172616850f4282192cdc708010f75857ac2f660a7305d98322c18320a190fb488172f9c708010b908328418e94ce386458eeb468a154e3860185aa45c2144e38400879ac2ed6) (ReplayFast.packedGroup 6 0xd1304898798c14c62fbabcbdd6eecb2f70a8b1aed879cc2f863022a8bdd8eec1b4a417b86ba941eafcf70d1d044987c2c191617b30539879ac2bd6210b19b383172d4f75e9b3ccd529eefd6609e4b93dd768c81562db121399f1eee9460a8b0f3987bcc9ba5747b86ba8e8bc10020d1d0fea820d4fa760a550fa09fa6aa0f73a2f2b5d97eea80f708e131dd5feeefb760892afddc7f5414aa3c9f0fda95aec843640d2a3ddc34943fb259baadddcb39cffb64ebaa5ddddaecc77573bb8592832142be163bb869287f64a5757dbb85d9825cc2f660d73060d85dac1a262a1711145e6ee536e0c40acddd076cec7569bb858985ba4ebc571bb858e857b42dc6084d0b8982af45ebd6ebb84e8831229d77693b06895daee745e56bb868e8850cb2a6097314179aaee1ae61683152e5caee7d6e17fea95dc3474d47623ed068d85c6c2f660a730515831cc1ad60d750fea9054c405d68bb860082c743d8240b50bca582ee764239911c705fcee2fe20bb30fd985ecc10e60b730f85823cc18320a191010879a41ad21eb12a148202415a17d3b8400834741aea3a2f25ad9254c94a61fd4a29dc5f747321793b8618836542e19693bb2b18208c2f863de714738d76c148617b3050c82bac702d763b86ba92face5b6259ea31dd176cdbb66c3b3fed5a8ee1aea6652a51dc20043cd6176b0bd9835cc3e16097314285b0ee10021e150fe18344c18361e1b0bd9879cc3cd60a8b049596a6c1832243d0bea5ff6e10020c1b0f0d9af6c2f661e7304c0879ac1516092b2d4d5af6e1a3a0c1b0f0d85ecc3ce61e6b05459e96c18b96ddb84498344c12266d0305e1966f28bb77edb38ed83472b3b70d1d30ed8850ce3b7097314a48e972c3b77edb10a15076e1aea2e4ebf6dc3474176609730bd9835cc3dd60c1b0bb58244c1a26210b0bae8ac22e5b70d1d0b8e82954efa61fd4be6dc3494170a0ca9050c89c742d3154db8fa283122c9b70c2712d48289af1b70c3b0f1d87a6c10b6178705c38ce42c1b75a5b29ad5036e2eba0a42bfadce4c417660c7304b985ecc14e60d730f7585c6c2ed60d75257952d6e1aea3a2f310d54d6e2fe20d25068e8d1446c7a0a7305f98372c2bd62db10478833c4166274d3068482ecc12e60a890bd9835cc10ca1f0b0bb58306414320d690f2c8899af4b71f69060c5696e1a4a4c9b055283724e2c625dcb12ddb16c1a49425b8af985bcc19164b2ab62dc7e9447da0d1b0b8d85ecc14e60cf30f85831ccc265485bae81972cae0b77f9b1ff35416e16a25e9b3ccd95e6aff371f872fcdcff0412396f9b85a88e9a4bd36699aabcddb66c5b6215f30ef98d00cbb4617b3043987c2c2d560aeb0f7585c2cad056d9b8678833cc3de617b30f3982eccc135799b9b1e8c7747751699b868e8344c3f860bc3062e8f79c6f517e9b862e97a6e3cd60d6b0bd9829cc19e60bf31dd451a6e2d0e404abd4dd7e8c11115a9b840083474775a0a19060c831741182173d0bea5726e1aa21ea916535326e100217f11b1e823c419e20b310ba085944c4e5489b84008e9a42e822646b04dd760c151674a2bf8dc20042fe20d252f0d833c411e209511dde9a46cbb060981161085ecc12e609490f8587b2c3dd60d730432828642ed60a99062285aa4abc60a42b48dc20042fe21f210498830641a12389d0f855786e10020d1d067987bcc2f661e7305d9879ac15160981050c830642d527b02b10dc35d4467d421b8fea85ed414aa3c9eb60dc20042fe20d250fd288fb41a36171b044d85ecc14e60d730679831cc2fe60cf12df5823c2dfd71ff10649828b4480d57eb86208e2041ab547ebae419768c5b615beb85a88254447114beb86ba897dae7d763eb3359824dac7d7596b21b5824dcc3e641f30bcd85f6c2d0e17270beb8308ceb7a0c1b050d8786c2f6608730f3982ecc10961e6b0f2587aac18d616eb054594bac100217f106c885e44ef5552eb8400834941a3a1fff27358375cd6d61fd704b19bdac61022f2b0bb482da4bc660c5d04c085e143f0a0b15046888e72ded70801068e87aa413520981062e823a416aa69bcb5b5c2c94160a228126299682ce3e5436b859287c1498a63101047387b9c3d360a5b06ed824eca565596b859285b942cca0b650fb28335cd4d617db2f35c5e6cdcd761f3049b539ae1a4a0b850654914ac61022f2b2f19828e2d4d70d2505f8877c414a21e3121d596eac12de0c233ade8306c143617b304398212c2e961e6b0f2585bacef560a3904b193eac5f7a0ac52d9953eaeb6560d24bbd5c347415720cb904d491bc418b95bab86e887b44eeba1e9b068382a1ce9b943ab8600987cc888661730bcd85b6c13b60c870b439daac2fae3b0129598bf8c44861e3b04308368410b651dd3f25858d2ed5708010600834943ffe093906119d6f418360a1b0bd9821cc17661e4b0f55831acf1ba16310620832241442086104c0858d43d5216150b5c99bc42fe940ab868e82ecc12e617b306b987c2c2ed60a19060c826a47f6d5b2b85c2832a42d714b2b96d8984cae6570b4d059b54cae3fe20c930b1d8589c42820dad05d683072ea571e37370685f5aca57510b059b514ae1a4a0c2305c2832a41171492ba6929a8ac3f620bb106208ca4c11120c3b051d87a6c1b360ddb0f6d8221cf1ba0bf0b515c324c3be22a6d06ed85f6c2bda1e9b0bcd8314c187655c2ba15c335cd4960c37041b960aaf0572d231ff3560ae164a16d70b9b99accc3e641f322219012c2f360d370f2d8276c2fb60c8704a382b1c19ea6b4b29e587d94b11553cb85929eccc160a1f050feb85f5c184649cb0bd9879aca1960b3705a68e77cda4549cb860082c74112617cb0b5587bac183609432a059a42c90460dd705a682cdc9e9650cb06ae82dac16ba0a9505ee879cc980a163505558354c11aa08f50620829041a221f1506108294417e950cb868e82c749e960d5d05ae8c8ccda454f4b860082c7468460abd065e85a5463be164cb5a5c3494164a31a330a59eccc160a1f050feb85f5c158a1e6924118798c1706)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d706599176c126e637b30f9878dc2f3616872c155cb5e106e7757266b82f7cf8a64c533ac5834fa99af0cd70f1b9f14c98a6498b049b5e35e94060c651a695a35e17660c7304b98e4bc2f660a7306b987bac2e36176b2d795dd5e1a4a08b72dab8369419ae417aadabc335c97756b5784ba9b9ac2f360b9b0f2d85f6c2d0e0947056385c9c60a20837066b858dc13ae08b7292b8f77292af0c01059285f442cda15f10b5083104536e793b066085b043d820af50f519dacc10e239910f228f802a4af0d2504ea9e90cf8a61eb706599325c8bb60c01059282c74126e6fb33159834dc19ea41970f8693d2c1aba0b5d054a82f742c6a08d5062082904972e17d70f8288f72972f597b06118344c18360a1b0bd9821cc10960cab0f358792c3f961eab047a939ac3e2a0dd70efa8344414a20c20a0cbdcfac166d7e9786898244c19ba0b3d062e5da5e164a0db1041285be28d2f0b113d4bd0a5c16495a97868d85c6c2f660a730f85831ccd8cd429785b682d1418915c978b8d829cc99c54c979471957cae92f0873053985bac2bd6160304a15625e18020c41114085ec43d4216f8b04bddf9c17f20ab718289985c12ea6e6b0bcd85c9c2dae08b7066b820dc2c6e09d7312d9845c164a59170f5b9176c454e41fb3cfd9b7ec3fae0d050beb5645e164a1705044287f5ce4f617d6b08bc5984ca0608e122ed878dc3d6e5d0337d9824dacc2f08b7041b8335c2c6e09d70b6b9896c982e1eb7210bd176c54a66827245992caa982f0b250b82822143fae17d72ed18b6c4e02e427335fd5c05e2cc208e10f1b824dcffcf6fb305ba93f9adfcf6fb327f3d110cba0577e7a473825d487ce0cd7045b820dc156e53e70b6b5cf9e937a0800a9f3cc144feb67d28a1f3c34943fb208010bf89a79c1b220b910f048203c3c1e7ac32c0c5a79e116e0ab730f38ee742dad61e7868e820dc2dae3a2f3373825cc505e7153355d59b9ef5ce7d28a373d9bec64fd7ae7a0a99d1eab5cf0bb30639825cc505e17b30539835cc3dd6362eae73d182c3c856ce78ff882c943c8a09e5051287f1411121e39041885ee291cf09d7041b92d9aa1cf172705b392d0a81cf0d1d062e9ff4c2e7a2daca7b3c3004163a15e30ef183574187a0a3504d087b5296cf0cd706929199c3d4a0da51dce8213c3f1e168f20b38ffdaaacf1e070b138b3843c3a1ff105928324caa66321106998e94a82cf0d25333387fe4180a0c8f0447993ece5e56667a0bd87a3a8ccf0ab73e335e99e18361e1b048d85ecc3ce60d7305d982a2cf2157c67845b9319c2dad6c6786b598fea98cf40670b30834942c6e70670f5b832cc60a245db32815c19e11c21e372f3597eca80cf30512bd35fe9e164a1fc50efc8279465c216faabd3c200418020d25068e8224cfb8e5d270500829042c6e1eb706598e6b4df36682705eb834dce686179b05cd827ec188242a716d8857cc17e617f30bd9829cc1ae61eeb05f58306c1ad6089b06898244c42160b93150b82f4c81b61e22a153c347411260cf10478859443c6247270af982fcc2fe617b30539835cc3dd60beb060d835ac11360d1304898842c172622a905e99036a8e4f17f10592834241a621fd70fe282ba43bf21fa3244d8244aba4f080106928347411261eb706598e6b48bb6098134139189c5b6215f305f985fcc2f660a7306b987bac18360d6b044d8f42a8c4f17f106928224c19e208f1049885cc4c266691b0f858322c15160a890bd9829cc3ce616cb06e58786c7aa568278679827cc574e17b306b98246c1a2625a717dd5bf1e2fe20d1d0678823c412a209310684857cc2f660c1b11b48244c18ba163d14d85f71e10020d250b1b93d1c3f4a2db10af982fcc2f660a730f85828ac18e60d6b32638260469ba0d1d05eb95b1cab0e17d6ab63c2004164a0d1d050c9d28c18321fd70fb4832843f8a0c5d0b5482b741bae2fbd0bea87914c80d64c7840082804a0b60a193a5196a6c1a6e1ea90feb878dce68617d70bcd9cbca9e8f08010bf882c74c4b64f87306d8d8f4d4f60b3704789811c2fae780730a385d042ca20b511a01834241a6e0d3139a18228c3fae179b1c7082974f845614784008347468a24a3b04c0829cc63ba0bb30fd9859ccfe760acb06e585c6c2f6608730f399fc6c12a20b73048587c2c2d5608f3055582864c92608f50fd48591419ba0add1a5c5811e84e65c9b0ba88c774fe764dd2a7c3c2004164a0d1d05eb94a1c1272427335fd87f5c3f8a5c9b3cc3823c4737a1ef304c0879cc15165587850c8306413527b02bcc3c20043c6241870f909a46c18321e511c1e5061e1002408304c0834dc176673430bd985e6c3e161f7b04fd830642c7216690b7c54a1e100217d7244382804a0b60d3739a18228c2f36172705b387c4cba0663bb0f1b5221e1a3a490705d987ecc737a17b304399e01c16e60cf3048587c2c3d96170b06788286418320a513283833a42e3a1fa93f8d824dc1a6e166d04519824aca0f17f106928eef42cf22e3905685241e10020b25068e907ec13027807047882bcc3de65e1b0439879cc5f7a0dd7068582a2c12561e45050c83064e9461fa9065087f5c15ba1fc50bea9901e13ca26fd0f1b5e01e10021f310f9085cc4d2360b37060c87f5c15161de30f3987bcc19e20951069b9cd0c114628d6adfdc2d4c10c96bfbaed1902acf8f573fb8f358322cc7f764a3068e50fee164a0c8f0b828293adbf70801068e965ec3d5209a9238183062f3f7437b3a51567ee18320a1905b485da4a85151fb86398be84ff7541fb8f35835ac2f660a73067987c2c17e64b2ab37dc278ceb6546fb8f75857ac2f660a730f358322c69b952fbaa719ac4ac5f71eeb0af59f3ee2f660a7305d9879ac191654fbb2818d372c9f7179b30f98263af1f70b1d0ef19f08c16261713055e922642c9a16390451833d2def709a1062053dee1a4a0ac523bd55dee3bc669bb3e1151dee3cd2337cbdbdc7bac2bd617b3053982ecc84b5537b867a85932c6f721433cbd50dee3e160a8b0bd9879cc3c36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x761f859282d14f1dd661f85d885a428c3f0c01059299dbc3d6e2aa306eb82b34a95e0d370b369873cf15e2fbd05eb85f5c2fa21e452bf797bbcdbde161d05508309c2c4e1e9b0bcd87d6c2fb6169105d8857c2afdf0c01061d858ec3d36179b06ed82d1c184e0b9b0af885874fbdf1fb104c69e6eadbdf5eef0b0e8309c144e09270f4d8366c14b6177b059d833ec120e4697367385a8c6f415eef8ff88324c3bda15ed04449dbc41a760b3b0b9d87a6c1b36179b0bbd8239c2c0e0afb062985a8cd9cd4cef860087fc416220d1112d182222f1df17451bd0563be675a161cb477c7fc4164a0c930bc9879b4da661ded044487d14dd754f6f86d88ceb41219576f9b1f857c2cedf68d7353751dbe2c76162705739bfaad6df0b1d06498210c128e0ac7055382d9c2e2609dd067e87974157a164d0f26833d42bda0d230ffa8b0b2e2df1ff105898259c16ce1e9b0bcd830ec11ce162704449bfac123a096d0f5f569be7a7e60fcb537c850c879d4a6f8692832cc3d9a38e6b137d7e6c2e8d426fbceb8f772f8df0c170f1b97e64d4ed4c6f860087fc42d360c3b33a1511be18020b9b0bed8310417a209f0b837c335ca0df7acf041b9ceba80df0b25064282c143e0a16ef053796ebc42860bb30bd99f74ab75f59fb0545879cc82f973af855b878dc116e55cf23978284c159a1f4d0b6b834dc166e093705928324c2cda54af35298f4fc9a4a0b65307e8376c17b617db0f4d8366c2f360c3b067d82c1c2e8e15e70b139cd0c2c3a09750af691ed4f15e0c532e1185f5aa95f0b250f82912be2fae78af86ba8e8bcb5ce214332b18250c3c865ce73be792e4c2f660bd50f8585954a8520a18a397c35d4745e47b52d738850cc39e43cf17de87adc2dae0b2506429a94c8c3a0bd706eb82c941926442f2fcc87c349a4a6c2f0beb9958c12861e432e7385a0c2f661f0b05758306414322ce70b01950a414a60b69062987f5ce6821625308e5b0be164a1e4527519d88c2dc670a2a217c7ffc2dea0bcd0f868315417aa16153be79958c2fae17d104519cf0c17e177cf84008347412861e432e7387d742d0617b336c785f2cd49e0a18a1e7c3474112652fb2a719664cc32575cfa9c783472ab9f0b250672836cca39e4aa3052787c3482ee7ad4a8e7c2b348c1d61cfa37d8a5c2839f1ff10b1d87eec16f61e0706e38589c2f4e508f04445eb3e156e4acf0470878da959f083731675cb3e164a1fc52bbd58b3e7bba1e37068e85b34ee9e4b833c678b6c4c8c67d8f0af95e33ebc962db1068e857cc17e634030bd9829cc3e160d6b060c9893c18b9774f845b92e3c14320c190400834941a3a089337c79792ce89e624f062e879ac12d60d6b0bd9821cc14e60cf30f6585f2c14561eeb0b8585c6c12865a4f05ea83284949e09810ba08260c1ae20b930b3c96feab49f08013527c230411294a4f84008328417060ce8b127c20041a3a08dd056e836a4487a6b32ba27c20041a3a7c630f218b53c3dd662fb0bd982c2c3cd60ce9062e8328415ba0bd4b7c7c20041a3a093d0b9e87da4505e2d4f05ea8230413014b8f8f858a7dc1915538f85d98a0bc77fa7d8f8bd9824f46b596d8f868e87c2c191617b30539879ac2bd63fad062e5a63e164a0b1d045187914c31f38e105ee9728afd1f09d5278782c94d1c22f1d304755a3e18020b1d05cd85f6c2e0e0c870b4385c9ca1ce3fbf05f8877c4ba06448f0620821843c6a0c3d0fca5123e18020b1d06c087f043c6a0bbd0f6a5423efc3a0b24b047c7adcdfce0936bf87c2864a01e0c18b787c5e6cbf654f0f85098c144ae1f08b7055b82c9419ae5a0f06728c40411ce0ae70b7387a6c2f36085b054385e1c2e4e0b873087825d42e6a09372d3b834dc3d9a660f39955843e2e6a0837049b82dd4b4ee0d370f66994accc1f4d250b6b5183e1a6e41770b6b5683e801e2f1d041b9103cb01e0d373295824dcb486582ab607c2c943fae7341058293494d455440f8f66834dcb01f73430bcd85a1ce8560936a807c2004ae060d1ca007c25d410020c01069282c941a3a0b1d0449820dc126e6e6b20f999acc8886179b0b438251c158e404b067a834dc3d9a0b4d399585b5c9e965177058287c141aba17d70feb82d743dba0ddd0611975dc2c6a0c5d046a879ac12d60d6b05b585dac188217b30439829cc3ce60d73052087c2c2c961ecb0be585aac18361f4b05f985c6c155609730f8a9208c11ea0981053182da417262f2b060c8b2fc19521e2104528375c1af20d11069c9dacc10da0bf4aebbc2c74147a16830bb48798c1aba482306ee8306c2c6a17b3042a9ad72a2ef0c01249587fc282ef0b2506728c40411ce0ae70f7387a6c2f360a5b30195e9de2e6a5a77864a9e0aad4ef0b25291b85ccc12ca0ce51880836cc11ce0ce7057387b9c3d360d9b0bcd8296c1bb61efb05cd85c9c1276633704ba858dc19ae305104eb956dc2cc208b7055b87adc106e53b70b6b9e90c7bb953b7869283474120a39ad22ed9a09c17ae41fb325b556de156e1eb7041b822dce56e0d250b6b9349498226dd3295982cdc3fae0d370beb85fe486f63ea328fd8306ce7d617b30f359d4aae56f0d25048283474106e45db34138e39c83f6650305eb992def3f61fd73f9b8b6c42be634030bd987c2c18367e97060c5fcde163a7a670478984cc12260d130f1887c2c3f4617b30efc8346c2dd258bd3f3d58cde156e0cd7045b8c144106e163704eb83494fc6e1661389b9e90c3d6e72370b6b5c4de1a4a1e370f5b8781491a57e37ad1b93494a5666dd3069287adc2fae0d370502994aab46f16d70f5b83494e46f0905210b548dec12e1e71055b9ad5c2c6e09d7201b822dca86f3051241b9f4a2886f176906bc82de42ec616b0a41bc20dc19ae76bb28bd83492806f0d25068e8c144b3ae1661045b820dc19ae45d70f1b9975c1b4a23ed22718346c2f661f0b051582864b90208350fea82b7481cd65d7a0bd9994a8baf60b3049b5e75eb4e60b24acebc2c94e5ae0bf9064287c14116e0d25041b8335c3d6e) (ReplayFast.packedGroup 6 0xc270513ac4043d360d9b0660830ec6ee60b3b0444831941891dd418592b95051a820db36d0082b3b1a830d250b17832cc159e9a016d0079506164ab941067283215b4029600dca0c2c95d2820db36a007a5063fe20c930421b68052c02a5816a20b29042f269e410bcdb390413a2088969c0830eb3c831ff10b1d8589cb1ddce41860082c9413b617db04a387d1c16ce15f1057a85a853902a601588089474184a1ec166407290618029501369982bc42d42179b58808276c128e1f470f60a440539020af52ce9941cc2bc6090d6640825b47d19d441860087fc4192608436bc082bc42d421f49588087b0520826d330bcd87d1cb3a60c536820f4e0411cd90418421b4e04163a164706938239c3fce0af5564085e6c3e8e0b6727e1a9804d6c6209cebc0f1e04e776e7818beda9e062f36ac80e3c0c3004164a084305e885f4562021ea10550b0e043c4a16c9065db4e063d360847061385dd43c39c38186499b4cc2f361f7b04fd8799c16ce16393b4bb96041a46160d06298ea842c39e581b9b48ab5b4b030c010ff88324c1086f68105f682b241192ac810bcd85f6c3ef609fb0f3382d9c2be20bd10be8ac4042c721ea10b7c8aadc1a46160d0629bf20411cdf6818ff882c74192608435240834cc2c66ac810bcd8276c2fb60b6717af85c4c162616bd045189f4d390215f104e88583411120c3b7e40c7a6c108e0c27113067206180216a10b386b206108644d2e640c2c7413b60b6727e18bd7c2ce24de30b896920618020c935580b3c04e77616a1588087b0522020d2306298239c19ce0ae70f7387a6c1b36179b052d82d1c3db60947049d859c415eafa00e780c324c1bb60bdb0bed87a6c1b36179b0b238239c2e8e7343057a8314c103a0d2306866ac063fe20b1d04e882f442fa20889061d858ec12761e9b0bcd8296c15b60d0705a38259c128e1ee73dd982bd4f3460ddd05ca654063fe20c935480822241876093b0f4d8296c184e1ee712716a40612da09d10b0e8e35c2be1b101860095fac2dc19101860087fc4164a0c93066087b049f86179b0b1d85cec15ce734336998222418a6081d2a6d658062c7ea4010f9f69806163a17233f9a82c33f4031ff1057893dbbb403166d42006680610020d1d4e00b50043c52092905a785d3c3f9e0c2f0f67858bc82ee0d7d0fa685984b0659c01869287d7c18be0cdf06be87d343c0a737cea00c30dc66a2737f353b690061afa1f4d353b61006e7fe1fbd4c0085df4bdfd9801860087fc560020c11050885df487fdb001865b83004163a57ff040a830543c3e165f27ff85df4173d4fff85ba8bfb4146957ff8bbe8275c97fe09df287982df42efd4bffa6ff878dae7ff0c170b9b8285cdbfd43ff86cb8325416ea25e0b6ffc30dca3fd4dff85ba82474184e16270f4d85e6c2d360d270b439e90cc56551ffa7bf943fcbdfe16373d7f57bfe163a0c93066185b0c107e61b305ba989baf5ff4aff0b1498bfc119d4aff84eb9b3fc1b3e62ff85ba982cc59c2179b234d5b3fe1a4a6a770f1b82dd478ca79d7305985f443d6e2c97065995c3aa1ff0b1d0649877f417fa17df05ba9c16a9eff09d5065b87b5c146e16b70b1b8275cd4ee537f39bfcaa8c3d6d537f869282c94190a567f059b8335c106e0ab7045b85f5cb5ce3a2f062a8850c180a2c0332b19df3c47da0d1b0b8d85ecc14e61f0b2396559fe164a0c930be89224c11465fbf0bcd85cec104e162705738779c2c3a487f37998314c128a0c490b19822d4162622a12778521fe164a0d453c398a17ce7761f3539e157efe128e1f47057a83432ef7f4db31c7055efead3e5c3f061d858ec12761e9b0bcd8296c1ab60c2704f382e6c3dce091d0b0e825d416ea15ed365f8c144196e51bf055b828dcf57d51bf85928324c3e9e0a2f0467983f418a6177d05fc8321414a6573ebd5fc58dc164a60fd05fc832142d6e3351045b83494a47e48deb65fc5984c47e3051065b85adc164a0c9306298294c2e8a319106918270c2d463351164b95cfc156e633f2a9f55cfe1a4a0d1d0fe782a748866162f04458322c19667496b19fc20041a3a1de505f28287c1abe533306cf554fe116e0c172a1b984fc3c6e763f251f8294480de57eeb09fc5fc41a4a1e09047b85c3c19665e1ebb1fc78dc2fe20893251f85a14130a4d2d0537528fe1a4a5e1f291fc32cc3d6d623f860082e042f0216e0ae1fdba7c3d36169b065d85eec130e08c706938239c3fce1637060087fc4164a0b1d06499cd7ca56660fd05fc87d9414ca0d65064282c142d6e50df0b0e8289c2c4e0d9b0bcd82cec3d760a7b0fc38579c9c3e088905d885b2413e2446f05e885e8415223051062682034181a3191230a9ab7c3bfa17fd0b2e829a410b16adf869282c7419266b5f0b9a8314c66a20a372a7e87adc1aba0cb3048185ad412ea1ed7045b9237e182e706f2a1b5437e18021ff10ef68222413a24e1f04f885cec3f62098d0bcd831043e8e29b6b5afc2dd4b486404ab9afc2c94fd3e1f65053283594190a1f050f7885bc4196e16b7060087fc41926779f3e2f877b42bda0889062982c449c3e0d030b9d87cec1176179b042d8296c13761f470f3d85f9c2cb240450b60829a2f8bf0c010ff88324c2c3a4cef05138f6841b3608890fc385d1c10ce39a30620836542e6a0db50b868234c12060da2bbcfc32dc18021ff1058c9d67c2c3a0a2706cd82cec14f64e1f044485b2415420c4106608ef82eb3f1ff10649877b42bda0889062982c449c3e0d03052c87cec10b61e7abf4fc5adc196e5c9eb74fc7fc41a760c27214f55a7e3fe20ddb05ed85f6c3d360d9b0bcd830ec16761627214fd387c6b1a161cae4fc30043fe27f1f3c4f858743bda651f04445e27e3fe20a270b138366c2f360b3b0bed9387caedd7f1f860087fc415820af104e8822243bda161d06138289c3d360d9b0b4d8231c2bce0c4104d082a84189a761f1bd0830346321651fa70f834ec1676173b0f4d8366c2f36169b05ed87d1cfbde15f0af0fdd73c19ae461ea70fc27448d2d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb770fbb8283c1a1e0cf739dd836dc2c0aaa9104fb9f58d4c020d5d04f1ad983552316cd360d9994b15238b113c59bf244146e0ab70692a0a442c0a16d6c148c20dd7921fc918b4fba24379230c370f1b9d73cd4ee706f11f6b36841a36171b0b6b8778c2f660a730b6682c4c3e160d6b069b8228cea55e891869283474173a0bdf0fc7b8e84d4ee16050b6687bac2bd616bf0bd9829ccfac60bb3064582864183297110bf7b6c44ae260caecb88c3004f1f60a71396783104175e0a411a2876c46100217ef34c782da449ce08eec588c79c4116e0a370600a24443be20bf1307e87ec419ea0c4138dd87f0413820843061b95e54a002a911061d878ec3d36085b0bc387a9c170e177506b68b2741a0660bad488c324c9a4a0c52c488c349520221e9f7010a3b84d1760cf50ff7bed84e3761ff927bd85ebc167e1ff10592b90441ada86110444ba58513c283e10ba2af8830c230c01059282c7523c21f455f10820e41a060b1176088357413c61713055e859342d420af158809ea5c2d82d4110f9d7b046163a0923324c87c4c17ce0bdd6a08c216c3cf61658f208c7fc419260c53047385b9c3dce1e9b042d8296c2f0e0c2705c3824ec111291e151f0640463c6ea661345d833d5f6c271bb061b834951dc23fbd044987f5c106e5a9711f6a9f8414a6e7e1b83182e4b4fc31ff106498314c11ce16e70f7387a6c10b60a5b0bc38309c170e093b0444a4784126ea3e185b6b07842c3983e1860082c7419260843061d878ec3d36085b0bc38211c13ce0b870bba835b4c9320d5d1c708278c157a08d30b268b2742d420cc1588062786164a0b1d059183514c31d91e1859287b44128af0a0e0f0c7fc44d466835164e87e34131273baf770c2c7413c60abd042663b8610e278fafb70d1dbdc042dae1043885e6c3ef609fb04a382b1c16ce78faed70c3004163a0c93042191dbc4ce6179b0b6d85f6c3ef60afb04a382b1c2e4e0aa7063382d9c3c720cf538ddbed855ec24a6350708309c144e1e9b06cd8239c167615e737b18314c2eda6499067e8e38413c60abd35b7924e415e20cc10624683863fe2091d0f0e85db4171215f1785087e34d069af618ff88324d3ac2088937b18314c18761e9b0613824743da6cb60fdb0c30043bda0bb139dd8313415826f7ae5b0c3004163a0c93048e8787419a638e1058982f743f1a0bb939dd82b042c619d618ff88239c3dce1e9b052d8309c12762d8ceab0c2df43c0ae561a7879a9db4ac30b2506d99e75b0ac316a9055491c0b72c35fb30bcd94cab32c3653305927a5861876163b049d87a6c2f360a5b04b385c9c3dce6f62d0b0dfa3cd4edc16184008347419421f6905ea82b7418b9ee61a995987cb5cc31ff1059285f2410520888db30c2af42c99d661a692998e4ed466f62d330c5bd4182e8661861b832dd6d4241776e3085df41a3ad2610bce8203d64c33e4f71d0749863dae0801055b87d841ac20837066b96b9c1301dc61859287b5d0b420a1306429a88cf266177d353b82adc1a4a1fff61d087c349a4a5a6f05e68376c17b617db05d585eac3f561e9b06cd85e6c2f660a730f39830ec2bce0bb30f358346c2bd60a8b71d0b9e843e6608b306d2891051741e7a18f218250c19061ffd39d985874d8469e410f3685b8ca3fa3772c5d0db834c7f617d70feb8778c6cbde3a1868e90fcc1125c3a1ed00b9e0410861df105f88274417a2405926377368647da5a970feb7d6861bb6083b0f4d8296c1a4e08e70fb39dd8b0b430d2578d08203c2bfe0cb306be9a9dc1a4a1e0528377c6862efa6a7750d0bfa85b4020936d0d0c349417f2523f38377fa86b4de17db0bcd9cd0c156e1eb70692832cc3c0a48dedb50c2c942cc2dd410f86b80858942173304b285d9419ca310104738339c15ce1e9b06cd85e6c1bb61efb05cd87dec2efa94a1164b858e5c9421ed7045b82adc19aeb4a1225787adb69430a6f2dd785bbb294317d178507928610e288a12c4b71286164a177d049b859b5dc4280a1045b82fe43e0a8b20c450c2f442be1f0a1860085f6c2be216a10438ac4042d823e00c050c59b5dc42177d4c9085874184e0a270b138789c3d360d9b0bcd8216c2d360c3b0b2382cec2e8e09a70bed8291c116ed321164ba2c877c421ed756909a9dba6430c010ff882c942fa249570af882ec42d4208895880825145a39ad21c09085fc411261fff251f858241326099f0537834bc13da0ca90b358daa4610199218576877b42bdac6210bcd85f6c3e8ea6210be88b25d7c4208b74090c7b5d5c426a76df10c347411260b4372107b8862e3257bed710c349528424a3f04cf829bc1a5e0cb304119d24b4c43a3c10600718863fe20c930b1d85cec2c4e0ae70ef39dcccb93e088906298b64c14a668ef0b08832d450be09c30b51820041a3a177d164bae085c842942106948793cf9b6573eca10f2084d4ede421868e8224c11860cef3f8982abb70430d1d0449857f411de7cdb0657720862fe20893251f8261414de7f13069778086164a0c9306d983215ed82166d5ee0877b42bda87c10bcd858ec2e760ae70ef391dbce7660c53065a9a3bb0f830c010ff88324c2fb61f4705b39f58d61820c530f738296c1276088904e8a8f062be2098d0b508a6dd6201bdc1864985874184e0a270b1387a6c1b36179b061d832ec11ce174704d38579c16ce7d632e4f982ed93820c530b71abd0393830c010ff882c94163a0d23142f8e384162677bf13f3831941bba0d8d044485b24b3a60aa105e8ac403ed830c010ff882c94163a0c937fa0ab2042f360b9b0fa382d9cfac6e4c14a608314c3cda0d230b0e8e384184e0a2706ee87a6c1b3659d3061d832ec2bce09d105e894004c9320889588083194eb8594c18421b4103c9831ff106498210c3bdab0c106298239c3dce1e9b052d8211c127617753d4d6c306163a1e6d06918e38416260ddd0f4687833fe830c930bc985b8c2bdaa78157a0c30043fe20b25058e82b1c16ce7d6338dd8bd7c162608bd055e830343fea1e4d0b0e82ec42d42) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc410b4d9d8cc3d360ddb25ae877c30fe366392e81b598377e341cf0bcd82e6c2fb617272b4782fc43be25d0374b09400327e33351352978fc6164a0827757885894a23a57c2def8c27559be1ddf18ff8826241461edf18f96a99835be31f0d5718737c61a4a0cb306be87b5c156e08b742f885cdd53e24ce0c2f8c3494120a09cd066b8305c106e47bad4f8c2c943c6eb1f178f8c28a42dadb1f1861b8c1442dae0a17056b85adc182e0837066b858dc1aeab6f104a682b351de30d3704eba19836de30cb7353b87cb58de2faf1069b71bc6d4ee162d059b7ebc61a4a1e052cedbb8c41a49eaf18592858ec3c0e0ae75730929eb65e328a116d883494112646fb62388250c3c862f810f41a33c460820b5336c78a4e319e3089305c99725c9829d4f19eaf9740b29e388f106669e99cd04e45db06898244cc2660c630b3187c2c2f662fbac478cb6c4199a15f30bd98306c1a26091306318598c78e5ff718539831ccca05df718bf485e142cf20864d7b8c20042fe20d510f28826041a120b691901834e42fd1c7718592b4dc556e28b7106d9ac9c411cab960d5b8c225c2c3e9d70c5b8ea5c419be08d74eb874dc62e9e09cf61b8aa5c42c5dc3718592836cd64e2ee6104729bc3b3ae30d250592ac5c4186e857105fc87815cae20db364b8795c6164a300f05149922b0ae3ac710592a65c411caaa70ccb8f25c5d2e31eb754b8fc9c41a49c971a87997ecc2f36ee60d8b8cee74186eae70c8b8c7bcc1ae217310698826041a121ea90bc28219418f21f38d738c2c9558e2aa71047294cac2f360b9b0b4385c9c16ce5b032e5987ef43d6e0d250659a61c354e30d25593887adde4e30cb352386c9c63fe20c9337f3836b4123a0c270b1387a6c2f36169b069385a1c90b5ac71859285ccc3dca0db3523885dfc83e61fbd50b0691c616fa9870e238c7b2cf9f60dcafc38c5d34b205b871940b9640bb0e30b7d0eff661c62e6ee871851b87b5c106ef070c438fa6c41649f0718b1bac1c651c60ab7061bb81c660a209d77cd882b5d6f61ffb18f669a09c8bb6080106929940c83f66f9b78d8826036f630b25060bb95843d921ee50f3282394145221412995830ec3c76179b0f4d8216c13f616870b9385e1c170e7a7776d88203c7f5a1f8f0b5f87b34f6f5edb1866b85b5c1a6e4a6f0f6682f5cd04e45db30999940c86f67f370feb7e6c62cc20c17045b8335d9361e9b1851499accf485c9b1f55882b5dfd61f1b1b7e38372413922db1348d857cc449217b31b687fac610020b25435887b2414520d370b6b87b34df36682722ed823c419e2098104a89a46b0d636a773359b04c42dae1ecd069b7aac62cda0c95056b83004164a0c93779887b943cca0ae50514830a44282532b0b6b830ec14761e3b049d9e36c2f361e9b06cd8216c14b60cc105cd85d6c2f0e0c2706bd82e1c3dce0c410b88830742e6a1ea105508ff9c1a0617990629833642bda0bd7059b8333471cdef318ff882c7459c26a77335985e6d826216870fa385b5c199a0b3766988c4047d4208e70b7387b9c3bda1e9b042d8296c1a7617870f5382e1c1276173504448ff9c3d6a0989277891a5c8a75cd31860087fc4163a0c93048e8b57c184e64db0f4d83304187608e7062085a8413420a350f6e887a43bda15ed04448314c131208d32778704c6f486e560c098f78c42d5a162d0f6f778c63d1e0c2d06c77b8c63c0a463ad718c284c19ae81510bcd8336c2c76173b055d87eec2cf60c470b1382b9c3bce081758e88259c3ece1e9b052d85a6c3e0e164704638349c10766a03060b830dc1a4a1fd9056b878dc106e0a37353b822dc156ea4312d738850b4863cfd1214c87fc4163a0c934fe8833d592a2b9d106298294c12460d6d06ae858743bda08897fe8821c5a5a1ffd186009ceecdb922a92cfe8c324c2cda0d2318c973f461a4a0b1d064990a6527a2c9510b6b859b42c0a4acf0b0e9d73c47da15ed39d996a5c18a61e031d1783574147aeed0c9e8c30043fe20b1d0649879c54cc20cf55ce88314c1ada161d0ef6822245b2627e70f01832d41aba0c490b6894004db920c40dce8c5b8c2bda89510426829342c3a3e21056a9987b63a30c17056b820dc3c6e0c370bbe834943fb208b7055b828dd75a1eed1868d82c6c2e3617b30439829cc3e16170b06b582864183224dd60b0833a375a30c9369a885b5d4cc2fcd10b718778c18a60a536968c349411265ae70feb8850c3ff290d0fe68c7fc41a4a0b1d04498324c2e260b1304eeb2d44157a16bd43a88314c14a608d3066982b4c1646161d0ef682224b5ce17d710a18301541a21fd74868d6a5c47dae7e0d068c2c9410e2f7510b32877e43df615fb06cd8296c3c8e16c729bd7dd46ff4e0b1905eb9873c47da35ed2a318375b0ea31ff10592857b45d22161d0f1298a641111cb51858e8210c1aba2367067e74d461a4a0b1d0649879c411c2160564a8af244f1660d5b0f4d8231c1a4e6f637ca882c4c1a4617230629835742bda4d1177707e546163a09e30b7183574da663b2139d97254742a216d6c4a8c30042dc615ed04268293410c216d4d0a8da9dc2d9a0d36c0a8c2e6c16b617db0fbd827ec2e0e09470fa382b1c2e4e0c6705b38c144163a93910fde9f58c2e261f1304f185b8c3bc609c306ae8248c187a1f232431a89442efa1fded128c81f418021ff10692a61443f2208510b0b82ddc19ee09f704bb859dce776329d0bfc836dc2ed616cd0ba8835ccd0c65e9acc28c33d42efa0d25068f8265c123e16df04f7879bc2ff2cb911bae829f43cd60d6b0bd9829cc19e6164b05f9b9e443d1ed6617db0b904415bde7918bf8834942ea22db106b8834c42e620d092a1485e142d71cb918b30b59843d1e375d1cc09940b27230c1740c8859843c6e0a37593082adc2fe20d2504498850c11c20d610fd9821cc11e61f4b040da4644b5ce0a850f42826142c1209930547a3b842d6216ef0ffc910dc3ec61778c8c8c30043fe21f9105f8836db03230c010ff883494163a8a910fc88214418a2) (ReplayFast.packedGroup 6 0xc7c94234c5adc3ffea3a944348325c16ee0a9f63b882c7b10d30ab70fffb01a416ae0a0f0fbfb1dc41a7dc0698692b9ea42f4a4ce15bd482b5d9f521e9771d473ea6142ec771057bba6a36f530b170fdbb1dc4159de7a998288285d67524ce1056bb1dc557520acf0bcfbcea357530d770ba78587d5351f3a9857bb46a367531fff0b0ba58242cade3a9e3b885e7b47531fff6ed487fdc16ea16f6ded4c285d1b51dda98fffab6a5f7921e56d6d4d338416eaa5a8c6d4c7b5c146e0c17066b82adc116ea9a8d2d4cc144163e0a375484834fc19ae0ab774d4c305d5353173764d4c30dde35189a985bebfec3e353db293e94b46a72e521e716f54878db43530d71069885cc41a1254296fb877aa61a4a0b250b02a1aa5cd521ee50472baca42f365fb36b9479aa7ac121eb761b8824db0d531661579482c95ae520db363e485c14110a09370bf883494112666b330f985e6c3fae17d70b6d85a1c3e8ecfc97fa48b6c41a6e175168548dd7414fa1e6b06b585ecc14e60cf30b2587b2c2e360d7173c8834c414460d0905c985e14e565d0a9840085fc41a4a95092cfd902ac11160a8b0439879cc3c969170d794c2c943d921ee50472b7b25ae53e971049b65ca75f921e375564b58253ae21eb752b08263bb6530d250659acca3d6530b250f7294cab965323ed4b44bfdc42e35b329869285ccc194a16a506d288fb41a360b1b0b8d85ecc10e60a730f858592c14560bab0fa5831cc1ad61eb7065b85adc6eba92295f149940ca9f674a33f878286418324e1359148bef43c6e16370feb85f5dcf92219339796f8a672620b25312db7f24dc1a63fb050c83064a9f608cd0b66825d49c26b22917dea5d243cca532b0b1b87f5c166e0d370bcd8778d6591b2298400a15841a399229840083475e852afc910a19b834c7f60a19060c8d3749c26974942b08bef3e85308010592834743ffeafc9353b85f343f9aa02906428221487f6088f2d4b978cc3fd2094104d48260418ba176339f3680a62c6e1e370b6bb1f24ba460936efe4c850c183263fb53846bf27e3e20b24e7e4c2fccccc65da2fbe4da9dcf8de08cd618485b5bcf9321414ba469f269b86169ae3e4c5984142ebbc8fde4c2dd42f2dbbc9859287ffd57920db30f9b6af2699c2eac90f6b830dc10020d25068e8bc74146ed9c90f6487e945b628f495da4857cc17e6340317de85ecc14e616a9055487c2c18e60d6b062e82604ac067a5aece4f7b24720689c92e819110c126d89c9849bbb9848886179b064382d9c7f7e50e75124af4249ecec6c8ef64c8504a656093b0bcd8296c2e4e0b670f739740d45926f637964b1b261a6e0b370febbe1c42e9a560323f57ab26186eaac9849b82dd510e216d6f964c5c9d6e91b2c9858e82d9c5ebe6de30b8968b26164a08e510a09439c7f7e093b1e469ad8bd9930d25068e8224c3dfa09fd0baf87c742d3a0d3f0aff832cd7be20b7d052182f7cdb1e1eeb0af582dd5c0e217b30539825342d5a0bb30af985bcc96561f8effa4c30042cda0c95048eb34c4c9b6870912d663d27f2120ab74ba46dd26a1ce41031fdf65d263dae0a371828820dc2c6e09d745a46ed261a4a0aa516d883724e2c6375d18ee62d274d12994904ba9559c2f360b9b0b4385c9c182e1e372aa185b5c1a4a1e372a219439c7f7e5d0359248335c116e0b370b3085815b2920d370ba6ada23b293a249049b665263c6e0c17066bb85241a4a09373ff385814c16616d6f0a4fc925949208b712aebe924126e0b752221b0624aace5d03059b85e6ca1ce3fbf5124ab6241a6e375d0ba69a9dbf4930d250fd282a941b92d68938b18dd73949316d7178ea6583e49308b74e246c926aace39030bcd85c9ddd11a249858e85c8c2cda0c9506ae82ef49ffd9c498692bd1243f4ab44926798b6c3e893ff895a24c7fc42dae0bd77304a6584c1667a43061a85a6c17360c5b23738c9fc3d36179b052d8309c12ce0ae70f9387c4cd6c68e8920e77fe2743120b374dc488fb41a36171b0bd9829cc3e160c7306b59940c6ebacda13f8785f5ce5e6179b178e9559b371309373ff382dd4888616612ab38e40cba06179b06439439c7f7ead8927b38dd743fae75cf25c798feb5b131e6b04b5835ac2ed6f8710bd9821cc14e60d73069b833cc3e161f4b05f9825cc1a46172304519940c4a3a17d70febabdc411620d70d0c4c24dd83130b7522219690caace5d030bcdbba2616ce50e75e848fefb1d130b093946b8fc36d133a3d353b75a26eb9eb2f0cb44c34941b4a6c1ad344c27541aeaec89060ba72243ce2a4090ff882c955be283096b3093494d4561fbd043882ec48c3a08892501831950c123cc2ce44c5df592a1ec898b7ab0c25e1120957040787e3c2efa6a77046687efc11c2adf113399559c2f361f7b04fd8251c158e0b677e487c226182e16d704708335c2efa6a777384ab7c4aace179b0fbd827ec128e0ac705b39f58d76120d250b02b3684c59de709e3849a9db4e13fb09050c71c26119a0b36c384c2b05bbe1fb09b7c7bbb4376130b25058e8778cf84678fb06389c5bc2d7a0d23045189f4c7d1a0c252fd170c263ce2edf0c184c7c355c62f6e0de84c2c74dec609e30473835743d360c3d0613828d4171a1e1cca84c7b2c1b9617b3053982ecce7f5f909841b87adc1a4a0cb30f6bb242352130b75056772427e2120a375b047c42613aa0c01058eab824102a0c150fcf82dd5d0e255670fde85e6c2d0e0a34d704c28dc126e0b753d01ac1c36c13bdf10f1b75827aac20d24cb04f1dc4172de6098b5b8275c2c6e8609f5049a94c3f7a93f137d99680bd4131ff10592a10243daec409051ba302568121f0d2692ab8c4d4564a0305d883194111240b1061d87e34c9818c0984bab5024126db409ca04878dba81378d705926502660a2edf15204c5df4f8ddc409b5019187308131ff14cb09748d0fe2a80905849fe3350131ff15df89230d5fe20bf10ef8a3fc4136208890b1d824ec2f360a5b0b939439c3dce6b62d7f8c376da9e2f5a0c7f8c300417a2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x165706ab87d5d09331fd96f0c7e26618021ff15a8c82fe413aea319042087c24141e160f0bf883494164a1fd94bf485df416fa0a7d1bae833dc3e1e1e6b04b5835ac2ed684690b82822142f6608730539835cc2cc209770b3b833cc3e161ecb0fa582fcc2e36097357b88b6c447daa1a8d18cc285c196e0d252670bd4642d6e3051690c7b4661a4a1fd9510c734661a4a097f7a8cc7f654231b51998288275c116e97e93d01832dd423216b7056b87ffdc2321f7f04afa5fa42efa0d250fff8377c2c0ac468f08cc285dbc31a1198fff8295c17ee167f05bfb78678c320c570efb8273c14be165f0f3f835fd2fd2177d0692a6fa413bdc6198f6b82adc1002d219054085a5c12ae97e90bbe8265d6fd20b7d046b74866116ec219051ba88662efa97e8e10cc200598321e810bbb823dd2fd20b7d5bf485c3b9833163757f4a20641b3ec9a904a6b20641a4a33511bae828b42e5a160506b587b7d70e216dee40ccefb446a18819cff4b26a568d2094d059685ab500320b7d0527600677fd2e2e90f5b6ffa61a4a0cb3587467fa77b520aad23016bfa72fd20d9f6bf48337d6fd30aad5ed475fa777d20d24cbf4c285c15ae1ed7065b87ffdb7d21f36ddf4c78155dd1dbe98b9baafa337d3cd690659a3ba357d30cd70592a47a4182ef0e904eaaf7c43d6e0db30b5ba39a5bbd20c375994777a6186e0b250b1bac7a42daeafc90642a97a412eaadf176f89f1bb4bd30d2564f49c1bc84de6a230ffca3bc4bf320d4d3607727a7edc20b3706babdf2363d33b9d047092b3b23d3094d060bb07a343d30cb37174707a7fdd209d577b47fba70ad20aad0b568c03dfed2aee98692832cd2dd18ee984efb4ba568d2e2e966b465ba614260a375ef882b5c3c6e9ae94a78832dd15d19ae9a670832ddc5d28131787462ba699c2f0e90b5685b5ba5d30b7f68748277bc5d30d250fff82415a9d20c5704e78597c2cfe1e7f05bf8277d53520b2d44d4832fba9d30d1d0fffb63a42f3a09570b4f87bfdd9921f7eec74c7b5c99c20b7d060bb25a4129af0e98b5bb15a361d3cb2906df743a618ae1df7064f87ffc17eed4690b3f7fda79ed209d5056b8335dded34ce10b5ba39a39ed30c170fff8335c13ae856963b487fdc2c1e8168e3b4c58dc196e1eb705928324c3ffe8369042982bfc1b660aad4234b25a4189e0c853d21a9f24e5758369e6b4ad1a592d20b250fffad5a4190a178ee6b4c7ffc2cfeb4690bbf6d5a63d6e1fff6234b91a4155a178ee2b4c58dd535185698fff8377c173e17df04ef833dc107e8668e4b4c7ffcc4b61f370b5ba39a413aa81695734858dd93518169856b85adc3d6e163747348275568d1ae69c4d4a53c4682d8e698692be9a4173e17df04ef8333c132e1fd94334ec9a59351fa69861b8305c196e173759349a9dd5f920d250b02901eb64d308371828878dd7be208b7066b8305c3d6e172d0f5685b5c1a6e0d750692823842c0aaa90da34c2ab55351d46985c785ab55351e46984ea826b588d3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc0f0487a1263ef3308374b4c8253413ae0a17056b834943ffefe9975cc8350d09320cfef5ccc34943ffee5990fbf8595c3cbe1fd9768ca5fa41bbe0b7d1bae85bfc1ad61e2d0456826b414e617bf055f85e3c17e6160516d8be1c3cb330d25564cbc665733208b7768c6e6661a4a30516f0c820fc189e0aad50f485ffbe3331ead0b56b066417be083f19a8a39a38333bdf10bffb3263fd331fff0b7e82d7c13fe08ff069287f652fd2ed190bef82ab5b0e19699c64c832dd0d320dcf668c61a6613ae0b250fffaf2643eee1ff705078343df1320db70514bb46419ee30514bf482df43e1e0db321b96f2663ffe1f37050b85add9931ac99846fa1263993330516f0c632661a4a1fff06f08585c1a2e) (ReplayFast.packedGroup 1 0x1a4a1fff502c858a4162e1fb705a782f3c105e0a2f424c681662fe20d250fffbde6413221e090f0b85edc2fee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103)) (b8 : f 8 = false) (b20 : f 20 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 41, 76, 79, 90, 113, 144, 168, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 41 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h41, h76, h79, h90, h113, h144, h168, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end C5Leaf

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b39 b45 b56 b72 b84 b103
