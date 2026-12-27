import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
        Bool.false_eq_true,ite_false] <;> omega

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
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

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

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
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
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 37935634358277) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 24740957888517)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 79724190736521) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 120900256599719085723467916) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48932092846101) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 121506840682651) (.fork (leaf 103914386186389) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 57727112241189))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))) (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884133) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 105015105904783) (leaf 131404458746027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 131404458746023)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 91882494582086001678942224) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 64324987412517) (leaf 64325255864341)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))))) (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 65424633258023)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841255) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418967))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61029271330891)))) (.fork (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 132505178579145)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330785941) (leaf 134704470319253))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254295))) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65427317907479))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 135804116164759) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 136903762043093) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 70925010329693) (leaf 70925010280529))))) (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 64328208785445)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192107217) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 141303419314385) (leaf 132506789224625)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 69826975031351) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 136905641238745)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023611969)) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4292895) (leaf 4325663)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4227377)) (.fork (leaf 4292913) (.fork (leaf 4309297) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4538781) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506021) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4506031) (leaf 4407731))) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4555191))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061)))) (.fork (.fork (leaf 4538829) (leaf 4407763)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4506087) (leaf 4424169))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4407799) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 11677818926)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 13087703092) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 117659958689846) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffdae9c8b1a0200214b114b48b5b47ff15d39b03e5ba1440b8252c094c094e03970397c0e9c0e9f078303c1c1e2c0f17078d81e380f208792079316f110a680510077ba275c30ff509214b4d74e6dd783bdd0bc2187f2dd9813b0ae9cdbb8583d8216a93f414b11ffed74e465b1607eaabc14b114d611104a91898e8296229691ffed74e465b1607c13ae5ba52a7da2b9aaabc14b11ffe84a1021c876c8200214b114b48b5b47ff03ffdae9cd81f2db3a15000a820e77073d03ad80eb80f0e03e203e2c1f5c0faf03ed03ed81f7487de07df01014101e0aa62dbe83cd913ae187f2a1ba12844a4a94b22217052c47ffb5d390a2005e102b9014b11ffed74e465b02aad1a5486964697232fc198c0664033881af00d500d76088853e9823d214b114b48c6e47ff15d39b5ea851205130289c14540738039d03abc0eb2078403e503e5c0f9807ce47cf81f4011f60c76055316bfd1314051002f096c1109d85b124535861fcb646885a0200214b11ffed74e465b07c4cb6605b380264a8ee43c5a7a260a588fff6ba7232d819fe990b4665834bcbc0c14b116b68fff6ba7232d82b688d2e4697a199019960d76067f869103195607c1f1c85740c9888545b15207a46618a33180cd2068406b316c51111e843137ad0b5b47ff43f0829623ffdae9c8cb62c0f95e20aa2c0f8e442d0557532621b5a4daeb61c6bf8414b11ffe877154ac81286206414b11ffed74e4317032d8b03e0799421c81dc5094353fe0a588ffe2ba736b6c1fee0e8e03b301fc41fdc59e603bc36ba10a20501a0a588ffe2c53a29ac222086714673232fc198c0cfa035c01ab0af18501a0a588a5a45ada31b91ffed74e4317032d8b03e57842d51216d017b40bdb05ef02f7c0c800744074583b1c1d940f1e07cd01fe016be063a29be82a981f94daa70777213b0a814057411ea03cf93262539102880178442a2d8a903d536aad197e06710c3f84442a04c14b11ffed74e465b53bf829623ffdb03e04a10c3fd409829622d6d18dc8fff6ba7232d8b49a8c1a063f01d200e940ecf03b483c9c0fa207f902d802d98154c5a7e03bca12840a2217e9435c21ae91aee8cbf06630332c197c06710354019c087ec0572af21052c452d23ffdae9c8cb62d2b05fa5321606b8435ca35d9197e06610332032f80ce20694069704440af1007e64276014b1ae9cd81f2d2c226280bc243c902ba064c430fe215142acb62a40a9087ac44e79e2dac0f950283d0c14b11ffed74e4317032d8b03e05340288153fc3d0c11e90a588c6e47ffb5d390c5c0cb62c0f968290b280b2a03a083a180ec0076203c603e581fbc0fe70553168501dd6da33429a01440a9fe3cee14b484ec029623ffdae9c8cb62c0f9437d13145a192bc402d591f8e8d4e4354215d0197e0cc60c98832f81aac067e035d08545879258a9af25052c47ffb5d39196c0a6baabd052c47ffb5d39196c04a105ab23539197e0cbe0c3fca24acf3167fc0ee4077a0777839681d340eda2c1395e2021f7617e0a58d74e6cf521ce40eb059f84288459082963629d14d611104338a3399197e0cc6033d033e81a540662035615b02300d67850e9207682c13d85e829623ffdae9c84a10288d8a7829623ffdae9c8cb62ce4a14d00a2053532ceb221e80e595572b03e59cb2ce82395c1d1455510e7d581f2c2f222ac0ec8579e0ea30e5e074f585d82963629d127c05320535967051cbc0e9eb04f59bd2cd5222ac1caf609e080288f66c0f821e808800441039601d1880ba59ae42ba0956c858ea5e5269e0732829623ffdae9c8cb6a92d0400423d229691ffed81f2c941609d10f6043e043f021fc1d140aa60276164b4b2b6d9970398b502acb8c3ffdb03e098a042d055751b1486c646c7a362c1b1c06c8072501bb01b9c0e460808965c50a588c6f47ffb5d39196c581f02ba08545b0e20e6644cd165b81cd6a5ac0645a194032e619884264a661509733a960e7c8ae62c6f5968829623ffdae9c8cb629f43544a333414b11ffed74e465b164ad1a748d3b465f819841afe06a006ab835ea79ec39fd08720b1f0398b607c49d41917042d0557510ce043606c521b191b1e86c946c5836380d9006ca06d5836dc1b7c06e8072501b780dc406ec037a01b681c8c0ddf0808964e4b16a948e0a588fff6ba7232d8b03e5017039a2f5081cdc84711f00a231c23cd5d390bc257de1ffe8b3f02a60adb8200211e914b488ae022c01d90154c04ec021c95d39b03e075142f0964610ae81931b1a30ebb6c7c363880a588a5a47ffb5d39196c581f075f22c7c10b4155d4c8b9425c1b1486c646c7a1b250ea88d8b06c701b200d943d4206d581bd00db40e4606ef81d5920234336b03e58e2075f22c7c10b4155d421b093a8322e251e46c52363d0d92c27206c581b200d940dab06df01b681c8c0ddf9e1958de07ffa2cfc0a98160a0a588fff6ba7232d81a8c8d47465f819840d700d7f06ab835e89e7c18c6b03e187f1ed0093ac49d424610c8b88545b1520ea64637b607c10b4155d421b094791b1e86c952d601b200d941562036d0377c191686502c5a962cc75f5607c163f3c320a588fff6ba7232d80a98197302ac268b5099484ae4773581f2c38955d8200211e90a588a5a45ada3ff81ffed74e4317032d8b03e57ef2ba7a21e8087c087f072b839780e720742074503a390e920806047d02a98af10073e4276150280ae80731442d01784aa220e6645fb82258b0c889ce039a295cd30fe0bfb030081808a9d8a587065f8956c1a740d560f56355602b755d390c5c581f06c52363d1b1606c80381038ac0e320700072304046a8f414b11ffed74e465b061febe2d60d03ba561651ffed74e458d13d12a7ed61450a588fff6ba7218b8196c581f058d554dac20a3ffdae9c8b1a2c2283cfd0a588fff6ba7218b8196c581fa9fd052c47ffb5d39196d5d42b06c582f029623ffdae9c862e065b1607c163452b82a7f879c852d213b00a588fff6ba7232d8163555260a58d74e4288014b11ffed74e465b02c6aa8c55d392aac052c47ffb5d39196c4f2002b94ee58200a14b10b5c8ffe07ffb5d39196c0a7f054302a1c151405c0039e03adc0f0c0f8a03ec03edc0fb80fbb47df81f80aff084a1029a130cd1dce86714673219d1197e0cc6066581ae00d580d7e058d13ce49eac1f5a14b484ec029623ffdae9c8cb6058d1540aaa7c273c3d24100108f48a5a47ff022ac08ac08ae047f81cb01d3c0758075b81d840ec8076643b40201caf3c07514276014b11ffed74e465b15e80af6a4f43075da178430fe57c3074d211d919b68cde4338232fc198c0ccb035e01aa01aef4fa645762a1caa19052c47ffb5d390c5c0cb602ba064c442a2885a0aaeb54441b148d8f6a920ea6829623ffdae9c8cb6293d211d919b68cde4338232fc198c0ccb06ab01af00d500d770d7994fa50ae0157429bf8ebb87ffa2c6aba7429691ffed74e44eb82c680a588fff6ba7232d8a9f6d40a0aba0ebb83d42273d670414b11ffed74e465b1790829623ffdae9c8cb69d41052c47ffb5d39196d4ae20a588c6f47ffa2c9c19140742074381d841d8c0f17078d01f281f5e07d907ef81fc00fe80fea2bb0212840a680a6b088821dd90ce28ce6465f8331819f40d2a033101ab01ffed74e458d133467b4c296909d8052c47ffb5d39196c0b1a2baab53f115cc55490fc9052c47ffb5d39196c079e42885518aa80814b11ffc0fff6b78a239c094252a128e814a4caaa64f6507ff15c6dae600ff703fe01d981d9c079107cf03ee81f7607f107f703fbc1ff4d73142c90f7ba54655be47ffc2969aa0e5722474f01e141e1c0f1e078f83c9c1e56ca8d42c9013b09d473a86aac052b9284c1284814b484ec16d2555287ff15c5cae08d5131d9d0a5a47ff03a780f0a0f0e03c603c781e3e0791479381e501e56c24303be22f5813ae4e5566df8164aa84c3ff81ffed5602b7c03fdc0ecc0fba03f883fb80f408876058dd509a5091541ca57250de297a13d880fc5555214b48ffe2b71a21e81cae0e5e039c81d081d140e8e43a4839691d2e865e98950ffe2b5e83fdc0ff80e8f03b303b380f20079103e703e781f740fbb03f881fc81fdc0fef07fd21de1164c4faa4296214d014d611104338a3399197e0cc6033d033e81a540662035613b191ffeccd142d455688553159001f4c07fe03fb03fac1ff60ed603fd03fd80fc20fa703f103b5c1e56074c079503bd9463e0a5a6b4803d1913ae5505429623ffd127e0a6e0888219c50ce48ce669f9832fc0cc20cc607e7af6bc1a540d4e066d0351c0d4252c04575d5698296229691ffe898a027602528acf2893f0250014d014d611106aaca19c519cc85a8065f833180cf40cfa0695019880d5955a20a588a5a4637b5934accc8a6a028613abdacc68f8752308645c2ac425ac0645a14a014fc8a3a25470f5aa74c9598dacbe85461ffe8fcf68ed22c5a95f415d047a819170f9092a381eb485ae45fb85575182c8d8f45d781b202e82bfab036d03738172d555a0a588a5a42d7231bd139e09ce07ad359051ece857410a8a8f529c4545347e7c29690cbc55992b152252c1d3c078403c283c380f180f1e078f83c9c0f280eda4593043ec9b844e5545eb01df199b53a860a5885ae4637a3ffd9424893e049f8128014dc0534053595860ac088b7e0308018441d2c076a47d90bda03b201e380f980fb607ef01fe449d2911042b8019c519cc8cbf0663019e819f40d2a033101ab0aad13dda11ec8a5a4637b57e914560516073b01d680f8c3f5d0ee555ee2af8157ccabd68e8b07db8b03c77741ce81f142c0f0ee30759076555eb845581cb01d6f181214b4d5d9453f83ae81dcecc334593013b00ce28ce6672aa32fc198c0bd6067d019880d584c401e6f55bd6ae3a2c9814b484ec272aab08d1c3c8d8b06d595724ab984d3c581f0fff458b1331a695c1005798823da14b48fff43bc83b980ed80eeb027615565162c4cc68c990fff61df156800ef20e9b072d83b981dd60edb488822f58545c06714339233999caa8774465f81984198c058a02b913de91a540d4e066d0351c0d420aeb9b03559a4a068b08d17ac071243992c0985934e558296229691ffe8b27074381d841d8c0f17078d01f281f5e07d907ef81fc00fe80fea27b1a1dd930fe093f0537014d014d611104338a19c919cc84ec065f81984198c067a067d034a81a9c0cda06a3819880d4206ac0575955a00f3c8bd61e5ca15d00fc8cf7a458b4d81820022d6d87924c310d6112fe80992bd4c09950ffe27540fef8c3f935107ffc397c1cf4074aaa034dc808f52a522e83553b1e1f089602fe16f9aa828f46872f4e798c3fd517852d35210398c1f18aa923eaa10b4554a214487a284c554ff8200214b116b6d52c4253025381cbe0e9f03c303c5caa76851102881549c77bc2168a8140ef742f08132119f4867e467f232fc198c0664035e01aa01aec187fa7d3040045adb54050a82187fa85f5525074dd40a89fe540a86c581b200e040e2b038c81c000b5c8bf729dd230590a920baf0bd955031fff08e7a4f9057002ba149e47c75284876bc497835cc14b1139e187f150e097f8454422c7488053e987ffa15caa05c16b916ff3a9aa9f8d40a7b5f0572a9f50ae6a4f3085a0c3fd4488c3fd4f482b954f4a750877c84c5545084c554f9a9ff43d0820035119081454f3293c8ebb842d54e587ff022ac0eb0076103b201d990ed1502a18dc8fff46a5035380d700b5a48968632852d231b91ffc54d8460d031f818fe074803a501da40ff20ff744ebd457852d23ff8a92a549c2a5e153390eb207ce43e80275ea5b5531d1cae0e9f03ae01d881d944f200ebd04392a5e8b5ac877c54af43fc01d241e4c0fe7278f8fceaa598fff828901ce41e0e0f8b07cb03e6aa28c3ffd087254af42c7052982a248eeea5ad54ad443b54a182002b5aca94e840803a2149e439f421d81ffc2dca2a2c1514087801de20e700f0603e203e5ca31c3e3a10f40e5f039d039e81d0c0e8b27900e7eaa498555aa46c14480e720f0707c583e581f35512a14b48ffe2a41a21e81cae0742074503a390e9209d7a8150ffe2a3e01e400f9c0fba03f883fbaa244296913ae545d2a358b5aca8ce8f1603f706f791a9c86a8465f83318197c0d56034b0965de8bc1ce80eb207ca03e8540a96b5951891d160eca03fc5457aa302397ea24551211d3e0f26a8af0bda03c701f301f6c0fdea89143c01ddf5450478383e2c1f3407d12a2552f4a7900f8faa2323c5c1f5e0fdf03fa13d8d2aac085a1e810965e9f64100116b6d42942a0015040fb407de02028203ca528862e2a1ba2f5ca85e90f4294d542b4473814b11ffe8cb6058d150b8a8141f5210b447ca22168cbf2a0b3c35a32494f4c773550912aac4a1207ffa2c6c9fac14b116b68c6e47ffa2a98a814541845b7018f8a13087e6465b5181aa04810e6a0a5395c10cd4a120a588fff69f9232d8a81a876c442d3c56a93c81dd159f328926ca8e7a20a588b5b463723ffd16d60bdb05ef141a1196c537d29f30fca865f2198919948cbf06630332c1a9c06b806bd8356c4b2f4fa66ca8a8baa5264a1207fd8b6901decc5f878cd3d02167c8f355e8bd3960319418c59d3e18ca0a588a5a45ada31b91ffe85b402f702f78a0d0862e065b02c68a7a40f3e44eb8d950545c9931077722169e33414b114b4898a02880178409d8057429b02f68049d623d412308645c49d4094a0c9894e442ac432e4a7770d0606b501ae03d86657ea7701faa17ee089631710b1f0aaea2168086c086706c521b191b1e86c946c5836380d9006ca06db81c080dbc06e2037601bd00db40dce03800377ca6c2d39e455bd39b85fb9405c1336615e14b485380a788945517ee08960c2ca28f8159e857882e7052c452d216b918de89cf04e701ea90f62c3db45fb822584ae68601030105d05172c04d9451f98809e662f6a6763c15700a588fff69b3212840a680a6b269fa3bb90ce28ce6465f8331819f40d2a0331015c41ffe8b1a2839a178487921e2d3d250fff458d14d7d1ffe8ae6a19f4f0c4a2b527c1ddd0a5a479f2275ca6a888e7043b03ffd15cc3ae34217010c18b6c10e4777414b11ffc53124473814441434050e050f94a4ca542534643c6143783f8c3ff8a66c0ffa47d383cac31808ed607fd83a5c0fc20ff6076b81fd80ffc4f62043b4f5a87ff14cc01fee0e8e03b303eea7afc100514b485ae4637b2849095204aa04ab81e141e340f1f03ca01e090f00877c44eb82f58132c8dc646e3a362c1b1c0de7039081bc4a6280c8b42942cc3852d2147927843ff8a57a858a29802252c1cbc0e9e03c201e141e1c078c078d03c7c0f228f2703ca13c8021f73a8e1ffc52f32974a14480e720758078383e2c1f2c0f9e43e893c8094243e9e1ffc087a03960397c0e740e7a074303a3d0e944f209d4f0ffe07ffb4b5c1fee0e8e03b303b380f2007ce07dd01fc40fe40fef03bc34a9c1ff4cec6458b4fc98aab52d08a54852b02a203da403b881de682ac3ffda1bc52932950939e49d4c4ea8284c128481dac0ef643f081f881dae07f6058b13e691314504e1fb70400695ba1028102d4ae294243b5a2ae949e60a588ffe07ffb4aa10e820f1603c603eb80fe2d0de4775a14401e768877057351788aba52a087ff03fdc1d1c079003e703eea79043ffa8e9c14b1a5105299428814a3d1e0c07c4a4f30ffe2949949e51e1c0fba650907e187ff0252c0f20ca121e55085a294203ffd0b588b5a42cd02cda942c2d6d0b6c0b6ea4f316b57b8706a8466301a5887d85279693e876c82f084c8821c8ef78553010c9e15c10e874d4100108f48aa6291ca21ec087c087f0241024181cbc0748273cb3d0c0e62852c463723ffd08720e5a4288939ac4b2e15bd292b016b11a9c86a8465f833181a7406bc035d02b79a48a86510c630b5b47ffa1688a48a86bc46bd232fc0cc2069906a701ae01a760b5a4319218c55c1c515c16df0c6e47ffaa5c10c848d4f4354216680cc20cc6034d01ae832a42b2a08f4852c463723ff8a3ac898a28f11478d0a2005e12909a1448144c0a27039d03abc0eb20f8a03e501f300f9c8f9f03e8145480f90885a02962296936b4c3c01e598273c139c077143d223d6d163e094aa12f0400429622d6d18dc8fff68f32306c183e0c7e0767816c016cc17e94c8581ae10d7286ba46bb235dd197e066106630199019960cbe066b833d80d1c06a80697019c087920b5a4be9815650ab08b36054701031117c042610ad213210a6209cf379d4e7f43b01455cdef5476a8efc1e100f180f279cdd0ffe07fb81d980f9c07f19cfb50de284c128481f4d3d0e1ffc518e28e621e100f9cca121f4d040147ff010449d4e3a3e08028a5a42d723ff8a36684a9025503a780f0a078c078d03c7c0f228f2703ca03cad0ef8c24316e882f5813ae4e55459303b6987eceeae1ffc51aa07fb81d980fe207a056e8810e494481de2a1bc4a12284c03b589f4aadd12793917f92bbc95d40663035391a9e86a10352032fc0cc20671069d01a6892cc8400423d22d6d18dc8fff459f815328904100108f4852c68c0a1158115c0480024083b3c0ea28439074d21446330545f50f08078c0793cf2087ff145e01fee07ce03f8cf208296231b91ffed16e463f031fc0f42843903bcac7fd80ad45ad0f980fde9e4143be28b3a1f401fcf3c76a2c84f20686fc3e6823d2241c0a2407ca03cca10e40ee2885a75c70b5b42a302e2c1556856a0ac90d4e465f832f81aac43c92bdf0fff459f816b11a9ccd4152f1052c45ada31b91ffc0fff687614430a27a85ee05ef03fb90fd4d068465b02c5c0ae2cb920a588fff6897a1960196c0a6a029b142f81ffc0ff703fe03fbc1ff48b2695190ffe07ffb44981fee0fd7689382c58905e501a15cc3ffea2325098250903f6da236511a27eb0aeb02c0a1609108c45fd08190b161fff043a9e874f2045ada31b91ffe860e060f01fb12ae80b17059f816b11a9c8cbf8871047a429622d6d18dc8ffe07ffa16501654059603f701fc51fcc07e8686f22c5c196c0b5646a7a1aa10cc20cc6034d010e41e7685102730298550c4218ed45c582e380ae22b1a08f4852c463723ff81ffe8afa286b21650165407f1686f232d8a1ba04391e774a121fd70fff431702b9816340b5756d5b35046a7414b116b68c6e47ff03ffda1405079a19905e1042d506da80c3e0187ff143101fee0fef282a83fe908724fc90f41052c47ffb42f1196c0a6a029b12848a13141660a588b5b463723ffda14c8c1b02d802d981eccd098421c818b80f4289ce028802b9816343cc2435c232fc197c43c94401505527cd328489d4c098a07fb505287ff141f8a0ce8c1a03fc83fdd163e0439a12f4a121ff7155d421b0219c1b1486c646c7a1b251b160d8e036401b281b560db706df01ba00df20e4a036f01b880dd806f4036d039181bbe1011a02f052c45ada31b91ffc0fff45ed82f781fdcd068465b141c808723cfa1ffe885a057302c680bc20400423d23ffd9d729cbb9d8b4a120ff50ffe282a941800ff80fef07fd216467d5414b194244ea607fb1415d14d40536042d0f5949fad3e691315414a0a588fff465b4f20829623ffda09c4fa71ded052c47ffb41190b14059027a1a2b980a693cc20a588a5a47ffa252809d819171275021682aba84360433836290d8c8d8f4364a7c841b160d8e036401b2815cc0dab06db836f80dd00e4a036f01b880dd806f4038c01b681b9c0e4606ef840449fbc4a2c2759b405c1ece89ce2808a14309d568f87451d4409852d33c1d201a8a3a1f0093c0e78153fdd0bb84fff278387ca988120f67429103e1d09744a510264a1ef119f488c7065f811e508ccff4e14b48518051d0f8041f0ecf03120b040347b3c23d914b48c6f5306a2298114e4efc278387ca988120f6744cd81488562c8f87426b2277c118e04ba0256011e5098c8466067d232fdfe9c14b114b485340535844414a1886714673232fc198c0cfa033101ab04f4c1ac203de21329147414f14463812b1edac14b114b48ffe03fe03a3c1f760fd767d481de10b224faa429a029ac222086714673293a8197e0cc6042d033e80cc406ac25fd06b08986207ba426523d5d147404ac855f3f519519052c47ffa12840864a4c211ec8a5a47ff13e6909100489076583b391dae8ebf432f4ccf852d23ff89ed04f8943c283c681e3e079143ca01e291e56c24303be23b6917ac09d702c8ce5587ff13de80ff80e8f07cf03eec0fe40fef07fd23f5d0f40877842c89288d59d89532280a43be22c813dd11dde84391e7f13f5452d219789edc07a226630f3a85eb10f109caaccc605930eea821c879e829623ffd09433d7e1e3407f2650907f6852d3284813ae3d1a1ffe9b0902b882a989e850f021ffeada405730a5add34c2c7c4b2e0631431933d290c3c4e81038321ef91b16047103850b0f8318a18c97b6e0c2603db2231c57bc26289ff4262a74ac14b11ffe84a116e8c3f6a7970b5b857582d6d2cee4f2d3f5706714673232fc198c06b803560965c0c62bdbf0c65052c6775c82f831082dbd18dc8c3f1edf8190917cf22060d788d7e465f8332c1a9c0674088815de8aab4f1d87ffa2b9a78d43ffd15cc085a278b044407a0095a14b2f0b5b4338a3399197e0cc60695019880d5815b412cbae7a852d2231c29e2853827753db5847b2296918deca5314fd4e820b5d08f6452d231bd4c1acef74453028fc147c0c8b448b22378876c23d914b48c6f453f214a80a520c8b5f042245917ec2b6b650992468535cd3482d7309ac12dc89de05cd84fc8200214b116b68fff4250014d0222086714673219d1197e0cc606658349c1a540d4a06a701ae00cc406ac06bf0965c0c6286325e8ba981016de8baa0555a20b82a444755e6543ff8a0342a3808188a9b02ac234a90d2c8cbf0663019c41a7406a80b79105f82aca34a90d2c8cbf0663019c5bd3c3ffd1eb487a8058d4e72829633aac1e5e8a1e1e8d052c42880286c3de528487fb528483a6528483ff429690a5464e61e56c2439b85085a8513085a79830c2a030a02d6d18dc8621061f993082962297c14cc4bc77acb052c47ffb3a110cb00cb6274722b9a73743ff81ffece790573120bd1d6e076103b201d998a4a3b5a1ffe85719cff05d809890b5b67310c6ea73d939c89cdc4e79905f0ffe273b876687ff13964747539b89ce44a12272c83b5a417c14b10a2005e10adece6c872f03a7a417c216a732c35590d588cbf0663035381af6a5e62b6429ef4c971d56831101881eddc35390d508cbf0663035580d741af30c634a121d2f3dad0c630cce57028ccf829623ffd0c5c4dbe26e39385c9c564e4a472f039690943284a0a588fff67211284909420e5b074d83b9d4a6c10050a5885ae47ffa252c095204aa04ab03a780f080f0e03c603c781e4e0eda666a026580942078a43be32a359c3c4e270f110c6f46e321b91876a372a0a588a1f07ffa2cfc0ae235f716e88f6e42582f5020a58ce1604cb01df17bcc0efb44e7ca338473ce0c8372237290d9006ca1ef6231bd1c6c0e46060ba6854306410050a58ce044208928490a680a6b269e45828200a16b918decdd844a5812a409540e5e074f01e101e1c078c078f03c9c0b784dba457d137880ef8899646e321b911b948d8b036401b281c740721071b038fc7bda0c174635a32a862dc14b199b44dde429b4dda87ffa15c88790ccd58bfd187f23004a158200a14b194248534053593745104e9abe529a8a7f039e03adc0f0c0fb707df930cd9a66500e9a6612129b844db6666a1349c4d5f34ae1ffe8b162617878aa6dd8fff82b8135989b7336ae0b184cc60f150fff66db22c6c76d414b11ffeca12449f024fc094004a1029a029ac1d364cb88c99052c47ffb35d89424893f0250829b80a680a6b07770396c1d360779077301db00ee20eeb077383a681cb40574088821dd10ce286724673232fc0cc20cc6067d034a81a9c0cda06a3819880d4206ac266883b6d15d64d8126632a53820023ffd167e054c21e2a7ead0b52858248a4a2118188c235e0a588fff44a5839781d3c0784078701e301e3c0f27076d22ba80ae804a11e2caa5ac3c44239c99a8052c47ffb33a49424893f0537014d014d64d2666a7222ac1cae0e9f03ac81d700ec40eca075fa4441162c0ce6666aa538a695934f098941a43453f83adc0f0c0fb707df934ce619c16a51a9c9ee8465f832fa1e4c31b90c8006412221087a03960397c0e740e7a074303a2c0e9411104338a3399197e0cc6067d034a80cc406ac99a30fff66938b03d162c1d029a3a3ffe1ffe93fc267f934089a2e13fd268d334718cd08b160fad0fff458b0f3aa68aa3adc8cd01d460e7843cf0e634d0f633423e280fb00fb72685cc3383cc83cec1e7c11104338a19c919cc8cbf0330833181a9c0d470350ccfc83a503efc8cd01e8614fe0e7a23340f368575933e48cd09c22080285ae47ffa2a18151407d642ba03ea93f568b3f030f016a518d6859908a4a1942451c3ffd12960e5e074f01e101e1c078c078f03c9c0f148b1609ff333688cfa05740f11052c429a0444199a68ce64c6843c9857d4cc68296229ad297d0f2430fe7c320802852c47ffa2098104e4a12425083a6d0b22fea20802852c47ffa2c78985e4a12449f024fc094004a1029a029ac99708827878d0401423d2296999148412043d01cb01cbe073a073d03a181d16074a072da12110ce28ce6465f8331819f40662035604ff5992c085a152f09210358407364733a1329118e0a3a02563cc79611a38790e22cc3125fd0362c0d940e67439b21bc01c760ddf8cff4c7f26412500c2aba8d9648aaa365c0e24b08e1dce0edb45eb43ca823d331381ddc0779077301db00ee20eeb077383a681cb446210242219c519cc8cbf0663033e80cc406ac052d330c435844bfa21e481db91dbe84c94265228e80c3804ac26292b08d1c3c871146c581b280de006f9071d8377c13ee8a7e55e609de995a8d2841dbc84ba0ee14c352625131251d6eb03e0e78b03e986886714673232fc198c0cfa033101ab0581e840142d722a181514078607db83efc97f44c3103db31c083d3429fd607cb03d1f1407d82221066221e4a4848200a14b114b485ae47ffa1050129604a902550255812ae0e5e039803a780ea00784078701e301e3c0f27040f816f097f2893e0250814d014d61110476d219c519cc8cbf0663033e80cc406ac09ff32fe887921ac2260121e0132900538258f0efb852d32fe887921ac203c0265201df68a3a972943c94f4d0a5a6583a17700bd40bd603be32a381df6ca8d076d32e00129408f642962296918decb94428c028e8147c0a3f03c02286c975a4bbe0645a313c97ac8d8b036c037e80e140916446f01691ebb414b11b5606f9071d83928973a0efe65e321b651b1c06f4163a81e0958748a460a26c3c9a51e221680e18c64d120b0365c0f048deb58eb0721439121c911b160d8e06cb821681b3e06e8037c81bb00de80db6163a85c900f04ac3a1dfd052c44e703bf97bb68d8b06cf81ba00df20e4a25cea1c890e488d8e06cb81bb01b6c5c9218de8c8b4c9ca1bb11bb48d8e036501b641cacac1e11ec8a5a4637a29f9598406f9437d237d91b160d8e036401b600e1407210374836b8135c84d645fb01126306c23d90a588a5a4291014e00a744b5f44e703bf90a52052a25b6a1c850e488d8b06cb81ba01b6c102b09ad0c6f4645a2fd8135c86e84374a1ba91b160d8e036501b600e5006fa07272b07829632c780f008a1b047b214b114b4885a259d2362c0dd009ae426b2303c180e0bf60224895281dfcab84451b12d050e488d9706db02459149e078255d0212e9f08431b918deada20645a1e090ca0476d574106d806f3837bc0e42072815bf011e90a588c6e43c12ae815946ca51467d21468146c06dc46dd232fc1b1c0d97033881af00df40e4f024221909560eaef20c3808c72157a1bc10de286f246c5836380d9006d806f781c840e5006d6037d01c780e4c04795583831a9579808de06278a57852d24350952004ec047b214b114b4899603be32a45952a0780450d82a98951a0eda6446021688c9a4adc44e703bf991263b9a431b21c850e448724430c8362c1b1c0d97037401bb01b6c4ae1429c028fa1c142969953884d642948229def1d2ab0953888f6452d231bd95968d8b036c01c847734871e46c701ba409ac89ae422482fd8d10c11e911ec852c4374038ec09acbb9a4635a1124114e0722439225021182e8d8e06cb836d8122cc73c049583bf9587484ba028d0a970090886714673232fc198c0cfa54ab08f6452d214600a700a3e254ba90581dfcc8931dcd21c890e488d8e06cb81bb01b6d0e0a14b4acc2053f2ee6921e61be628103deb0f050a5a430e04fcd1474986a951c3bee1b8cc89a1b95085a9459043288190ffe250903a380ecc079007dd03eec9464ca39047b214b114b48c6f47ff03ffd162c0b1b07eba1de19456094a0c8b893a80f409a4342ee021682abaca2c06c521b191b1e86c947aba362c1b1c06c80365036ac1b6e0e3b037a038580db40e4606ef919fc0f74be01050d81f0994780a7e429112945139c07b24295014a6520411e911ec852c4637231bd5740aca3467d228d80a340cbf033881af009088642449581940122c8c8b422482ced2fc423d914b4c60f18df0a5a47ff0272c09d243be47aba216a334c3ff8945007784c3f928ac8a3c1e828d9814b259dc2a3b650b85ae842d061fc8780bdf2333543f6878105ae4aafa36291b1e8d9646c581b201b2e0e3b072301c4821ec8bcb02f485c1a1e48f29e1e4468502d74100514b485ae432f11ad914fe0a86054382a280e780e7b075b83ae80f0c0f8a03e301f600fb20fb703ee03efc0fc0040e020802dd816ee187f02761221592f285ea05eb0303c0c0c0f37633e03b9d7a3a855c24f4a162a33ec14b114b48fff633ea2528162c46ef43eb31c080f6c8a1b042d02969917608a70453126f10e42872247232391d0e488d8b06c701b200d940d9706cf836ac1b7c06e8037c81b880dd806f406ef0373c1b6c096f04d7a136513368538161f81310b924296918dec98b64cf0322d189e052a24d6a362c0dc20ddb06f38f71d09dc463409890a5a437c81c181c340a7e451f044e108f00b0f470b2385d1b1c06c8036c81ca957e429690c320a3f063523158931c499446c5836f80dd0522211ec8a5a436c01b841bae1549122d046216df2605857bc296918dec97a0645b1e390c320a3f06c7031a90df006fa070b0315814fca594052ba23782c34313e3f4cf4750ab8497142c5121c815d40b2624398ee7a4b281f591ffe8b1621f40f3548cfa45fe466301a9010b40aeb878b0a5a45750216887800ee744a5014b114b48b5b47ffb22ec18d6863649f98ee690c3c0c56061301ed90e428722439221ef91b160d8e06cb810e4280688a70453014301b7c06e8037c81c181c3406e20376038581b6c46ef633eb193412de04c42474a29780a6209ce07af323ec9220489605aba35391a9e8cbf0330834781aac0d5e034701ab83584491b4231028f82b5884d9423302f98140ec65404bd0b6f847b2296916b69138448b211700a5209ee44e52257c17f7194216b68fff4338a19c919cc8674465f81984198c0ccb06a7035fc1a3e06ac06bf02d5d7ba00b3e05b7a161912f5194a08f488f6452d23ffd0b320b3602bd21188122c892b029484525090889ca433922fec0cc206c48ca3047a447b214b114b48fff6469923290b320b3602bd2118808f0091642c3224ac127611494242229f90a480671428c1436865f2332954b88cbf0665825e819f40d5b0aaa97b887ffb230416aec8964338a3399197e0cc6067d470386a721aa1197e0cc606ab019f952f414b11c76871e46c5836381b960ddb06f3836fc0dd204390a01a229c8ddec702244981ed909dc096f07af2266c143609ce23ca04d68637a38ed0e3c8d8b06c701c841c1c0c8b430c857986c581b280e420e3f7735047a447b322007ffc38ed0e3c8e3e46c5836380d9006d865550a5a429d029dc2136acc206db25361dcd521a01e6e8bd60a01c87c8a860fff859f02d180b0c914009090fff4773b21d8877443c0458dc5f882c5121c810ec43f675c70cbe4331232fc198c0d4e0673035ec163c1203169787d684c5120ec14b4c83c0773b21040fac859104a5031bd8daa0faa6377b1c0821a82624430622fd86a5e8d8b06cf836f80dd006f9071d825bc18d6bb9a465501c890e488d8e06cb81c601b6c484244d585ba460351cf0603444a81ffe8b16236a920bc7d551ade33e417700bd448364473810c9ef2c3b9d14b4894a236a83ea98ddec82d16e890f26251c11e90a588a5a4637a3ffd0b140b1603eb221688e0407b6450d919348f788c86062791fa50a54060223fd91f0514fc977e06c701be50db806ee06c5813b81bce070a1eeaab1d4161e8585448b811880892092a43df21198167c08aa42cc82d5d08980d4e465f819c429ae514614b48a3e1eeaa362c1b3e0dbe037401be40e0c0e1a038c825bc22708c1644d585ba508f03df50db3052c452d23d79139c47d4428c014e0147c2c3a03df211c4486c8b0f46c5838590e1886f906c70365c0ddc0deb257d08f6452d31f051b1c06d906df81b980dd2096f04cd8135908920916446f029580b480589453f2644c3854296918de86fa070b0f68453f423d914b48c6f63b611e1c1ebcc79345fb0322d0e42872247232391d0e488d8b06c701b200d940d9706df01ba00df20706070d01bd01c2c0dde06e7836d812de04ee04cd91e5014fc84d64224844e1122c8478049d8586a37f8a5aa3c7236380e30071a06030c16852d231bd0dcc072204cd8322d147ef6560a588a5a4637231bd8e2a472e0645a19180c320a3f239a2362c0db00dbb06ed8379c0e140728027711d60182cc75242910b1d40f7c94925999110719f5052c452d231bd14bc09ce07af31c548e5c0c8b432301864147e473446c581b601b76070a039411d48182c871a471ba36380d940e4b06fbab07847b23ffd17f6473c46c7038381c963d95457ba15e5248c04e004df81664122cacc2046f043c918d48b3e030f063545abc23d914b486d0037d029f909c40529081588aa86df01ba00df2071904b78adac60b429690e428722472321c911b160d8e03640365c1b3e0dbe037401be40e3206e2037601bd01bbc0db604b78305909dc2b6b429c11a00b92431bd180e0bf60645a1c850e488d8b06cb8367c1b7c06e8037c836d812de16e944d5811244a94974a0d58a97a14b4861c051d46fb828c014e058742c750f7d08c7057ba1c191c1c870946c5836381b2e0ddb037d01c781bccade60a588c6e47ffa1e99139e466961e4a32f90cc4add1465f8331815540690034c8353819cc0d7b20438480c0f6cc40b633282d5d194e29690c85052c47ffb14790b140b1603eb221688d9607a644e7c669844b02fdc30fc870247032381d1b160d8e036501b600e140e2f039081ca00df4071a072703059560e149b180d0592877505ae4637b19a916f40bda02f8017c40be40644074501d180ec80ecb03c701f301f6c0fde03fc816e48cf685ea05eb03cfd30fe467c0777a14b11ffec0601274a15d01f96c67d42c502c581faca4ea042d055751b1486c946c581b28086c08a706df01ba01c760ddf234103d59139f0dfe8cfe096f135f2c7509890a5a451d3d8fa213c4a3821943c0a33903bbd80c0060a438ca362c1b14085a090d440c852d2216859c289cb02750275c1eacc6691e7f0aa68cbf04ce875f0a5a44ebacb084ad099e823d214b118dc8fff459b152096bc0476847b23ffd8c06858a087d9182c8c8e8488024482c5816370f1a12be05460b950466140f19321fff0b6f44bd02a685d75103429643ffd162c0b1b1dd50fff458d8ee6847b231bd1ffec63f4515814581cec0b1b52d905ae4637a3ffd8c668610030883a5818d48b1b071da64583bd411c4b45c3ffd8c548e87058b02c6c0fd28776565089ee8aaed188d10f4073a074581d2830fe085a59412c0f2308c61a8390a39191b1606c8071d81c405846f7d21ffe8b16058d839681dd60eee03b88216887063ffe1ffe8b1b0ef30a3f051f0322d5714245a1ffe88ab039601d600ec20768058d8b03c74d5159410b517de11cf16420cc48cc606bdc3ed854701058155685d121fab0ba967cc3f6852d3179d1cee0e7a075b01d701f160faf03ef03ef81e6c8bd604eb8b5c830fe3c2b1dcd047a452d3175d11560480024081cb00eb0076103b401d4517ac09d70c3f8b5c8545cb7260a588a5a45ada31b98b7c8b6e060d01838183c0c7e063f81d200e94076903e881fd016cc07a145eb0275c30fe2d7203bcac81914d4c9d214b4c5b022d4a14480e74075903e501f400f328bd604eb861fc5ae443c00ee30a5a472b81d080e92073144eb861fe1e9c43ec8b48879e4c3f90f00a0243ffd8b408f9602b94597a2cb22f5830fe43c021e21165d1d0c076216b943e6a2ba4593879f03cec30fe43c01e59916390f3484390ee5458703d101cc80ea40edb45930b28538442f588788458349fe0e9ba2c0a4ff472dcc1505ae40eea583630fa079aa12034575835e91af6866106630351e1e2c14b114b48e8b076503e681fbe07f8079f22f5813ae187f19e8ab5c88780053660d90a5a45ada31b91314455342da019000e880e8b076383b281f340fdf03fc013b0581e0eee4c3fc3da823d31505120e0512039c01ce81d5e075903e503e7c0fa045465607a959852d213b0581e07714c3fbaeaa29ba2c9c0e840761078b83ebc0fe8428961e4a61fd67cc10018a4a881703970397c0e9c0e9f078383c580f240f2622952b03d4ab4296909d82c0f03b6261fdabec61fc8a38873903ac03e2c1f2c07d12144ab3e61e4d107821f6449f042d0100108f4852c47ffb13cd102c0456024081cb01d9e0768160783a69143e22934477a14d8139e0cdb466f2337d1d4c8cbf0663019901aac06a8069706b0816b4855942cc82a2c5b92c3e1597129375611d13bd10f40e7a03a5428985ada31b9894444a542db0306c0c1c0c1e060f831f80e9005b01607814b10ef28a1f226c215708822221f42ee06cf12866ce920800847a447b214b114b48fff43f3310dd0bb82c23470f2387d0e208d8b06c701b201b6e06f9072501ca40db40e460bc4911087bf2b3a4594422998197c86624267032fc198c0cdb033d033e81a9c0ce60477a132908b8041a0259280dc0908892b05a3024590b548a3e0224956e98cd8f33a144d10ac296430680e9243c047e14499224a230680e92076807df4495843d01cb01cf4074a2213c289823d22168891c848102ba0b03d6e4c2d6d18dc85742216a16d81836060e060f0307c18fc074802d801f99581e052c43bca287c0800847a447b214b1886e85dc1611a303c1c3c8e1f438821c451b160d8e036401b280dd006f0037c81c181c340e4a037a01ca40db40dce07230377c2f12444219d22f7e56510b251065f219810cc48a66065f81984198c0cdb033d033e81a8e0ce60477a13293f5604ac020d01fb10964ab07101b8266c090889af4495902b8296214d8139c32234e5d83d9934acab07065f81fb11a8c7eae0a58a3b0429b0273864468f66595a81fb15a5cbdd63f5743d316b5c289930b276540a6c1ac27a0143c9465f21989197e0cc606a7033981af61bde4c7108ab072b81d700ec40769042d014b187800e9b45930fea187908536794f053604e785e68661a1eb20a6cf59630ff0f020a588a1b490508f6452d231bd1b148d8f46c581b200dd006f9036d037381c8c0a7e45270293c0a50099b048b2d7e8645cc78c20042d6d1ffc0b8605b7a54e82f141345133c85c60bed12037637040045ada15000a82155a1a7eacf70d43074103b003f981dd6add97857052c43a8a10c8452689cf0753215d1e9f42d6d18dc8b6a032083e681e7c84326bf7047a424101ce552850f24ebac21e81cae073903a10b2c072d455f8ad7c98142004ec6d4834ecba7f503a6e87863ffe08721dea167e054c169f91f987ffa2c6de53429691ffc04ec04eb07a08637a15691bf686fe46ff2362c0d9006ca0390838d81c7e67e61314437f21d5af7a43b943ff8874cc39c452d2197a1d2d0e907bd23bda8744bde90eed43a05ef48e9b87ff10a288512c39b1ef48778a1cc90e061cc4f7a43bd50e3087000a5a47ffa2c6c162c0e5b0773813b022aa294842b82b75852d217a809d8438007ffa2c6c162c0e5b0773815c96044d7bc4e34f7a4777cf7a476d410050b5c88e71fe390d79095204aa04ab81e011e56c243055302c980a58c2694535014300f04c35f42ee0296984ea094a03c52502008e20a1646f3a362c1b5606f0071dc2b48463a619852d216b91ffc429061aa22df81d2c076a03fe219791f843ff8866a0e8f076703e781f7607f207f781ee97ea20aa6052d225288512852c452d23ff81ffe858a058b109a534868fd742860231c0c38416f43e1228ec18ac3d8a82e70a5a432f10b890ae00aea047b231bd85d643212189a28ac145c0e7603ad03dad164c126f4463818700bcd038e11ec8c6f459702cbc0fe00f6f4ebaa1628118e061c1fea22bd9584694870e0d08f64296229690b5c8c6f47ffa2c9885ec87460765816e4190e07b94ebab09a5162c094a02ba014301fac87c144638187008e20c561275031a98342848558311d75614e218240bcc2c23470f2362c1b560dbe037810b01650429691ffe8e7b075d01f180fb207b64ebaa162a155c23d914b48c6f616ca28ac0a2c0e7603ad01f19faec93a40b5cc2a545e301798855a05c1470f21c491b160d9706cf836ac1b7c06f006cb10b002aba8401447b2296908800441202e825284554100511ec8a5a422c81168116c081b0755a25b8129409fa4633847984638187008f28c6a450789fa8463818704fdc3ae8854c1eda162c408743eb229dc14f4f67e83b2296a14b48b26215023ae883b21eda154c3dfa614e2ff507b7c100511ec8fff458b0fea0348684400220811081034081e202ec02483f101d300f788ed7055310a210b14187f3aeb052c6134a29a80a180f87452d2252884f4427b2138a3539197e0d5684ef427919cd0d7b466301ab03584427047ffa2c5830feecba118ef5d684dc0fdb4463c26b87ffa2c5830feb4be08e23da008f33d6512422331819cc0681034201a480d4c06a806bd81b041ffc423f6121909480ff80e8f076703e781f7607f207f78fd447fd429691ffe865e03f101fd80e9807bc47d383fd81dae07fe209d22c58118e3d751fb70a5a47ff01e450cbc3cae08028a5a42d7304d5842884a904ab81cc00ea00785078d03c7c0f2807804795a252811ec8c6f47ffa1870118e09fa437821bc51bcc8d8b06c70365c0db00721036b01c780e1204794635304e9162c078a42c20313c11bc0af64a498c8b847b2296918de8ffe2101907c91456051603e303e6c1f3c87d207d3ab08d09d8094a0c8a0e1e847b231bd1ffc0b2e059781f640fe007f247f501fd91edeac23470f21870118e0d8b03830af68200a3ff81ffec1e7441383b2c1d9c8ed75fd422c5830feec6e1ffc41df03de21cd80f7487b903db03ddd650c29691ffc41d847dda1f800fc4894a810f05ae4637b07250c2006110309016e80ffc8c6a438f23638118e0dbf0378810d9277c100511ec8a5a47ff106d90880044103a303a3d0e98c05d1611a25281c3c8d8b06cf822a90ae02ca04c710a5a42d7231bd1ffc0fff60c5a3fbd0b720c8707fb293a512940574131c22c58118e061c07eb293a883428a3b81c7040147ffa2d2c82e68dab436b236bd1b160d8e06cb8376c0df80e0e070d81c800b3c0c6a42be23158152c89de021089fa852d231bd1ffc0fff60b403fe9129408c7030e105bd0a3c0a3b209d22c581faec17346d5a36bd1b160d97039081c8019168c4f18d504794433810d811bc982e118e061c0c8b016b90de009fb45cb40e3852d213b014b4894a1650811e90a588a5a463723ffd118e413a52750645c827a187f053f2148814de8a37028e012110c84892b05a38194016ae859902ce2157032388d8b0367036dc1b7c07160433810d82abaa60b56de224a95b64a41a0a588518209c8a6f8c3f9d5b87ffa2c581fb6bda07ced047a447b214b114b48c6f47ff03ffd81c00f2b03f101fd80e9807bc47fd23e9c1fec0ed703ff0fd71129404ec058b085441fb68fcf5ed78231c82061917053f214600a3c0a3b0537af9d91b568d8b036c036ec0e4209164645a24ac11bc10ed42422113008a2044614040f67823d214b114b48c6e47ffa14880a700a6f451b814700908bdc30321224ac16ae865002cc903a932388d8b06db8219c086c08a71677a60b8637a55883e420c8b43062325c17de04360aaea5398c9ac29691ffc1402206a01ee90f720eab07b781e000f6c0f77027640c19fea029690b5c8c6f605d214e00a72053a2048903250c2449be080285ae60601031112ae49be1ffc408b0747c058a0448fff8200a23d9104c0827022c8116a0584100511ec912a2057a2098104e0459022d03b2c0ed43fd008f3047a447b214b10b5c8c6f47ff03ffd80cc40544487824ac7fb40484451b829bd8122408e45bf02dfc0c2007fc5fae218d9162c072047ed2365c11bc08c706d7847982d7231bd1ffd00ee1ffc4081202c23ffd810e3f5c42b92ca08200a16b9150c0a8a020702dd924e410050a5885ae463723ff81ffe84aa04ab0255c0f22bff703c12b0e80a4804cc077f219097bb69943059b8362c0f108719071d815d00c6cbdd80c190a5a47ff1015c80ba40601e58405a852d23ff809d83fbe14b48ffe02760e8f87ff043ec1f76690e14b48ffe027607fc847b229690b5c8c6f6024218401d2c0636471dab3091b160a3b4a7b040142d7300fd09520957039803c7c103e3fda802305ae4637a3ff8806e85f002f883fbd4c6c182a080288f6452d23ff81ffec012053f2147814764023420901100088204420747a2068103c3f5c458b0b1b03a04100511ec8916436c21b691b6c8d8b03640365c1c7607100392018d933e884f8027c81042008cff246fb4296918debffb436c21b651b6c8d8b06c70365c1b5606f9071d836a80e480a7e4635a18d929400c8b427d018a011cc11e611ec8a5a448b228edff6c296908dc3fee46f3a362c1b5606f9071d8ff5823cc11b8284423d918de89164230827d90de086f146c5836380da80721036b01c78294004794635a18d911cc861a285d0a5a428f01868598418da14fc84fa0c6d08c74c670d17068f02768280c36ad1b5e8d8b06cb838780e42072033e906c8071f13f382962277c1436051904ad0fe410bb8194842652331819f48cfb467fa64e10d020684035301aa01af60cbf03308332c14be0d56034701a501ad60d2f7f5519161b3f3ee54c3fbfa28200a23d914b48459022d01da9f3042d6d18dc8fff5fca092ac16ae8ca70321232380be809ee45b7a5a5015342aba7d100beb05f501858a1ec29691ffc3f6b474383b181e3407d903f801fc91fd407f6432f014b114b48fff45530f59449088cc6034081a100d240d7b0276029bd7eb8858a058b01fa57972857403f22fa200f808c560aaea6704635c23d914b48c6f47ff0fd6d14560516073b01d680f0a07c607cf23e9d0cbc04ec3e55187f47610ffe1fa801ff01d1e0ece03c883eec1fde0ffa4d21a55892a6429690b5c8c6f5fa1a2dec0b7c05f002f881d181d960ff6432f013b1670c100514b485ae5f870fb2512ae073003a801e501e56865e0296229691ffebd6512422331819cc0681034201a480d500d7b02760fb9514de8be602910fc717a78857402c502c580f10878a5f4401e0928103dea58eb0fff430621c691c6e8d8e0365037b81bee3f1042c502c5821a81e2a1ffea4bd322b04014296229690b5c8a86054382a280fc4865e1f700f59449088cc6034081a100d2404ec04a5029bd0a443ee545f3018310e348e36471ba36380d9006ca06f7038381c7c0df7053f22c9818de8636464d0148508c414670af51ec34817a133109b4275d48bb0570029623ffd7aca24844ebaa2c58198c058a03eb21a040d08069206bd815d014de8faa5f4401ef908e20c560635a5514587c14b114b48fff5f2aa15c07cb03e6c03a603b5c7aca24844ebaa2c58198c058a07eda339819d60681034201a480d500d7b0276015d012940a6f47e7a14887d100f874238864c47d3e845c1f42232f9198e8cbf03320346c1a345a8e0b5c8c6f5f3b256b01b5686d646c5836381bb60de7070f052d91c9604ee025c8142928828c5a0316030980b828c8b45f7a9668296231b9284205247c250a5a4637a117008c408c61e952362c0dec06f90725029f90a42a681064d2966823d214b108f28471046f011c0086c0f875305a291d20c4100511ec8a5a432f0f97508b2045a052d23ffd3aea8b1602c503afd12943d8708f30a5a4553075d50b1404ec59410a5a42d72f944637c29690b5c8c6f5f25218400c220e9603b501ff90cbc221c0c690401447b229697c808459076ba1978154c3dfa42c5263e8200a23d90a588a5a5f12a11000882090e03a6219787aca2484466301a4814de8522052d213b0129408aa4368236992efc8d8e06cb837b80e38d7ae30fe043a087d8f59449089d754663016280d0206840c988b28042a21f2107e7a183117cc1ec353cc102f82660b7bc321411e90a588cfa4c9c232fc0a340671082c12c38637a36291b1e8d8b036401c641c8c534a14b48c6f423884af808f28c8b451fbd838c3fa21b87ffa2c6c30fe179a67493de7161f10ea4a743b9a82d722f280bd019c50b8319a84a99143118df0e3f18d705094ab98c6b87ffa2c6d30ec363870b42259e5fc3ffd1636e9a611ec8c6f437401c6409ac8c17422481808a86c31bd1bae072156ed0c2605f30c9688960cdb847b231bd0db0072103942af68296231b91ffe85a602d101909146c0c2b05f38c968637a375c0e42149a1395047a463723ffd168c483a16b68c6e461f818840c848c2716df0cdb58050cde85ada96b46374296918de89fb44fb230e83182277a1ffe85711f9f0c6e47ffa2d69225e16b2179c0608030283038178e638a1ffe8ed642c70e9a865705858c8b0dab852d214e82136acc2036c21b691b1606c8037803779ec7c10051b7e06e9026c226b9107e25be118e061c0635213f118ac277a18d48daf46cb872086d5ab2dd1b160e1e58470401447b2296908c408c6048b2293c14fc86f946c583628296c8429105505520b110401452d214f00a7c10114390a39192b588d8b0364011c01b5606f006c783778595220aa0800852c45ada3ffd14be0a660901a64e0289a06bc46bda1af9197e0cc60332019e81a5406ac124209e98358404ca4264a9321169e3d48441b812c03e0e2aba08008b5b4206212c9084c05c8155d04ba12ac84c987ffa163168142fdc112ccc2614b485701e810f479154c3ca61e968f4600ed80eda0eba8f4014b2e0ef6432f306c83c303b9d3aea500e08008401423d223d91b1406d80415224590844092b020625bdc2424f4710ae83eaa154c3ca61e8c015d03ba415d1e8a45a480ab08a9b7971040045ada43ec7a18894e0787ac1ec087253d63aea3d034eca8c1ec7a00a59702ee04ff879d2f3da08721e721aacacf70d590b5b47ffa76545ba21dae05ad216b12fca8cbf06951da7820022d6d79e0894e07952b5c8a7ac76ec5a3e0439021b04fd56bf28b1e27f70a5a432f0404579c20f2a07e7a985830a23d1a79ba0f0f0eba861443ce4765460f612b4420022d6d2bde894e0c2894f5869521a59197e0cc6035403ffd0ae4f0d61ffe85725ad73cca4cd41011852d213b036ba486a2aa02cbb430e34f6822c8116823ccf2f0296414b10a20b38217ee09af4bf697fe83d0a3fed0a205fa6164ca53608008b5b420622dbd4b2e755e1ffc3caf487d8fee82760791887d83ff80f2007ce07dd029691ffc09d679251f530a590ffe04738f1980ff80e8f076701e400f2207ce07cf03ee81f7607f103f903fb81fde3c1707fd23ff879221d750f4105ae44c50f2310bd20bcb5a853c8a4c28a54c829623ff879008a6a028701ee91ffc3c81168f8fd7858f3c76829623ff86afc0fd7458f0f1d80f74bc77429b26808bcd3c748aa80b40165dc3ffd6bdca6ef02d62476c25683c35465f8336c1a4e1a564477aea7c08bc85f621f63c2f1e2c8f17078bc3c5647db03ef9e15c2f680ff0f0ae0a2407cc03e83bcc83c283c7c0f28ef3278a48f0703c703c99dc4429690b5c8c6f5e0b8f0cd78843c2b45bf018400c220e9603b501ff90cbc0bd616800634852d216b918de8b7b02f8017c40e8c0ecb07fb2197817ac060a4c000719833881af0eadcf0c078569d751e7f1d750f45078c07cb03f781fceee2211ec8c6f5de6212280a240a2b028b028b81cec075a078381e141f1607c607cb03e68782e0fa75e09a2f59e08414b11ffe8cb61d79bb36852d218b80cbcf03e3aea1e6a0a58bc081dfb0eff40f348a1f1d8c3bf7866da3379197e0cc6033881af00d5012031697898e0598a1f260a58bbf61ded0efb41ed6850e0bcd17d38296229a80a6c2d0f1340023bd0f92845c058f262a82962ef681ed6850e0be8023bd2f3419c7422f09bbc0ce286744bf6032fc199605564693835f852f2ea7e0c38185244b30c88d0ae8294d458f01f2559e40f7b5de68511847d256be30841bd2080285ae5dc42252c095204aa04ab81e101e1c078c078d03c780a588fff5dd5a1960196c0a5f0535014d82406ad0f13400d8491e5686bc43c521e010bb80cbf058f0336c3172986614b4bb9842ee0ec6075e6077c4795a26590cbc0dc646e52362c0d940721071f8ee685a3e1e2a18de8b1e21113b2e1d9b03cad6cac852c428702868143e07804a0401df10c38259d45eb038fd242e265a08f4852c452d231b976908b27059502cac0b2c0e8603b103c581f5c07d803f7031e837bc8d4e4354232fc198c0cbe06a30355819bc06961da88ed943b5c17d247e3a287c0a220f3b5cf00feb852d21770379a2597079da3fad0cbc3b494200a16b959e4317d569f83dfd5b3e882b0c76a1308130c05c22007052c47ffa1960196c0a6a029b03fad3dd0c4ea60a81fa20a58baea474383b181e2e07ca07d781f641fbe3b211d9e229a9b2acec8c765c07e95d9b0ecc83aea1e7a0a588b5b46372dc047ffc29690fec865e05eb2cc5820022d6d75e23b1b42aca1561198c054e054f019880d5874ee0ae837150fc90a5a42ee0ebcc0fec865e1d8c3b13867301aa01af6b4be0a588a1f0d6127d490a6c62720a58879e5d7f8b47c0fd28b1e14a6a15d00fc8add1095a21aa1198c0cde1d80214381ede861c168006369377baf48296229a80a6c1203568789a000d7887e9465f82c7819b618b94c67052c4288baa3869521a59197e0cc6033881af00d50b4be08008b5b5d71a15000a8207c403ed11dc8200a23d90a588a5a5d34a209c08b208b6074f81d641d943ac44533829a80a5c053002870287c0a220eab43a923b5d0cbc140d1d630c73912cc2619458f3ac59ac18b47c75fcd5f81d7eb6574296229690bb83aa3076ba1978163c3aaf429b05e6831381ac203a92d60c0ebcb166495a29bbdd35c7d480ea4ba795ac1832fc0ebc8cdb0695035385ba208ee5d4e88ef829623ffd196c189c4b2f0b5b42e216948200215703b2a2597076baea2c0818846902350212c1d5c8ebf42ab23158163c0a8b0635a7c6ca4cc10010a588b5b441b020bc08bc05564755a174816de92b445c3029985a1e25ee075fa3a9d163ce9aa14b48d56035e0965c24060ed756d1819781d7eb583058f01d796176a7060755a259930cc11e90a588c6e47ffae38d144c0a27028a028a80e740f0607c503e5c11f608fe063b031ec741c8658065b029a80a6c0fa65d0922f5874788cbe43302331d197e066103320336c1a540d4706b781a8815d60fff582a01f213f568b3f16790b4fc31241001080285ae47ffae81d60a807c8459f815305a820f7a56cfae778097204c204c303d6d7430040c441582a381054855646c5236591a548d8b06cb832fc1c760712069f835181aac05c14575acff82350226c11dc884e466da32fc33341e653e261bc342ee33a4829622969740c8a1f028883e990cbcc32e545c3e3a1ffeb9df07c726e780a588a5a5cf38e7b80f3285741cf6a17700bc21bc347d32273c139c065e03d223d6d3d588bf7044b011416714e7a42fa48fff4695ae79034b4177030aca8ba1ffe866e466f21984198c0d4b03541871832f333882ae39dc87bd213016cfc14b114b48fff5cd203e990cbc31075865ae721358485dc06ab26c21197e09ce06a703d6d0b58b2b5059f87c89865a14b11ffeb9aa0d2b2ce91197e09cf04e7035580f488f5b4ed7016b1735607c8595aab08d1c3c8e1f43882362c1b1c06c8037c839280e5206da07232b46859f8fff865f23329197e0ccb06950356d4b8c18b8730c079942f08e44416b68fff4d2b26c70197e0d5606b7076b80b58b98845af056d11a5c8664066f835d811dc8631431922bfc171e0626428004c885ada5b605b7c10011ffc0fff44c506158729c85dc12cba2ef81aac8d5746ada604d197e066106658117019b6068903480353819b40d0f0665023b924ba85ac423302cfc609c87c85c11013381ed484e84cf603de911b6884a04238137917f615af46c521b191b1e94c146c5836380d900986062d01c640de80e46080c8a17852d22d6d1ffeb9110d2b232fc1a1c0d5606b7076b80b588b3f1827213387214a58c470f21c451b1606ca03780377c724c8b5e0ada234b90cc80cdf06bb023bd0c628632422e01899184c0c2a027f03da913bc0a3a09f9040045ada3ff816de96924b4b81a591a5ca3b90318a33180cc8062205d381a280d240cdf0b42a497511dc88476fe70b5b465f23329197e0ccb06950356dc7fc2d6d1ffe9a56465f834381aac0d6e0ed7016b1167e38fe0ada1ac3820022d6d1ffc06964697233180cc8068a03490337c1aec125d4477223bd0c62863242742117070440f6a4cf6030a80c4c968551dc82e9c108e137a14b48b5b5c45a19600a78065e0808a1c851c8c8d8b03640363c7178179a1c5ba2dac1d160fb703fd2e3141f94b8cc0ad78f3e82f085f4d19be86640697015616d6a15660a5885740ad783cf9473a89cf04e701ea971481ec60a5885110c6021f880e9856be0800852c45ada5e683138389d1c502397c0f0c040402d883c3d0ae815af077bad8e1446489cf077d22fdc112c17734228255b999e26b084b2ee26660f6389614958baa80fc4074c0ad78f46820022d6d094c094e072f81e181e54b88d0264388c82f0856bc77bc10010a588b5b47ffad7ec6e2637ef425302538129e04a8072f81e181e36040402d883ca9196c05111c10a17841deeaa2e0787a59e825688d4e46a7a1aa10d5286aa465f81984198c06640665819c41a1c0d3a035e019a00d1c069a035901b0019bc0696068b0349811dc88ef42330117008f48a5a47ffac0b9099c3822077fa22ec111c0484446782d18125c049603c0ae0c40aacb83602b222b2d15ac059a0c6a213780c3c0c5e03bf227ad149c04c0028c0984d826431b91ffc0bee4324818504f5c14b118dc8ffe055382b7d15b68abb055d053e00c84865105ff018c109d009e714df380214b50a5a5bf92157060f6167a0264018c50c648ef758172133825688d4e435421aa50d548cbf06630199019960671068701af019bc0d160693023b911de845c1c0003bfd1474096659cd047a4296231b91ffc0614045d8279c0c848484465301944092c0a6f426f04e8829623c3d545cd97a08f4852c45ada31b91ffeb79645ed817b817bc0e8b07db82d7c0b64063a031e01fe9196c05110bcd0dee02fa69a564d8e019b919bc8cdf4338232fc0cc20cc603320332c1adc068e034a0352c1ad606a80697035dc16b485ac42ac215650c62863242bf01899185eb6b507e521671545c091f1b5d8f3e8200217841e7caa2e07e52bd940cd80671069d0de886f4e8cc6066f01a580aac8a9b0de897ec823d23ffd1a6c06a80e590ac68200211e91ffe8aa70547015b90818889a04238121111dc8b362a8f052c5b8f2dd0d14d4052e029802868143e05110c602b7010fc4074c151703f3d5bd41d95095a235391a9e86a8465f81984198c067106b701af00d3406c0034b01ac00b5c8ffe17a32b47c12cc18040c288dd646ec605e245cf82a680b828556461d817e415160b9e4bffa362c71342d6d16bc0b8605c38171023f28c4b05632325815acbc7a0800847a45ada16b918dc8c6f47ffa2cd80b3404844aa1019090818865005470322d0aac8bf6054d060c016de85c20b83052c452d23ffd6e628cb6029b0480d0fc4074c0fa909a000d788f4643de232fc545c0cdb1b90304a8bcd062703584259703f101d301e8c8a5a55170c1291f9e92b4435429bbc198c07bc466f028e812ccb3a66e1236574296229a80a2218c043a60a8b81f9e92b44eca9dae829622d6d18dc8fff42ee0dc246dfc8e5f07458dc083a6414b116b68c6e47ffa1e181f6e07e2465b014442f3425ca30d7040045adadacc5b8036ef4253025381e36040402d88d9841e1eb07b02640d95077bc3ffd6dd036550bcd05f4d34ac91c419bd0400429622d6d18dc8fff45af816c80c7807fa43dc232d82d4417001af725e680c6286324be9a69594dde066e465f816b10cc20d1e06b70476c0d1c069402ac215650afc06265b2a03cf967488a5e02988daed151c040c4234810980a0284f00991040042a425a50106e04c844ff89ea820022a391b2c14b116b68c6e47ffa277c6d3e8b6b05af818e80ff48cb6028885e682fa6866e43382198419960d6b06bb995f8200214b114b48b5b4637a3ffd6ce83659425302538080805b1079521e05196c05111b308c1291e1e8a3a183d859e809900631431923bdd0c400c2612c6265951c3c87104388ad9cd0c8c0d8b036401b280de006da07230377c5668322e6c96040042962296916b6b659425302538080805b10795214446cc20f0f58272c1ec147404c81b298ef78296215706ca83638477ba88c9654c09cf1df536540c600d9542f34ccf26c9814b2300896324b188e1e43882362c0d9006f9036d25cb852fb612852d214880a70053a029402938149e360c0c600d8e06c24179a0d2b232fc1aac304f1b1803f3d30e01e720800852c45ada10100b620ef743bf22739119423d918de8fff5b0905e682fa6866e466f21984198c0d4b035402d690b3236180645a1c850e488d8b06cb836dc1b6c091642252cef847b219184b58859c47252245cccf414b11ffe8659032d029980a6cce6611ec8c6f52c6238790e208d8b036401ba01c9406da06e703918122c899b0645ad7e84b58c13a0c5cd7aa08924af61e7487893aeb0fff4338a19d1197e0ccb06a7035f8240616b208a2245a1ffe8b5a4bcd26ef9340860c8200a23d96afa84120220011081cbe0e8b1af0075d43994262817ac35b25adf8d5fd0a588a5a458f05fcc6b062caf0875239f90e3cadd1095a236380d5086f10663033786b8c850e039b228e812cc135a14b4a6ef0477a1cd908b8061c051d18ba82962296914d40536168789a000e808736458f05fcc14740966165784d6829622d6d0b5c8ffe07ffa399d6b048659032d0297c14cc0a6a029b0480d5a1e26800a268ce650d788d7b43a021cd9197e0cc6058f05fcc0c380cdb06950357c0c6c88ef438f211701b1c0e271ac1839f95de205e245cf817480b82855644b502a2c2a622e7a0ae876fa644685740edf0b47c3a04b43d6d1c10050b5cb4d9454302a1c0a880a8a03c303edc081c0b761ab7a2f583aea3cde0a58b568079ba7d49525609cf0c4c87a68296226286a3207a65aa7a299c14d4052e02980143863a087b642ba018706ab02d1f0fad0afa058f043504c4886364306238ed0bf40d8b6a5f052c4637ad4ac5b4631fb43eb215d0163c10d41312218310bf4352f46c5836f81b8c0e3b031b231ad0c380caa062b01ed909700c8b43df21464132ca5d407af213844bee974a18de870a03908526c645c14b10a6c1203568789a000d7887d643db232fc163c061c066d818d911de871e422e036381c1c2bde0a588a5a4c4cab74469e83506429b0480d5a1e2680035e21f590f6c8cbf058f0187014740966066db4f9968f81f59163c12b4452d21aa14dde0cc603db233780c380a3a04b3023bd0c6c845c038f249a84fdc14b114b48a6a0287028680f6c87be430e028e812cc2d1f03eb22c7818ac0636471da1c791c7e8d8b06c701b280e1406f106e502c3d13ee8a0e132d052c59700d1a114ce0a6a0297014c00a1c0a1a050f8d23867a234ac582a0a8b86446b17142670b47c25688f7e47b72cf611a9c86a856cfa117011940464065f83318097204c002610982d0cd806800687033780f60892b04cb823ad136e889b11b7154043cc21870694a31d042ba076f9a5142969147434a1168f8f3a847b2296918de8b1e0bf9849e00c6c942b0bc4838ed0e3c8e3e46c5836380d900ddb03788392c1becd1da11ec8a5a4637a2f585846954043cc238790e208711430e0362c0d9006ca037801be41c760e4a036d039181bbe17891a38228e814fcab3405278322d122c8bf65b7d0c6f58e8296b01916ad1f03140633d163c31aa0a588b5b463723ffd67288659032d0297c14cc053619fd8d1290bb80bd619e1ace6517b60bde05ef82d7c1e7ca4de19d2232f9197e0d060d9e2bd6c09a2844648bf040045ada31b967a206424f9a8b43c4d00144d19cca1af11af48d7b465f81984198c0cdb06950343c1a3e068c0356023b913b4341f582a0a8b81e9e8fc6577882dbd0ba40ba602e8068e80aac8f7e45470b67d081884c00423826ec3d84100116b68796479d23cbd163c061c14a6a18d92fe6127802ba038ed0e3c8e3e4bc481e711b160d8e03640bbc41bb60721039401bc41bec0b6f556b81748174c05d007972155913768a8e044d840c8200a29690b5c8c6e47ffa2d2c099c33c319e8819093e6a2d0f134001af1197e0cdb0477a23b908b8046619ec03ce91e5e8b1e030e028e822aa0636595a85fcc24f00e3b438f238f9595ecd7214b4b05407b72187012cc0a3a0c0089fb85ada31b90bdc0bde02d90cf111314305403f52153023f2911d4663069e91410f3e823d22d6d18dc85dc05eb0ce6517b60bde05af83cf967488cbe433021989197e066106630336c0cf40cfa0d9e2bd6c1a760ce60477a23b9099484b2445d81211125e797a08009b1c02652132547628cdf4332034b80ab0855942131edb863721909289a06bc465f9a568bcd0ccdc6688b30d18b8ace290bb80bd6079f07655827ccde960a83186052d2b68c256886a85377833181edc8cde030e02598147408ef4c00a4df879f0b68c1e748b1e0200a29690b5c8fff45a584ad10d50a6ef066303cbd19bc061c051d0554011de88ee431b2cad422aa127816578117008cc0e3b438f238f92f120d8b06c701b201b960ddb038501c380de20df604cd891e413f684fc453f2b31012d609de559a0293c0b82882a45a5015442c44c7ed0ae83338079f0b68c1e749dbe42ee069592fa68cbf113c8cde85eb2a2e829622d6d18dc8fff44c50cc4c63f6855c198ba17702fa6866e466f2337d0cc20cc6033201a501a9606a8069702d690ab29d7545ed82f7c16be063a03d5215210b3889cf323d052c517aa273c0f5475d616b68c6e4ebaa17b817bc32f542ba02fdc112c3305030627ab14b1284504ad30fff42ee0b08d2fa68e1e4388233791b1606c8066301c080e0006a8055b82d690b32616608f48fff47e52cb900fd4b2e742ee069592fa68cbf066f219c4198c06a83967052c517aacad5971c1530894427383d8c2fdc112c15a60800852c45ada1298129c0f1b0202020380b620b67194b0c20513140a1f194ca273c139c0efa43bf2ca9960f604c842ee04ad11a9c86a8465f833180cd40d3a069f835181ace0cde05758caec656a1e261ffe8b3f02a607ead338415e734770b1e0bf9849e021d49789071da1c791c7c8d8b06c701b200e4207280725837d9583c3c3d0ae80bf7044b095cd0c04060112c387ab10bb804c84d9e289e833f4891529ea85dc445b052c452f8299814d405360901a6845327004c606bdac150198c078942a611f985ada31b90b6c0b6e03070307818fc0c7f03a401d281d9e0769079381f441f7e0b6603bca1eb164ce07a1582a01fb10a981fab48fca35191a8e8cc6065f8198419cc0cdb03302d0284c508a090bb82c23470f2387d0e20871146c5836380d9006ca037801be40e0c0e1a037a01ca40db40e4606ef85e24080088f6452d2c8c1197c8cbf066b0336c19f40d2a0477a23b9099484c942aca11700834046602560256828e684b90545811810c38091704fd227ed122c89de429c0800118cc285e08009b1c1240a132909928cbf04ad851cd3f28040c43f6225d855ae3d9a0a588b5b463723ffd63f685b605b7031f818fe074803a503b3c0ed20f2703e883efc16cc077943d621f9915cc31ff1903a2628143e09cf114125e6989141e851ffeb05403f622cfc0a9805ac487d11f98200210c0085c1cbb08190400429623ffd62cc8a670297014c063c28512039c81d601e0e0f8b07cb03e681f1e877247a522b980a1c0a1f0eca8b744633a84300217040c829623ffd63a0894b072f03a780f080f0e03c603c781db48efb43c421438143e30b50573319f842d061fc08f4b1ca4240012056e4cc6f81d360771077701db01dcc0e5a077581dd11dce0e5b130b306c82962143814340a1f18d8a395c1d3e075903ae01d881d940ea758cf875e98cd8c6b51d0c07d8633331a6453f81e181f140fb703d32c67c7d54c6411cbe073a073d03a2c1cce8e7e4eca8b7440800af3816b7047a42412a50823d231b916540b2b02cb031e81e76b054169d87e898b8ac6290f8807da079b2c150ae4cc32c630a8f3e582a0b47c3f54100116b69d9516e88c5f80f2c8ef75e71305462ef040045ada10313f288a9e02e891f9820022d6d5a3e12b447a7a1e2579bc1f500f38b054168f8fc6820022d6d18dc8b6a05b5819040e88c48e0800847a47ffac56508ac08ae0240012041d8e0e9a475da11d915ccb81e08f48c6e47ffac4d90b280b2a0595816580e820e8603b103c580f180f9607d701f600fdc0c7a0775a3f1d16ac8ae606a721aa15bb20cbf06630355819bc1dae4d6103ced60a807e856792d3b820022d6d18dc8fff588d22da816d60bdb02f702f780c820744077721ea91f948ae617b4210c0085c2dda081905dc0d8e05f4d09948cdf44ad8199046c8854a0800847a47ffac41d10f4043e043f812081cae0e5e039c81cf01cb4873e45730a9410864073145eb2a3a820023ffd61d00faa03af03e380ee887d4078783d390f100f8f073f0c3bd52ae0430021701e710818b054065f24840197e05722903187f02962b68c1f8cb05403ce2273cfa9411e918dc8fff585da1448144c0a27028a028a80e740759078301e100f880f8a047d823f818ec0c7b03d221dc515cc30c702962c32d131409cf0d77a1770cccc1e6517ac2a30168f87c8820023ffd52b28430021702f580818aa30065f21f21197e0b3f2903085a61230acb459b016680908adec0c85040047ffa2b980864043002170b7440818894b023d23ffd1cbe0e9f03c303be91dee8bd6151801e2525688b3f02a6035391a9e8cbf0330819c41a7e0d46067502bac0b048474023401211166cb36608008b5b47ffac1e5102e094b0253025381cbe0e9f078381e181df48ae6183d8c1f41dee8bd615180b47c3c4c14b1139e131a19f4b00a0cfd052c47ffac1a01db40e9b03b901db91dcc0ee7072d82b9860d889cf3b750edb45eb0a8c05a3e3baa08008b5b47ffac1810a80054105730bdd82ab43ffd60a60ea703d303d281df60e6705730a4ac5b46079647a7a2f5951843ffd0ae21d951495aee993e68fff96d2061fd8254296932285f0a0a588fff442d0ba8c605c077447e7a3f1c1d7607d4078783f280fcc073e0288832d82f343034465f869592f2698b24b2f067106ab01af04b2e1d5b4a4197d38200211e90a588fff580f21028102c0456024083b1c1d9e0ed6474d232d80a2215b23027052c463723ffd600a8c7e03a403fed0ef28cb6028885fa50d7086ba46bba32fc198c0ccb033881aa00ce05e42197e0cc6033881af00d50766608f4852c47ffabff5120c0744074ba32d8b25c100108f4852c45ada31b91ffeadca17c5a205c129604a604a7812a01cbe0e9f078381e181e3604040407016c416ce0f2a43b623be9196c05110b3d0be3525688d4e46a7a1aa1197e06610663019b00ce20d3a06b701af019ae0d070347035ac0d800cde034b023bd11dcafaa57df8118111ee0a3702230134917d6064256d821880187e236e08f4852c452d231b90a3208bb04f5ab80409088c5e0321224b8119e2f1e43c0a2fec17fc077e4260029385b9056be08f48c6e4319218c50ab2af9d430a022ec5f3486424af2012111576be3e0a588c2f428e2dfd823d214b118dc8519030a022ec09a486424af2012110abc0651024b0ade82962be0877bc14b11ffeaf81077703bd91dcc1d95065b057bc95a4273d180410010a588b5b47ffabdd10a80054103f0a1559196c0511069725f54be8414b116b68c6e47ffabd1917b605ee05ef01fe90f548cb6028885e680800af5a465f8336c2f2688ee4339219841a762f5b020625fb0e4242a38f5dc10010cd80671069d0bd4008188a8e022286f453d785ff208f48fff454d815b915b48499024221118166c1c6516b50400429622d6d3b2a2eaa07ad2bc6914ce0a6a0297014c02a16050e16f504ad11a9c8d4f4354276b9197e0661066301af01a0e0d6b03600bc9916bc0bea05c5047e55dd6269a16b68fff45b7a30b80ba205d0178f21669304431b91ffe864242d118d48200214b116b6a9301774a297c14cc05360901a9a00289a06bc46bd235ed0d7c8cbf0330833180cc80cdb033d034181a541a56468781a0811dcaef105b7a2a68174c05d002ab22a3848be840c425881118108e099e44dd84cc820022d6d16bc0bea08fca97b9153604450819047a45ada31b91ffe979a16d184ad11a9c8d4f4354276b9197e06610663019b00ce20d3a06b701af01b0e0cd7034d035ac0d800cde034b023bd11dc969b175ca2d780a8c0bea08fca5fb115360445045d05fe05c128acb424222b580b34092e0467819091896195208008b5b463723ffd16de8c2e054d017400aac8a8e020628f5c108e260808848adf829623ffd196c051112cb856c82f605f0608f4852c45ada31b91ffe85120513028a80e70073a075781d641e0c078403e203e281f2e0f9f047d823f818ec0c7b07d321e911f1c8771465b014445c9a8cbf065f034e81aac25970af782d695cf28d764332034b82b68178116df06324318ab98c16b6ae6745f5056d1171e0d2b4697219840cc80cd706838337c09a488ef4222846085ada2dbd185e96cb2f03040045ada30a830268b6f422f013d02f028ba7054d010311a568d2e4330819901a0e0cdf04772211c0adc8abf055f04d28200214b11ffc0fff466d834180d200d2a06a7035a80d7008ef4477249752b680b5a42d621398139e059907ada1e65167e2e1442ee0965d17740d5746ada198419960cda069d81ad019940bff17118236d1096084702b722ae82ab4100108d219ec020623da910560445020d0134917cc2e1716de15af852d214a80c04b70a0c6485594617a15800ac204f409a50b5b45d382a6815568aba0add054605f50564866da3379197e0cc6035e01aa14b843ffd0b340beb030a0c96823d231b90c6486314617a18e017d604d242230121108c0047642340233c313414b117d6051c133f0651024b0adf829623ffd197c8662465f833181a9c06b80673035ec16b485ac56ed046e11ff685112fd31cbb1f95040043b003c581f5c1bde46a7210c0085c50d2197c8662465f833181a9c0ce606bd9d9987d72dab8767ad8083632363d1b1c06c8037603738a6b45e3d2252182a0a58850e2b4b0a5a429012468637a36291b1e8d8b0364039281c8c0c8b452d21478931c30ec18742fea16b68631431825fa4170e30be0ec00f1603f703f981fd69bde4b5c0fc78ac00fff96692d2e852d231bd0a70b31e30a205ae56b38b5c50b702d97425a0b39c4cb4600014b485ae46e301c641c760996431a256bd1734062803632363d0c14860c46c701b20114c06ec038c03738180c899a5a870400423d21158115c0ec7074d23aed11d68cdb466f232fc198c06bc0354297985932cb08bffa362c0b5c8e3b031a218a96a14100116b6854107d711f28200a296918de861c030c830d819168628029405ca51b160dbe06e301be4132c841e025c2b53c1054901f5306a1150309489aa14fd040142d7210a808500a17437a237a91b1c06ca070f838a828d64172149c271a3008170611ac25a859e50b5b42a7015610ba2160616b68fff42b90153037bc8d4e465f834e81a8c0d6e056d26e882c0c7c8c7ffc10011ffe979a0be8023b911dead024235019c508188cbf041b035380aac8afe0b590b5b47ffa2cfc0a9805ac46a721aa1197e0cc6069f835180d2c11f9457587ead0ba215620a588a5f0533029a80a6c12034a2681af11afc8cbf06658336c0ce808ee566b08ef8c000e3b85ada1708186c0b6f431a21878b3b432f90cc48cbf06630353819cc0d7b3ab7052c450d023584774119049541c491b2e61321c8c86c806c7955f8477a1171673460006e3416b9308018040c00981592b4860c8f90860a85ada6bcc2a28a6154318a1325171e94360a588446051b84908200211e93384197409090fff466da3379197e0cc603389f2585ada1329099299e844afab9c84d7214a0a68c2c794a6c17e4c4d418a0284c29691c768e3e46c581b200db00df62b6305ae431b231ad186e41c21b568daf46c58365c1c3c0721039010f68abf155f837421ba51b160d8e039081c7887b410051076041e023ca27d908e2277a3270144d33d12c0a58470401447b229691ffe8b1b058b0b0690880044102210397c1cf40e86040d020781cb68740561904ff513142c6c5611a38791c3e87104388a362c1b1c06c80365036ac1b7c06e8037801be41c7606e2037601bd01c8c0ddf163982529623c315808e2142a14b48522029c014e857982b7915be2c4f829622969256210ea489f038ed0e3c8e3e46c5836380d9006e106eb8376c1bce0dbf0374837d812942c474291014e058a60736450dac4f8463849bd08f2850513bd052c439b250781ccea484428c833180d24511e0a588a5a453f21460587e0e6f42860b0e8a12c315808e2050a423ca27bc277414b1148c2416425d064e0240684c9520d0d7b89fea14b114b489ce04e7839a91cce94cf1611843a91c76ac2246c5814a80c04956a230e16ba18de8e3b438f2362c1b1c0721037484af4645cb021581e3bae11ec8e3b43902362c1b2e06d806d78245908c411e60b5c9a4342f302f180b8287124800155d82d72a95056ea85dc02f302f180b828e1e470fa1c410e22871246c5836380d9006ca06cb81bc00df20e3b072501b880dd806f4037c01ca40db40dce07230377c1b2c155d077521db01dcc0edb55c58aea057460ede55dd2148857980770425d0132519f49938465f8345c1a3c2bcf076fa27680c380502430f0c6a8296228d80a34af1a14b48c6f4294031581916861918d5047a463721dc157408cfa465f819c40d7804844321224ac0ca0295e0a588a5a55d7813b81dbeabb003b822918570885184b970c564bf90a5a4637a187018d48c4f0645a14792e5c14b12a80850c030e0a7b43b84ae852f12ab5e57303b7e16b699e84264a55541994897a06658356c5b7c14b114b49789158381db90a32095a0265264e10a440a7e4b9325390bb84ad282964313c0b4808de0635211e515de2c3a0800944d0c9c013290992895e34490c5602388a1682962143014361ed20c3808c7123c8c6a8c9c8c8b95b821c491b2e0d960958ab6e88aa8adb42aba3baa24f0155d56d5184e14b5052c43b603b981db6a94d54a5043a91c76871e471f2362c1b1c06c806dd81b841b960ddb06f381c280e280e2f039081ca01b7e06e90378837b81c1c0e2e0725837d8568a89ce04e783b790edc9789560f0a5a4637a15d02f120774557a2ac1c13360ede55982187014740a7e559a0322d17ec2a6d0c1508f6452d229580a50541611ec852c452d231bd2a8004ee076faac5814fc8518051f028fc122c8c8b42d20313c242425fc03b822918097424164c9c0480d099285de2acb08f6452d231bd0a702b0c0645a2958122c844914a6141e85fb04a80257a89ae4224096f847b2296918deaafc429c014a80a520c8b448b2186417ec491a11ec8a5a4637a29f9147c0a3f048b254f0645c11e90a588c6e47ffa1db9559a84da156b855001dbea48444ad01464198c0ce6034081a100d500d7b02660480c133c899f422302fac0ac40484432122d1c5abc296918de861c1568029f95556851e293508f6452d214e0a854100514b485ae4637a3b795538060a45f30aa950c382aab429c0aac8191692a0064d817050c522ab40415225b80aa209f745dba14104ef4528c119415f214b485ae4637a32180a500bfa44ef146c847b2296918de8a7e451d81478b76c14b12a800edf524221464198c068406bd89d78817c14b114b486040a358aa202a800edf524221464198c0ce6034901aa01af612030537a90a552cc0522048b94d9847b214b114b48c6f5536a313c19560600032b029f90a300a3b048b2a9c813bc07704286012e8148c19380a26865082634100508e405884b6da215c876c23d914b485ae4637a322d180c851e064fa18a40bb40a7e459d8245928e2093b0b11052c450da7a6865f23329197e0ccb067d0356c358413260d589e9a17aca8be54763baa0b840a9a16df0400423d23ffd08100409043d021ec087c087e043f824180e78074404030101854588bd6151d2162816360e5a48aa955f87ffaa8c01cfeaa21459f8153024068adb46bd2198469dc2c7822aa56be0ae818044bbb073142962a8190b140b26058f039691cfe8a1f150b87cd41ffe8b3f02a6016b120782b6e0d788d7b465f833180d588abe0a58853604e70273c0e688e66550481cf917ee089602ba095cd0a980bfb22510b5b4aea05770d18c16b9531a85dc02f302f180b828e1e470fa1c410e248d8b06c701b201b2e0d9f038101b780e5206da0380039181b2c298553dd297852f329ec0e7d0c5618d5052c4637a2adc532629de44e70273c0e688e6642ba02fdc30b297c9459d149a82962a7550d788d7b465f833180d5822af450fa9848200a31b918de8fff49018a6b917f6060606038a6f016b485ac42cc82cf80b44056842b3219090a94064604152322d0cac1789022918e1829622d6d1a9c86a85151232fc198c0b5e033e034380cfc06961156aa6282acca69d1a9ea2a243308341c532205742f93052c452d231b918de8fff45ad216b1167e05a2073fa19092446864603250322d0a540528039a239b90a18905a1ffe8b1b53090be605fb83999095c1342529a915502ba298682e4014b80a181928131f073e54c18557472d43ffd1636297814bca1af11af68cbf0663034a80d58a5ca2406a5c21a9c86a8465f833181aac06960d6105f88eab431b91ffe8b5a4b0b85ac8f95077282002a5407ffc3ffd0b340beb52ab047a4296231b91ffe864603212168816ae8599059b0327d090885182a6b079942190771821907748219076c823d23ffd15968b5742231247858d810b8086051f64f82a5220802883a2ee9071953da0e36847b231bd5212a92313162144814560516051781ce40eb00f0707c583e581f3407d1149683e3d520e852c47ffa7ca80ee484a1525f292e1fff085a058da92b85fb82258c4f414b11ffe8ae6130b276540a6c1ac20ed712b4847b214b118de8fff4597016601914074203b083c5c0f940faf07ef81fd03e2c27f503f223dbd4c6688c7042d056bc0eec879e425082c6d40c4a3684fc2a40e2b5e1e6a0b5c88974ce4967e8200a23d92b5e155d03cd09fd4342c1b710cce83cbd0c188c17430e0a29828c6882a471da1c791c7c884f06c5836380d9006d806ed8379c1bde0705038501c381c5e072106cf0369c1b7e06f1070701b441bec1789081aa8ab82962262810b4155d090d0a08c51a287d1140d07ac829623ffd51828a6b04e781ea81ccc07a407a583be81d4c0f4a03b726dc4163628181e9d052c45ada3ffd516228a545b502dac0e880ec707cd03bb936e20b1b025083f2915cc7d560a588fff428901ce0348a84a1378708aa444baa0b008c809274c5b15750803052c47ffaa2650e5c074e078383c580ed89b7102508287c163699d60800847a429623ffd502e28664204810f8120c073904030101811f4047e072d29fd4342c1b710cce81284143e0b1b039f21831182ea45f457302fec28c68cbf1149a7cd41c76866c06870355808c08d8b0d610335d0e420661081a819b81a560d4f039a223b90ab085ac481c17e387ffaa0fc50be8f8b03b922c6c30fe7d564fea1a160db8866740c188c174a31a38ed0e3c8e3e46c5836380d9006d806ed8379c1bde0705038501c381c5e072106cf0369c1b7e06f1070701b441bec17890a35840d541c414b11ffe84a1029a03b980edc8eeb4a07040147ffa9d181dcc0edf43ba29859162c0eea5416022a9109e55da080288f6441d0225d105484850cdfa10a80850516a0a588fff43a101f280f52877644e7812841636987a36e209cf4e870ae63aeb0400423d214b11ffe8816022b01d6034861b71074d23aed09420b1b021902b99149c9211198c0ce60675819e00d0806880354035ec240613f2465f8335819f412584ca8a3369358486611aaf08f6452d231bd13be27a0459382cb80b300742074381d841d8c0f1703e503ebc1fbe07f4027609f044fc015af0f3d052c47ffa286c4f908a6b029b0273c0f529f1603f222b982aba0776421903ffd1636240b0bcd06b083b5c1a5645ad216b1197e5f961ffea7b0042d055740eec8b1b130b247b86c5236591b160d97038c838ec0e244a0a1b148d9646c58365c1c76071221d50d8b0364038781c7c43aa080091104338a3399197e0cc6067d019880d582605020022d6d3584155502652649c264c14b14c581155135789bb44e70898a050da7968223090a42664100511ec8a5a42760685836e2199d03062305d17cc1463471da38f91c7e8d8b036401b280e4206d106cd840d44bfa27794220011041034081e04552252821e414b13486274313ae069141dd6076c077701db90ee88ee6072d03a681dbc851904ad09d9122208ce64663021692424216849088cc60342035ec134c920302232429829623ffd0942085a13ab06f0d3a34100108f484080204821ec0e880e66439a240bd1a0c8d07465f819841aac0cfb0d61261b87ffa2c6c0ae48ec20a588c6e47ffa31fc0e9007e643bca2b9809420432058da3b0939aa1d282b5e1e8614b484ec0d0b06dc4333a060c460ba518d1c768e3e46c581b200e4206d1081a89c9010b49c6a080288f6429623ffd127c04a1138da1100088222aa2b5e9c220a588fff5382856bc1e7c0f3603cb23bdc1e5c875103ce21e641e7607310273015c44e10850e4e0d0edb421b13fb93798fff829623ffd10f4072c072f81ce81cf40e860745839f90e648e67473522b98087204e6072da143816362680095a272ec1a9ca5d80d51052c47ffa98dd0942050e042d09b684db626e2136ba21d8399426284dae852c439d03a2c1cce89cf4db3087a4daf074a4daf26d4136b098fc52d41cb01d0c9ab2080288f6452d216b91ffe858c027606858333a1a3943062305d0880044107430399d0e809463471da38f91b1606c803708376c1bce07210368813b8206a08aa532a214e828420e6f462b05ca5176c97f2080288f6422ca63e842d029694ce204ec020022d6d342c1b710cce81831182e8be605fd8518d1c768d8b0390840d44cea2694534909a3c4c42a6163e510f5f43d72616820022d6d4d18854002a081508829c14b12e0019e3134009a090a32095a0f61a9871136c131a4c2c3d3a225631be0a588a5f05330480d289a06bc46bf232fc19960cdb033a169b87ffa397c448a8ae61e1f0a5a531ba239c4cd88e5f4c7f10fb0d0b066740c188c174a31a38ed0e3c8e3e46c5836380d900ddb06f381c140e420da70368813b8206a26545329a5c011cf4666a1cd468e6080288f6452d268e510de04400220824381cce88aa4465825682842053a0cee213191cde8576425c83158284c13b0d1cc100511ec8a5a445b8121809d867720ae0756e3426486a0c380e364fd70636847b231bd165c0b2f07b7a1870f8d415d857b4296909d468ae11ec8c6f4515828b81ed6861c24db0c17486a01f58ccec3ff80ef08ee70c3fa2f58c3f9f5292ee052c92880b5b893589f7830e018d924d627ea4c123ffe0d5806ba4c1d0a5a429d05e25142e94b30db31af30c650d8f4aaa162e8200a429447b42b98f6d414b10a380beb192d085e310b0c6e47ffa309c0b380642432905a985dfa4608bbb052c8200a14250a14842c130f0462125506f6037c81c080e32060c42fd0148508941467159d040045ada336c0cf40d060477a269908340b8a09630d9f46d32362c1b2e0e1e039081c704b18481a343e56be14de944d034821a49197e0cc6033883378b4dc14b109cc96aa14b4872143922362c1b2e06f906db05e2453f431b94b4696a205dd018c50c64a5ba061f018500c8486bc46bda32fc198c0cdb0331169b85ada31b90ce28ce6433a232fc198c0ccb035c01ab01afc06314319218512cd429690bf493260a588a464b210cdb465f834fc1a8c0aeb0b050b5b520585a884b2e0b6f46150632852d2197817ac18d218540642461f0b6f85ada2ef817742dbe11ec8c6f4657024ec52bc29bd289a0692492299ec82d721790179e170649b0889f4ad305ae4637a138008a0256912ba818314af809af495e82e58a7541ba11bac8d8b06cb836281bfe070430f50a5a429e1855852d2957908a02569060b214f0202287214ab10362cbb9c10050e32871a46c5836381b140dff0703020a9156e083e159f255b060b26689266494f052d4375c272431b919f48cfe465f819900d780d760319218c50c40062203212309cc85c296948fa31be11ec8a5a4637a14a40a540916436c236d91b160d97038c81c9029a2305a0db0245a14ec053c029f05df84554100116b688ab072b83a7c0eb2075c03b101da5280c100116b6894b072f03a780f080f0e03c603c781e4e94060f880fae22210e664735a256809949919133d0400423d21158115e0ea64755225680994940f13d50b5b463722f6c17be24dc0f5504c94aaa825dc5b7c2eac5b7c3d691ff60f2a07f583a5c0fc20fa603fd03b584908901a222111104338a339919ce8cbf06630199019f40d2a033101ab0358404ca4264a930816dea3df31f9061a13ef0a5a4c5f227e9147425ba322c36fa322c1bc214b485ae47ff02dec0e8c0ecb07f7a3fd90cbc04ec47ed045c13f719e33d8714eb1c3d07b84a3a87b0d3232132a11ec8a5a438ca1c691b160d8e036c0372c0dd2091644cd828f826c42fdc112c1884182d051e30290b5b4ca40930049840b6f51ef84b28200264945adc10012aca895e31f9047a42962296918dc8780520b814641db48a6f44a501488194e049a053f2190909088646048b85218637292940b38a429032401330f61c11e90a588c6e47ffa2cdc123c064244cf2292c2664231c14b4865e030e02c9815ee8706470721c210e128d8b06c701b281b2e0ddb036b01c780dc00de6023ca31a912dc09fa450789de835606b08ca441464537c336c19f404c951d884ca865d032dc645c91d50bbc903a14b48a7e427e214184ef4100116b6a40e4b8002d78099284ca44bd8175812bc040c465f2331d197e0664068d8349c1a540d1a0b558aaf8c8b0e4a91e99986866b0336ca7cc11e90a588c6e47ff025680a3214211214a23dc488e85e00d61235591ab48cbf03320346c0d622430468d017d9191c50de08f48c6e4ca42654548008cc6067d233ed287a8684065f81984191c09a6468b81a3809185a8e11ec86d806ed8379c122c84ee3097052c467d034180d2004c64f61a26d8537c11e90a58a4220d610652132a28cc64805047a4296235590d588cbf066301a4019cc42aa198c06ac358509170909172a481d052c4523012e814de99380264a1a412d6c6b0a16b697000aaba35590d588d5b465f8331819960cdb067303328b4dc3398215264e208f4852c46372652133300cc60321233980d240a4b325305ae4637a17c00be20eef4f908c1682d7231bd0c20061103bd28870164c31aa0b5c8d8a46cb2362c1b2e07190389017050bcc05f80c19040045ada33f81a5c04c9426521758106e2abe08f488ef4b4d97e48c8b06e8823d214b118dc8fff467d233ed0cfc8cfe465f81984198c0664035e0352c0d2406a806bb018c90c628c27032121948194c0b564537a247c2ce42d6d1a548d2e465f819901aac0d760c770b6f8da4840082962296916b68c6e517aa19600cbc053c053d88e750b6c0b6e060d818f81d9e05b005b303fed0a20880208f4852c45ada31b91ffea35245b502dac17b40640074583b1c1d940f9a07ef81fe016be063a03fd240450a2005e10390a362c0dd0236007e528da91a548d2b434b234b91a5e8cbf0330833180cc80ccb0338835ac0d2406a806bb033fc16b485ac431921329166c0c2f44f319218200215650ab08a8e0e5d82a6c206410012f341b1c0aa3040c8200255881ddc979a0d8e05f4d099484c9466fa12b00cc81795069707a90c6e4100116b6a313118c08cf10a800541073d03ad80eb80f8b07d703ebc1f6c0fbe02ab240451a5c9562033203b9919be5f4246708760078b07ba0def4100116b6a33243a7010100b6288ca0800847a45ada75d5100e047c076b21784457622c74695234b91a5e8cbf03320332c1aac0d76067f98f083fb03bd91f4e074c076b83fd80ffc64c60a58851003f083b581e5475d60a58a30c428803fac0fc20ed607951dba820022d6d4606854002a083eb80fc2855642f095bd918021d801e2c7b6a0800a2f9117da1d38080888ca3b74a2d91dad0b5b42d8856c81dac76ea0800847a429628a09081408160455811580902072c03ac01d841d8e0764076781da045260e9a4fa988b2145bc22db4ad922da82962144045303b5a45b21a431dad0b5b463723ffd0bc2192c05ad216b10b34167205b7a35590d588cbf066301ae01af6112e0c631ba31d770b5b42aca15610a908d27434a232fc0cc20d56067d82dbd0bac132616b68fff5156a33180d500b5a5155018c91aec8664067f034b8d89c33e81a547c3216b6867e034b1b1385ada31b9171c0c8f02aca16711a5686611a970d4e46a7a1aa1197e06610663035580d2806960d611e948296214301436075651310eaa829622d6d143e08ef466da337d197e066406ab033f81a5c1ac20265213250ab2855842e41f07820022d6d44ea854002a083eb80fb407de23b90cbf0663019c40d7806a83ab70400429622d6d443e8e5f074f83c1c1e2c0f17078d81e380f240f260202016c44464a245450f8690c3b64100511ec8a5a459301870118e1155031b238ed0e3c872046c5836381b2e06d8038281bc41c1c0daf084d811e508dc0471046f824590aec082a451d8528c57bc3ffd2a048cfa433f233f9197e0cc60332019c40d7806a8066f8766424060b5a42d6246f41e1e9ba30ed9052c4795214400bc21502467d233ed0cfc8cff465f81984198c0ccb033881af00d2806a8069787664f4a4886d183407f83aeb19161c77052c452d22d6d18dc9f55460d81838183c0c1f031f031f80e94076903e881fd00ff205b005b3018e418ee215010b6a287c2f3404ec10ff83fed42b4859e0800a1e950fc010310844203610be07ec87ffa22e811de8cdb466f232fc198c0d46035402d69166c07e642ba076f83f561fb20800a1ae0206220ac43b807e642ba076f80fd8a1dd465f834a8fbac823823d411e911ec8fff42ae02a384126859910dea32fc0ce20d460242224ac3ece07ec458f04ac4168c10ea493c016b10e3c8916435423638198c06f1037e0383819bc209b11df0fff466d834a81a9c08ef4477215590b58845c022f0119815fc0f7643f62187106c4100108440402101b01fb108008401452d213b0163c12b108aa843a910548a9b071da1c791b160d8e06e58376c1bce06e910c4a32fc19ac0cdb067d023bd11dc84604425011a4098c8f86427903159094411e90a588ffe07ffa19c41a740d67024222d182a848a4a024c14d08bf60556848b82c7842ee07e642ba1b71823d23ffd0ab80b3605ad21aa1198c0cde0477a2469016c14b10ef2a1694288215b90ae0856d080085e103192642c0d708d76465f81990197c0d2e0f16840c90ad0690c7fdc10010bc206324c85813251aec84260332034b82ac415d0dd0414b114b48fff465b0297c14cc0a6a07fda13b008009fad42ae07ebd40882115421101008406c07ec508b83e1918ac0401423d22c78256211550944220a91c76871e46c5836381b960ddb06f381ba442508cbf03389543852d2335819b60d1b0477a23b908c0846604ef827ad09dc04ac0a4e2142908900538052718818234862c50174100108f488f6452d23ffd41d4040c465f219810cc48cbf03308331819ac0cdb068d835381a8e0ce60477a23b90908845c0230224ac3ece092f04ef827ad0fd885aa4a4e22c78256210ea42cc849e00e3c9789048b23638147c04492409082b05470824d0b3220b3465f8336c1a5408ef44772155908b8045e023303dd90c3820d802a607ec8200a23d914b485ae458f04350256210ea48aa849e01c76871e441525e241b160d8e06dd8372c1bae0e2f039081bc40df80e0e104d815f1122c8a96444f816e00b9805ce08768182913f68c06429c14e4823d223d90b5c867106a30121112561f6703f622c78256210ea493c01c79122c8d8e037881bf01c1c209b0fd203dd90c380464412d05ae422e011781eec861c0b3f215f10b9c2a5a08f4a08503f62822d197e067106a307d9c24243ffd19b60d2a06a7023b93ed4155a08008fff458f04350256210ea493c038ed1c7c8d8b036401c280e1c0df60bc4881ad197e0cdb069501a641a9c08ef42ab216a9105e056a158f0400423d223d914b48c6f47ffa2d2c197c06710242224ac168c091642d52353d0d508661066301a6819bc06960477a23b92d360556441781198119e0f76454b82b2d1f0c8a3b05f30315814fc860a42c4219585a5411e91ffe88f7048b82cd840741fd24222022e8319823be0800842202012034845d9fa48fca211a8a4042a6c3fea8cbf0fca01fb1163c80b608d2281a080288f6486a04ac421d49155093c038ed0e3c8e3e4415224592f120d8b06c701b201b960ddb037481bc41c1c0e1b06fb020f818de8fff45a58800011de9fa4033723dd90cc2061c0465033a80af8849042cf22218088c0c9e086b81eb1316e182a14b48c6f47ffa2d2c08b808bb07bb218700af8859e464f19a5820023ffd19b60cfa06950353811de88ee42ab216a93432045c045d8119810940469054582cf80fd88f76426323e19163c04ac062b050ac294090d40a98838ed0c148d8b06fd01c2821fc1622080088f6452d23ffd08188cbe4330232fc0cc20cdb06a7033681a3e0d470477216a908cc0b3e0fd581fb111b68b1e0958849e021d48502425d024592f120e3b47b3214a41b16045106dd849e8d21877983640e3e83f3215d0fd4c3ffd0a9859ce3eca1b9f03bca7e383f467da2341c23be08f48fff4fca232fc19b60d2706a50353811de88ee42a40155915fc05aa448d859c8200232f81a8c040c423502a78583c11e914b49dbe03f627dd5197e067106a307da4090888ba0477a19b90cc20cea0347013d81eec9f79444386c7c3d643ffd09208b4e02a6058187ffa336c1a4e0d4a06a7023bd11dc9694045d015590b380afe0b551f670edf07ec87ffa11a0ce0434a91a5c8cbf0332032f80ce20cdf0fae06e803bcc100108f488ee4477a6dc5163c1a230fd91dbd0f6a9d7585351f35829623ffd143e1ee80f8987cd416b485ac48ed87d0d3e0c8cbf067d07c3131645e4e08009d85020625e4d237a8cbf03372337d1aac0661033206b080d280cfe3b25052c452f8299824069938035e235ed197e0cc6069501ab0f864296912946462373e075e073f1a43835e01aa016b49f200b5919160e33047a463723ffd0b4005a123670d8e0e3d0636457b21c791b1c383a17ee060c4a429859865f23329197e0ccb067d034a81ab60b5b4d6106c580992855842eb0b6f8200211e90a588c6e47ffa19c41aac06bc0d610480c16b485ac4f7a01211166e091f03212329cf764100108f4852c4637223dc093415e44325029bd327006924dec84ca8200235390d508cbf0663032f81aac067e034b06b080ab29ea80265220dc206476e9379a1bde46a725ad8ed742d6d18dc8bda05ed817b817bc0bdf032003a2c1d940f9a07ef82d7c0b64063a031e07ab53d84733212b455ca080084020547073480ff49eb63a2d134a0d350400466d81a6411de882f0ac9040042962353d0d508661066301a6819bc1d1a0ac91ea31f950bf7044b0624c310818320800867e034b01325084c15623c981e9e03fd243ec36ba7a220800852c4288017843d26040c465f232fc1a4e0d2a02a405598e6104008200219c519cc8cbf0663033e81a5406620264a64882ac410010a589e754338a19c919cc8cbf03308331819b60d3b0331010311536056e4423855741ddc8a1f11dd0400423d214b11ffe955d07772287c3cb0040c465f219812f348cbf03308299819b60d06069d823bd11dc9e5d024222d18092c491208f48a5a4246022ec09a278be15361e4f43372337d0cc20664034a034b80a90155a11dc846a0edf07ea82002296908041e4246a7a1aa10cc20cc6068383378f1e429693c4e8671465f8336c1a0c04ec0dae810010a588a5a4aae83bb9143e08ef420d020bc08bc04d003dc26c7c3d5410010a58851002f081565106e132a14b49e16465f8336c1a9404ec0dae878782aba3bba08f4852c47ffa287c11de88ba024221670d09411e90a588a5a47ffa19a80cd80d0e069d035b809d81b5d0effa23dc168c05aa42d6229a82aba0eee4de8a19b90cc20d4b0b39047a42422779c0adc854c03f5276fd0a588fff465b014400bc20b5a4c8f016640f548bf7044b01831318e071a455b836381c0c15a20a588fff444f27719167e056c03f52775c3bb206260edf01fe90a2005e12b61052c4523199f8200214b11ffe8a5f0533029a8169c199f0aae83bb9117417f84b42819b90aac8661020c9284829623ffd15b485ac42a6032d80fd487fa458f1b718edda2f68ebac74e4ebac765435841dae0eda219c53b6276163b329da4435e22a38197e0d2a0ab30b5b46a721aa1197e0cc6065f01a582f02055942a30b6f8200276650d788d7b465f8331819f40d270695019883b24103208f48c6e47ffa480cacbc1ab12b428cc629190400429622d6d0ab28558454f810980992898f45350172016de95a10a91040045ada19c519cc8cbf0663033e81a5406620356010313584055942ac22a7c084c6f1608009d490def0758c3ada1d5b4338a75a8673410010d788d7b465f833181a5406620356010313584647e3aa81d5b435e235ed197e0cc6069501ab0eacc3ffd240646fe35841d564547855985ada6b08d61c2d6d0ce28ce6465f833181a5406ac0d61015652d240a8f16df040045ada35390d508cbf0663032f81aac06960d61015650ab09692054d82dbd151e10320800852c45ada31b917b605ee05ef019001d160eca07cd03f7c16be05b2031d018f00ae80fca4e6621008151c1cd203fd274591a9e86a84330833180d340cde0bfe220bc34860eee450f88ef8200211e90a588fff4e7521060105e04440d2183bb9143e08ef466da19b919be8cbf0330819900ce2067c068b834781a740d6e0347035ac19fc0d2e024221858098c855645a3015300b58924446238297c14cc044e024b027b812fe89da140d0fff4de7a1a650d348cbf0330819b00ce20d3a0337073740b5497f837bf047a429623ffd166c048445a30690c0b5892444777229a8bf9414b10a2005e10deb0156538346f3e0800852c47ffa72c00ff48cb60288017843976040c454d81561345a8d2a4212032fc1a7415ba08f48fff465f21989197e0cc606a70339816b485ac459b12478200211e90a588fff4317071643928040c465f219810cc48cbf03308331819b6069906a7034ec19cc0aca459b01211168c1a4302d6249111ddc8a6a2eef0400429622a6c38ca1c834e3aa19c50ce49a43065f819841ddc8cdb069d8287c11dc88470add0400429623ffd15948b5a434ca1a6914d40cbf0330834e80cdc056e44239be0823d214b11ffe8b36024222d1811341a4302d622b691ddc8a5f069f22338126c86640cf3047a47ffa35391a9e8cbf0330819c41a74069a02b722b291134417a0800847a4dffa2a6c388c8d4e4354232fc198c0671069d033780adc889a04238121109181a4304758eee823d23ffd38681c3a42b0824780aac8484469522d18197e0d3a15b5047a47ffa16a934320b460e1204848200214b11ffe86714339232fc0cc20cdb0695034ec0aac856e42b08211c16b48a6a37c1047a429623ffd123c048e02460111816b48a5f05351c19882c8d2b82002690c1ddc88ef466da19b919be8cbf0330819901a2e0d1e069d035b819ec068e06b5833f80adc8c47030b01090108e14fd45038276c27b4100108f48fff4206232f90cc08662465f81984198c0cdb06a7033681a760ce60df522d18167e0484424604730defc11e90a588fff42d5216b12488891e053501211092c08ee0d218eee823d231b91ffe8594059505aa841b833180d2c156608008418020c813292d1a15662fe417f824890a8e2ff904f60965047a463723ffd0b280b2a03f7016a931c66b0a16de85c8131f047a42962296918dc8907028902898144e0514051501ce81d5e0759078301f100f940f9703e603e7c0fa008fb047f031d818f61b0842ae06e690a200a1f07d321dc50cbc057437430ba70c4910fb0dae955d85931b71865f232fc1a940d4e30e30a5a4dafa6d941f4c865e027603ff8358485e006ab2356d197e0ccb066d834180d620cca02fb015d036da0400452d26dc5164c0b1e03b8a1f2111dc88ef4235011700818841a022f0632d1ed48bf7051d018700c1897e12f5f199d0d0b0305d344e481a1ffe858a058b01f21333a1a16087525208903414b11ffe8cb60d79a29bd286a355a36221b5a36b70d96480d9a1f85531b4e829623ffd196c0a6f434821a49197e0cc606ab019f80d741af22a290a5a47d3219781ffe8572368b08ee4477a21280834103221f61a45447386ca436788cbf065f06c70366e132619b60d270695023bd2d28156616b69a56465f819a80d300d3a06ab02ad816de85d404bb825ec0bac089e0add0a5a4d8b232fc197c1b1c026525554095c0f6a43d2228e817ee1893315f0cfe467fa199019960cdf069797d285ada33e81a5404ca42e40559852d23ffd0b141b0903b8a2c681f4c865e34790b1b1fff052c452d23ffd1f1c84ec0d77a19600cbc0fa64288029bd0d208692465f833181aac067e035d0545135e60b1a35e512a616b70b5b4c7da2e3c319414b11ffe8ae60d2106b9d0a200a1f0d228fa6829623ffd35bc8cb602f0829bd31f686924ad115b485ada3e99348a9a7c03e422c78256212780875238ed0e3c8d8b06c70375c1bb60de7039081bc435828cbe4665232fc19960d2a06ad86b0834e8169216df1a2616b7040045ada6a1d0bbc05e005b7a35591aae8cbf03308335819b60cfa06830346c1ad40cda06878347c1ade08ee4477a1858188e0466022e06a58098c89eb025c821281ed48460446da1870105e04fe025d0267813bc0f5b43d22403427e4100114b4898b020d014080818846047bd2211c13be0c5604db813b81eb68a4e0a150b5b4d2b232fc1aac1a7405b7a5e0515341a2d44bd825e8b42c2d6d34701a540d2b232fc1aac1a6405b7a15180ab28d2b4697234bd0cc2066406658335c0d1c0cdf067f8547811de84ca42580460820025e050a9c0d2e4697a68b50cc80ccb04bd8337c19fe040c4477a10682654336c1a545f4a08008b5b42ef0178016de8d56465f8336c1a5408ee4477a11a80818883602a605568d21877185c784ca85931a3c87ffa162816340b1b07d321dc522aa5576113c2b7e33dc2d6e341a486a16b68cbe4665232fc19960d2a06ad868b816de85e02fc505de2bbb04c94b4685588d0b06674182e90274a41146382f0017785b7c25d8206411a808d06722122c8a5619170d8a46c7a362c0d9007190723120687ffa15c4167e16aa340031be0bf441b6173625be0874396e168c16aa1e3607920c9c15028a9c04f682d7236291b2c991246c58365c0e320e3b03890305d0c6c8c6b42ec954a870f21c411b1606c8038c838ec1c8c0c174306218d918d68c9720db05ae4637a18d918d68c37030d10d882e882e982814100111de88ee422f172b820021325099484bc04af040c86832341d197e0661065f019c40cdc5a6e18de8fff45a586674182e860c4a31a38ed0e3c8d8b06c7038780e420e0e070d8481828d60af6464d859e85cd096e8bc1040c83b925a6c7b5c1c491b2e0d962435046811dd15441b1505a1160d040142d7231bd1ffe8b4b0645a2d28180c8c9b05f781764176c05da0ab8820a912dc04280b3f0162009dc0576050b0515c57b439190d900d8f24350a7e427e2293c4ef41c651b1606d82f1304ba09b9114d122d1079093f24490be4c47e890d466303ccc2d6d0d788d7b465f8331819f406ac0ca4213250994873444bb9254839c0497532908cc60d2519654cb9812b82654100108f48b5b4637221ec10fc07344caf0132509948977025702dbd1aac8cbf068301ae0ca9c22e890442d6d18dc8cfa467f232fc0cc80d56035e035d80c8486324318a309c0c422dbe18dc8642435e232fc1ad406b8061786328637233e919f68cfe465f819840cc806bc0683835d80c8484d1464706328265212b808008b5b42652132512b6097704bb193a8331019f80d5804ca42571937822314af8200210050958095b04fd21031119404221055190216df0602138f14160a590b5b4c818b6f86df01bc012dc27ee0b4419522ac4404616de86424356233186bdc2d6d1a9c98f50d51125f090909ba12ff095e0c7e0b6f82e4012c0155e842608190484424d0a6f854d855884ad8221cc8dc3628aaec132909a0925e19f70a7e437ca5398aaec15c82d6429f91b161be61b148d9646c58365c0e3207120815060c85ada33e919fc8cbf0332035581aec17e916df18ff08010d5b42062332c665413290992895b04bd840c85ada3e5c1f3e125d434821a49197e0cc606ab019f80d740b6f4264a2eac318c11e916b68c6e47ffa1650165407ee07f302d5916de96b61a9d17d40b5d0401447b222a9089404282a43040042062256c083407aa03d60604c7ad4416c18dc86bc06c38195032143318331414b11e748a1f1dd512850cdd047a4637228a8133e1e921bfe870146c581b280e320e47281505281917150b0b480f4682d7231bd0c20061209f9096613f7045c11df0ab7159f05ae426c21365133684b62059101a0d5908ee49048d1e8200a22580ae8060c438d238d90e388d8e03640365c0dd20d9a06d305e551154896b0427843c826c25fb4306435592f301ab2096c26ba080285ae4543015101f548bf7303108f64637a22580ae8060c438ca1c691b160d8e036c038182f128b2e02cc05688218840c845521c711b2e369a1336135a2ac4322e0ae43ffe080285ae454301510567c100511ec8c6f4aae85e15107c05694567a2cb855bc16705ad42d6d18dc8fff421905e682fa6866e466f2337d0ce0866106630199019960d6b0354034b81aee0b5a42aca18c9191e0b8e185f0574044b0568844b04d88c289011826c2404521e61ba2300227de1c8c86c806c795af84d7226fc53f43658aafc11b8285431bd1b148d8f46c581b200e320e460810060a86c701b18ad7c5ffd1b16071902d7237180dd00996426082ed82b5e8c1746c7a229c0d9004d646e7099b8200a23d914b48c6f451d02598303a8d8e037301ba409b289ae4220028bc133686010260818292426265a0b5c8dc7038d02659176c182a0ae8089629cf14e50e4d15df0b830b3a24c70b5b4477a336d19be8670465f8199019960d560697035dc16de8bba02ac22ea8318c1c491b2e0d962b5f06f046c583628ad7c2fdc15ce183216b68c6e45ed82f782b2411e91ffe8b3f05a305e088e642c78958c11e911de88ee445d012582424485038d410012f3417b111dd0b5b46372306c0c1c18c22be23ffe1236118215fc236e0a8c15660e32871a471b2362c1b1c06c806ed81bc41c7c04fc431a218a84ef4199066fc5f242e0c5f400ab097b50ab30fff469521a59197e0cc6033881aa0bc8438790e208d8b036401c641c8c1011182d0de7142f0b5b47ffa2dbd1aac86ac465f8331819cc05722f270b5b47db83efc5b7c100111de88ee441b0212c20645e987ffc16b90e32871a46c5836381c3c06f102e0a12d8aefc2b982f341781469521a591a5c8cbf0663019900ce206a8066f9790865f21989197e0cc606731793844b02fdc26cc3ffd19b60d4e0b3d8b5a8200a36281b960dd7041522668a22423d914b48946025209168200a20a9239c10f21174121208008fff457315b8852d2367d0da48d8b036501c841bee5b86092c23ba139c09cf1e8f041e09ad0401436605c68b704100511ec8a5a42d7231bd0bcc05c1470f2387d0e20871146c5836380d9006ca03660367c0dd006f9038101c580e3206e2037601bd00e520dce0380039181bbe043c426221078107c083a0b9ea28fc14740a3e0b74a322d09dc09164303018a02d16893a195f05ae42f621705290e38ae11ec899a0b9b8245908a2171609c908f6452d231bd092805200645a50b409c888a6060b22adc159c2fea08d210322e005c661bb60de70277050983882516cb8ac23d914b48a3e048b21144138c89ca44d3813500c0c5ba6107410f20a5889cf04ad1494830308aa847b2296918de8e1e470fa1c411b160d8e036401be40dd80dce053f24034133409c644e3a11440c04091642900c8b867d233f9197e0664065f019c419be5a6e2dd2099b135f052c47ffa1468166c044409210fff45a30226816ae8aba15b709164645a313c0b4832be11ec8a5a445521144122c8a3e053f226f826b4404453f410050d9806e8021e2107826cc1b841bce0987142f0b5b463723ffd15cc16ca0b60a31d82d2e0631431922ea8185e85584ab30d6b85ada5b050ee296970318a18c917560baa0b598558823d231b91ffe96b50b4ca16501654076002d5235392bde8cbf1aad047a4483164b8697234bd0cc80ccb066f833fc11de84f40991052c42a425a5012bc04c84265225e80a6209db13d506b846bba32fc19960cbe0338819c011de951a11dd0fff4573167286bb219901a5c5a4a080088360a910fff42b915fc8296214440a203b6e19fe8ccb1a5f0401452d21429142c8a4e021489878695234b9197e066403360337c11b623ba14b48a3b023209fb88de85ac87ffa1ae12bec1aea0c420fff459f815402c0c2cfc2c0c59c02b7a57f20a588b5b47ffa14440a200a1e0b2702d690b588b3602cd059680ab08baa0b2e05791197e0d6a035c030bc62fc3a6908721d4618dc8d2a4695a34b9197e0661033201af01ad60d760321230bcaffc1aa1198c06962bf90400423d22d6d1ffe84080204821ec10fe163402d6235390d508cbf0663035580d2c06ba0ada02dbd1774055845d5057ec318c2d6d18dc8fff4b12a2ee8177c587e1b148d8f46cb2362c0d900d97038c839180e24409e16b68c6e47ffa57f82c2c15b405b7a35590d588cbf0663035381af60b5a42cd110985ada31b91ffe8d2a4695a1a591a5c8cbf0330833180cc80d56035e01a680d500d7605b7a2d690a8c059a02b2219091716065218bf15fc4afd95bd854d05588296214440a200e5a421c8731865f833180d500b5a42d622cd80b34579208008b5b46a721aa1197e0cc6065f01a58addc31b91ffc065117ff047a463723ffd0ce206bc22250c3b13f715bf1fff054e0ab10c6e47ffa35590d588cbf0663035381af6573218dc8fff469521a59197e0cc6035e01aa016b485ac42cd105d820022d6d1ffe854002a083ead0aac8696466301aa016b4914c0b590c6e4ac68fff8ada02dbd1774055842aca2a7c151c10320a8c0bbe0ab305462b27109b14fd15ad0ab10401421a1577888006318390a1c911b160d9706d5836d8213611e60a5887bc42888edf86630696823d231b91ffe8d564356232fc198c0d4e0673035ec16b485ac459b01668889414b118dc8fff465b02ef80ab28d2a434b234b9197e0cc6033201af00d500d7605ad216b10c62859a225d0b1b058d0ef686c52363d1b2c8d8b03640365c0e32554e10dc20aa1054883e2a6905711fff15441bcf15360a590401441d820f82be411e911ec8fff42cc82cd8125404844495891683308d2b85ada1af12ab635ee1c8c86c806c7955d8200a10e0a6d4100510ce4272197e0cc6067d01ab02aaa2dbe16343ffe0bc0548a28b640461c760e46038911fe870f21c411b1606c8071d83918a5042e5c2e0c13100a52272a28da337a084c13260e148d8b1c770484444d02338a28c14b12a100edb42870f2f82d20180890dc3559197e357e0cdc86610d1d0519133f052614df0401420f020ec14b48fff45a5818700c6c871e46c701bc41c1c0e1b04fda435c0af88a3b0b3d14b219f5095f0995049e122d059a0a3f048485ada257c13d68b8709950400423d211781176040c4467048485ada52c426543ffd24e23f3e1ffe8e5a42c70e978a6a8c8b82cd0c968a7f852c8527014a4a82c14b114360a1f1dbf091644ef0119027e4100116b6894e29eb0510050f8ef685ada1325098c8b8a0965046011df052c430a028d864b4100116b684a602630ef7847b22969118e0a7e423ca28ec8844362c3814322d0b8294091c8d1486159f0d8b1b1506c81c1f0401452d231bd0852084f0a45a27190c04099a451f8c8b8435882a82908a7e86cb87248523848484cd09c7848b21c911b2e36da0c148bf619170bff15bf0a5a4637a38791c3e871046c5836380d9006e8037603918257a0c8b4301143282d7236291b1e8d9646c581b201b2e0719072301c4820224a0e1bb60de70277050886c706f4865f86718a4a02efc5b7c14b117d6051c09a30fff4795216383b643ffd1fd6858e1dd70fff43f0a1638773410050840042113f70c6f431b231ad0c3441c628e61eb2291c31be0c04322e080288f6422c822dc090c485a29202d6e1676245a19f48524220f04ca45d304c68655032ac2c2c35ec901c1005109e04291395096f09b30d8b1c3d060c47032363838d44914354443cc71dc35382d6432fc19b623ba0a4c190a08188cbe4331232fc198c0d4e06bd8480c95a43cf912b41ee20f42895a1eed08f6452d224dc093829fa21f42d6a173427de0b5c8c6f461b01864810c23d914b48492024a0a7e8637a18d918d690b1430c832a80e208c8b43640e468637a32ac1954162211ec8a5a4465a1214124c049121f9047a4338833bc258a12120a588cbe4331232fc198c069006bd941084c3018a8284c100509c88856138f052c428c82568098c8cfa467da32fc0cc20d1703470276c4f5c29bd197e1a4208188cbf197d052a09c906364635a18640c50322e0c040600130f072147232362c0d900e3b03881288873521391138c86010989052c425d02918a0d416b909ac84d845cd096f82962146412b404c6467d219f9197e0cc6035e01a48240629be0d1c866119f70ffe03a922f587674404430641b2038841e0918ac1e2a08721e820f3c84390eed04391e6f08f64637a28ac145c49c208721df208721cca08721d4a08028439079f81e8822aa086710550f46421c8ef6830e06368200211e90a588b5b463723ffd197c06660336019c419de067c0687034e81aac0d5e06b701af01b0e139346a7a1aa90cc20ccb06750341c0d340d6b036003498274613b80242228dc092093bf03212168814960bfe032a229bd15be89bb45d50109813fc0b6f44bf2103117d44da616b68beb04d322b2d192c84f402e40c2e8200214b116b68c6e47ffa2d18149412c549d3019090a380beb04d322b2d106e05c802062212c95142d6d17fc13960ca9047a45ada31b91ffe859a059b0498823700642424222ff80ca892c5456fa26ed0b004b1e08f48c6e47ffa4ad127088b3f05aba1668166c126203212121117fc0654457d92c58200211e90a588c6e47ffa4d7924608b4602d1046e009088642493402fac26d2040c44bb02c6c10bc0a9b0981221390cc2046c434881430148c29be0800895b04d321a150d0c86640665819d80d380490441b0acb823d214b118dc8fff49982292814b60a4605258498809088c4a032122d5d17d613410565a2b290ad40ad7269306610cdd040045ada15500a8c0a8e05b7a1031097c2eba08008b5b469b234dd0d388cc603320332c19ee0676036101a1809208c9644d322e3c09e84c360800847a429622d6d18dc8fff496981211166c0a3705aba16880c848beb097b84c090cc206910537a4c311a6c8d37434e233180cc80ccb067b819d80d840686024823259134c8b8f027881068258c100116b68acb456521518151c0ad705b7a1031097c26ee19ae0cea068381a680d80049044d322b2d192c841c027a08bf829624b8409208cea4675a19d919dc866106630199019960691035b01a141a6e0d860537a269915968c96428701724617414b116b688ea045d022ec14de86914330833d81a0e06c004d323259171e12c616b68c6e47ffa2d18258a8b5742cd0190917fc065444dda2b7d0a0005d618970fff45a3093683400343893fc100110b6085f0819047125750a5a45fb028fc26c429690c5805280285229f9147413ba1ffe85ac45a312a58637a38790e20908546c581b201c760e460635a18d9189e4196177e49a61ffe8b5a48ab05ac863724a787ffc16b90b704a722520113f25330c6f464302fbc93942d6d1ffe9290090182d5d1a9c8cbf069d03558944c2d6d1af48d7b4330833181a7606ac09188adf82d7231ad250218da0cc20cea0921105a0c1510b1182f0c36031505c184cb89b7838ca38d91b1606c80390838f886f41b611b6c8d8b06cb838ec0e4843da180c182a0b1c1dd21ed6861c0463818d909f8871e46c706f185dd8b6f823d214b118dc8a37028e1144861d0c9f82962292814964526146e29be0cc2341e08f4852c463722898144e29be08f4852c46372494c7ffc12b85b7c49010b4c0b4602d1012110c848a37024822fac134c902f04ad88bf85a30484859d8c9f86630cde85ada31b90bdc0bde15bd047a4296231b91ffe8b5742cd02cd80c848484452582ff813768936481c025d846d417f85b7c14b116b68c6e47ffa2d5d0b34064245ff0292c13769038032a22eac625c31b918de8fff459f016880c8486460645a313c657c100510de086a105506ca1b950e0e070d913886c706e989038e36862b81800657c3ffd167e3f1a0908867442d10332c1afc190a197e336e08d410320d901b920c189057182f06dc1255052c463723ffd0cb2065a0c850c6f431b2446c20cc182a0b24455616b68ffe034b01ac00ab0855642e205e28200214b116b68ffe07ffa29fc0a800e77073d03ad80eb80f0e07c583ebc0fb40fb607dd21f781f7c11ae077321284236247221a548d2e465f819900ce20cdf237b0401481521c491b2e086f043503658415436291b161b320a5888eb4477a286846dc3ffd0aac8d2a434b232fc198c0671035e01aa016b491b80b59047a4477a23b91236092f0909047a463723ffd168c05a2024222cdc321414b118dc91a91fff052c463723ffd234a11a1432c819680c8491a30d7911104338a32fc1a54155a080285ae47ffa219c230a8556469521a591a5c8cbf0663019900d7806a806bb02d690b588436021c820a91e6c8d96489a8365c0fc2871202f302f182e0c3ffd08720f3642ab234a90d2c8d2e465f833180cc806bc0354035d822e88b5a42d622c988abc10051ffe8436021c820a91e6c855646c52363d1b2c8d2a434b234b91b1606c806cb832fc198c0664071d839180e2406bc0354035d8202210de05ad216b1226a1f860b4445261b2c901b06c52363d1b1606c8071d8391886f4362c36c43ffd0b4205a0023d231b91ffe8b3602cd012110c84867446658d7e848b910882cd064286d5a36bd1b160d97039081c8086f431bd1ffe8b4b215b052c463721440220a85e10318a323c0ca4190a191e1672197e351a0c9c14861294296a1b161c661ffe8b3f088ea40f02d641c651c6c8d8b0364038780e420e3e211f0fff459f8ada86c52363d1b2c8d8b03640365c1c760e460389108f824222d1c321411e90a588fff449f81280242433381a5443e60b44190a11bc245a0c848cbf0d79052c428801784155686324697219906bb416b90bb4154a14ae29fa09d8296a198c1aa20aac8aab42f0886682d724398637c16288704362c390c2969093c8586429c02bb864fc296914ac05a4093d05ae431b231ad186c41c20c6c8c6b4627818a4191686180b830a5a427610d382d7231bd0c6c8c6b430c830d820c0322e18de8619064d857c88470c6f852d23ffd10ce10ce432f10a68637a3ffd218a8e1e43882362c0d900e3b072310ba8637a3ffd215010b6030521c651c6c8d8b036401c841c7c0b16058d03ead21101f860802909e071d83ffd214c85ae431b231ad186c41a20af48af74326059e8537a292824243ffd21420b1a0fc30916441521b690d90363e08029097471da362c1b140436105508f6452d21288128e245a0b5c8fff431b231ad172e05c1431482c587d5c41bc637c1c651c6c8d8b036401c841c7c06364635a1864838c31bd1c3c871046c581b200e320e3b0723018290c6c8c6b430c906d8637a1c651c6c8d8b0364038780e420e3e20cf0c4f191706290b830c6b4836032a8645c16b90c6c8c6b430c017642e0c18d920c80c97191705ae431b231ad172e0c4e0b830b5a459b048482d0064285db85c1865f8d4e82fc85c18330869a8227048482d7231bd0bf005fa2043047a4296231b91ffe8572081d234a90d2c8cbf0663019c41a7406bc0354015b9089c0ada42422168809400642432d02cdc5ad43539197e34ea1ffe85720aad052c4523012e84ddc16b918de860103010170517de322e0a58851904ad09a6830085c18224891682d722f38178e17060b5c8c6f43062305d0bf20bf602e0a1800645c10050b5c8967025a100386cb871286630ce6852d231bd0a440528026f2322d17f60bf60c150a5a4637a19701976322e11ec8a5a4637a28f8147e0538048b2322d08a20602139505c1441521c491b2e365a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19431 23526 == pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19431 23526 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 23 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b36 : f 36 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 73, 79, 84, 137, 145, 184, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| neg 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b92 b103 b106
