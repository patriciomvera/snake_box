import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545476112387))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 20342374506501) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 21442020368391) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 83418980840616371454885892))) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279781031942) (leaf 100615985504407)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48932092846103) (leaf 48932092846101)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280490633))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894275589) (leaf 88255274414894044227608610))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (leaf 126943852662114104741478532)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (.fork (leaf 101716168335497) (leaf 128104984289417)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 24741897609229)) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 34637770711055))) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 131403384971407)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042021381) (leaf 97926681115943860034904130))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 1630279)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 110514274869385)) (.fork (leaf 128106595147913) (.fork (leaf 119310502109321) (leaf 128107132035209)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (leaf 130306155323533) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 53331750412305))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704470319301)))) (.fork (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 52232641470487) (leaf 65427317907479)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 135804116164807) (.fork (leaf 118211661586583) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144476007398866557538582734))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 70925010329693)))) (.fork (.fork (leaf 70925010329681) (.fork (leaf 70925010313297) (leaf 70925010280529))) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 110016824881924623630630988)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 140203773452463) (leaf 149311710744885116767158446)))))) (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507191877809)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419314385))) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))))) (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4227425)))))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))))) (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4456855) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424097) (.fork (leaf 4522401) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4473319)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x152710b3c0fff2b7c212c41c9e0e8f076b03b5c0ee80eee03bca3bdcad643b7a1ffe56ec439a01d500edc07ba07bb81f401f4e0fab47d795ac87cbc3ffcadc08a56039881d440ed807c107c383e2d1f1e56302b068f7a87ff95b6c0ff807f207f7d6c2aa5f15b490bf4073e03af03bbc0f8807f92b5907deab65230dc1d0c0ec603be01f200ff456b20fc156c2473b83adc1dd407c207ef81fd0ad643eea151cd49c4256014901ffe556a2b58a21ec1c940e4e0398039d81cf60e7f43a1039adac6157d6acf256872b5395ab11357599e151c8fff2a4e219b0a2d23c5a0c92d4be2b4fa32b81cfc56622b45a26aeb4555a69151cd49c433602bfe8a2c1209151ed6302b47a27fcad2484912a510736ab1815a29a9e03deeac600785439483c1ab3f55a1ab3d55a201f7d59caaccf5a1a1fff59f61ffe56302a6a83c590f100729078301e280e9357d61db40eeb2b2a877aaa6a878585c322eac151cd49c431f019b0ac61479e151cd3da2a4e218f80cd8563028c3b528815fc078543ab4fe18547352710c7c066c2b18516a8547b527113de09ff04fd860e0a938859e0547352710c7c066c057fd1518200a2a3d170cd49c425a025a812d60778077d01678ac9089ff2b0b0766a8a823b7d0b0005f82b1f02bfc151cd49c4336010b9e0cc2a39151e89f7027d03b390ed08c0e166f0f79d33388552029d038ad0d92f2ee170c8fff055d817581cce0ea7076d83dd80fa207d407d501f590fb007d9086a82a39151ed49c6b09227bc13fe09fe03c221e41148e042eaad70a8e6a4e219b00b3d45a6151cd49c431f019b00b3d47ce09028a8e4324357d514ae052c072f83a7c1dac07ba07c303e38abfe095aabfb0a8e4292549caa4e21678151ed5f82ac707828547352710cd94596151c8a8f42e121921a938863e2ae621728172c0b9705fb02fdc17f40c9e073d03ae80b880c962aa7212b00b3c052404f7827fc13fc09fb03c4a3ca910ce2c732aeaa17b1da142a39a7b4549c433608b4945be2c7203388dd5562dc1205151c8a8f4324352710c7c066c2ad8a2d2c0b4c073a03ad03b9c1f3e0fe70aa1155010958052404f7827fc13fc0b7e4787a3c9d0d628867aad90a8e4547a1709a938866c2acf217301734074103b0955010958059e0292027bc13fe18dc478ba2bfe7c141001151cd49c6abc95654ab148409025601492ab542a39151ed49c425601490ab1a072844ffcfd5aa4e218f81356f1ae151ed49c431f1550113de09ff04fd860e021aa3c692a4e21678151cd49c431f019b0085cec86151cd49c431f01c982a8604ac029202a3da938863e2930152710c7d475a0ce8b36aa98f527209028fff022c8243c1c960e8e03a803a9c1d6c0ebb075fa1d88aaac07486aab82a39a938863e03363c6c82cf549c8547b527113fe059e0547352710cd80affa29b0a8e42e121921aa808b96064f01f1012b40aff0547352710c7c066c28a73c54aa9a23ddc1f3e0fae054722568151cd49c431f019b00b001541a3ab0481454721921a938866c2a8d22d2c0b4c07c207f3843540b3c0b7e46afa1ac50ce2067403380359c0d200d7e0547352710cd851990966532082e121921a9e0861c061d02a39a938866c02c002568a9f685ec02fc03c5d148e04fc063fa35ed1afe86c04338833ac19dc067003488341c2a7804d9426c352710b3cafea151cd49c431f019b078c805240c6e235ed0ce20670057fcf8e82c015368151cd49c431f1538478c854e6425602bfe8fe42a39a938863e0336043568e7c2a39a93885f80256016780a480f06a9450a8e6a4e2291c21aa54d2a99b0a8e6a4e219b28b4c2a39a938863e03360ec268b4c2a39a7b4549c431f019b00b3d463259b48674033e01a1815fe473a55cd819c10ce31eea151c864945a5032bc1cec0eb603ba03bac0f8207d003e901fc00fe20fea07f582568151cd49c42cf01490a95054a21f770a8e4547b52710cd809ff28b48788854734f68a938863e0336016028c642a391ffe0478025613df89eea4f7c290d93db8151c8a8f47ff94f68a81689ab0523151840ff80ffa075f81d800ef407c607d581f580fe40fef03fc01f991ff6cf0c42d093da10cd4055a1640219b81c768e3e436481b300e220e36070f10a8010ce04fc25dd911800f2c8f5a462d01919159c0aff28b3216700fd8ac668f990a8f69ed14578a8988e8e076d01db81dd40eef03bc01df00efc877161a783b7d0b424f4544f78156013fc48f11d9d0a8e4547b4f68a6b64f7f27b89457c9ee04f8027be93dbca2d0ccb707db1503c10ce04fc25dd81e619e1889fe2a0a812090c928ace06070160045b45416459b0f19127689029470da1c391c3c98ad42b901b241b2c06cc037f038381bf40e3e200e0249915d60aee42bc216b8089206584a861192857fcd8d83350f0f888c00f5e42c002b3a8ae42a3d0a0007e242c14f8487ff9501ca7eed15f0ec10a8f47ff94f681db4077803bd23be80efc877161a781d9917de09ff029493bf50b423b7e1ffe53da29ad94f7c0ff80ffa075f81f181f5607d603f903fbc0fcc8ffb478b34f849ed0ac80471f21b301b2e12cc9e190fff02d08fbfa65b945789efe4f7107db521e82c302cec151c8a8f47ff94d650cd40cd6066b819b0152c0a9a054f02a7c0aa04f7527be1486c9efc539d474703b680edc0eea077583bbc0ef0077a43be03be80efc946a096ba1b050d848671067301a001aae0d5f068b14a9ca2b6d3a5429482fbc0b780b7a277ea3b7d0b400ee6697f49c18547b456d9e80052905f793bf59e8e53609ecf0fff29ad94e659ede3fbe15fe537a68af13dfc996e4f7127b61457c9ee04f7d238c03ed84a462f23096bb48750d828671278634e09151e89fe0a9e38508200216002a7843304457a17b009b2aa0d54c50fff03fe03fe81d7e076003e303eac0fac07f207f303fed8e3012d75b8713da10d8286c24338833981aae0d5f068b13c311ffe05a003f62dae193488b7724dc126e563e43ffc9e941fe209028a8e432423ffca67e8a5702960397c1d3e0ed603b601ee81eec0f8607c5a3e38a680863e04ad02bfca6865165a6830a8e4523944d83c153a143e5412050c908fff298f22d2c0b4c073a03ad03b9c1dd40f9f03e883f780fe48fe70217043549ee28b7e431f0357d0d628671033a019c01ace069006bf02bfca64089aba2150f0f4afc4f48854723ffca542851e054d81538a5c607fc07fd039fc0e800ebf03b001de40ef407c607d581f581fcc0fef03fc060e01ff6d30505230f16854723ffc13560520029103db9a5fa3d6a9b012676085c1403297ca2bfa67a53300170c8fff07dfa4b310d908d97436721b240d980d9e06e301c441c6c0e3e03880b2009b0ad2524573025f86e351ac2170cd2df45d5860e27a342a39151ed2bb295e94b410bf40e7a039f03ae80ebc07d407fb2291c0f1289ffa33d52ce03b252c785472291ca58e8e4b075381d8415ff4a2e307007fe27ba93df0a4360ff703ed03ed81d944eb6a43d0a8e4292077e8200a2a3d170c863e066f93df0a4364cb7425a025ac1d1c076e077781df01dbe8bee057f91c60a54e275070270a8f44ff827f80ecc8ece4a9e4d9a85472256808008fff29442102008120e4b074703a9c1d740ebf43b093dfd0c7c0aff2945a26ac151c84fc02170dc99bcbc2a3d0e9089ffa26b048147ff947c4a4ea874103be01ff19ee098dc46bda35f90ce20674034201ac415fe05c142e0216b088141001151e85c247ff94965096204b204b301c981c9e0e8f076b83b6c0ee80776077701de59ef8863e292f83b2d13ff476615fe042e1dc39478913de3746135d0fff290d13dd4a436524f07d583fbe92843ffc8d501e5a15ff200208028b866912a12d012d40eda03b703bac1dde077803bf30d3c9d6e523e44d59456d13df3ada151c8a8f4324a1d9913fe0bef0294813711b8c86e4436481b301c760e2e030d230d9181c06050767219610c1c0768427c03b7d8e791a7a9ede4f4a265b93df4a2be0fb6278f02bfc9ed6502a1e350e4e9e150a8f42e123ffc0c7c520645cb017e81cf4073e03af03bbc0f8807d403f803fbda40e89ab04ff82bfe7f5c2bfde2a42bfc080085c26900a2afa7f6547d49fa28e4e0733944d839443ffc0e640752076d01ef01f14514f0f8d09ab1e35d19c83de0ee268f142e191ffe0bab061b81d081dee0faf03fc83fe9a3353d1a085c51e344d582bfe885545a43c642a39a3aa8e4f074783b6c0ee851d9452394740765c3b79a33212cc057fd14ca8e7a2aec0e68075428b3bc69857fd00b8200a2e19a344856102b102b180fa407cc454721490a3629007471da1b240df2042e28b481e110bf00574457f91ff82dbe188a07cdaee78167c36cb42e033f487cf410b8a3480aff23b505b7c311407905dcf03038333885c1438b22d59664c17e0a2d21e12151cd19d4523945a9110c2bfe8155466a8c64edb89eab465a15ff3f460d9ccfa946cf4f4c89f388a382e0a868043388359c0d822a2327ab08a41143d461d0e78075c28b382bfe8aad45a4a2d6518328b50785a8b501e190e920ace0217145d90bd80aff0b6f862286df44f861dcf4f87857f8ee192dbe188a0a63aee78181c05c045b303c39167c579e0e528affa26d0affa2a74cb70fd10affa29d08679b1b0a8e427e04e4d56322a714aa706a2a65b8eca85c322eae7a34303910fc1005170c84b404b5025ac1df545429ed8878845472291e8a2cda35d90d3d043b3540a8783426ae805c26ae89bc10010b8484b204b303b2d10ce36dd78b10a8e427e13e089e1086704673a19d90ce2067406770357c1b0c0d6a1511cf87a89acfee821751178200212051ffe0459022d022d80910048903a803ad81d740ebb075fa1d88085c0a8e4292011f10d0086824683a19c40ce80cee036081ac40d804f8742f613ea8755c2a3d0c908fff2885230dc1936064e03a083a181d8c07fa03fe227fe81543ffca1bc85ec04db81678a2048f8b42fc0f7a87ff943e41ff4074003b001fe086a692cc4800bc4582fc01cd808008481454734391087c087e048b039e808ac8cf6433e233e90ce20674067581b041afc06b202924f87a870a3adc1d7d40da0fc20fba2815d02aa86e0167a865c1209151e864947ff829580a5c0530039801cc80ea40ed707bb81f081f1407c643e4827fe80f42a3d1ffe50c0443d839281cec0e7b073fa1d0813fe4faa1cd70fff284903fe80e80076003bc83e2c1f5607f207f781fe0a16689ef78330481454722a3d1ffe3c4a0b6f8622886a692cc43642eca19fa23b9e0364827dc09f407e642e0a1e590f42b7414338819e40d0008fe445f824ac260288c607ad2293814dc097e30070a8f44ff940d0a110508345a5039dc1d6e07f427d50fba839881d440f820f8f27d50f7a9b5e141f90e7c075e03fcd02a8200a1209a0ce844102490393c1d0e07364547216000a4816df0c4513f447832bb9e0737a27dc0b828ace072b22d58181cdd72a0c88e8f077bd02a824122a39a06c85802827140a9092005240b6f862289fa23c195dcf03abd13ee05c1456703a5916ac0c0e11140b294e12c2a390c928cab076384b310a4816df0c4513f447832bb9e03642365d1f9e89f702e0a1b240d980ace0797a2d580dfc0dfa06071c2583f081d5a815439f81d7c502c436421b241c56181742c00fbe89660fbe82fc0fbe824122a390c92d00b4297014c01dae0f7727c0219b0a03c85f81ef70a8e4217051841ef692cc443701b210d923c194374038ac13ee04fa078f23cd9181c14604808a306c30c41209151c864967f722d3c0b54077403e801fc01fd44f6c433602a390a480fbb42c003eed151c842e09662f4480d9087e443648f065159c06fe04fb91dac57753fad9faa3e5e085c48429fc2cfe802cf4f0c82fc13f910c7c4faa2f2f4cb7278621601e3242a399f384fdd43364fdca7ed93f56786418f89fae8ede49264faaa7ea21f790bf13eaa08f04fa59f9f05b4268137201b874fa18547a10b89f94855a27d53bcb9dca01005151c8a8f67d511c9577d2988a0b6f8ee7815540aaf0803a337809f436df42e0217051c7c8f3a460704cbc0d981aba4d982f1dc1b2e083b026001f710828c7c82fcf12cc46cba1b301c7c1007866905f8164eb3e292e3a387a4ea017054b880dc1d265e1706151c85c2432422e680c380c3a02e2817209ee0863e033604c210ce206700547214904ea036ea31b907e0076f0da35de5d3bf8321435ed6dde35fa76e6bc3e9e970d7b4aa737cca65b8f96a65b876487ffcf78a65b87da87ff812c40ef2ccb71df7076c07c5b32dc3e5410051ffe041127a48740a65b87f6a65b87fea65b8ff6877583f99996e3fba151eccb704ff8f1aa72bcd858200a2a3d170c8fff025a025a812d60eda03bc01de91df405d1077321df9869e07664294cefb8c0d8648832421a191a1e8674067713c7d59d0cf02436218198388102988f23a52a65b8ff7a65b87458a9e384185a38edfa65b8ffe83bf30d3c9cc8429d9dfb4f2b454722a3d0cd4066c054b02a68153c0a9f03bf251a81dbe8bee279713bf50a4c052803b5336c83b4c16840ee293e760f94f2161a7b3c6d151c89f6027c83b390ed0acde43082cd8a78e93c6476fc1ad278245e1e75b42a3909f8042e057fb862854721df917dc0a46278813bf5168e05a1275587718547a14a80a504e420ed30fff27828fbf87ff93bfc73fc2a3909f8153c70c54cb70fc50d7e1511864182e121ad076bcb3a2996e1d12788219060c7c4eb89df34e87275a87718200a2a39151e8b864324b3ae99d0a84b1025a025a812d60e4e074701db00edc0eea077781df012b44ec9026e01d9909f8042e26cd03b393338b80e4607038ad1c5c84441ef3a1b240d98053102a9029b80a740e3b038e1396c0ed28658464721da10a4206389d7f06e446e521b301b363f6e4324a38b81c7c061a54710c3683b5214f05e46146a1291ccc2854723b7e74453a150b003b7e15ff33da151c84ac059d83b7d17dc05a0274f813700ecc8a46054722a3d10ce04fc1b7d9366877144460076721da514dc0c0e7bcf064946e32371d0dc88dca4364836580d980d9b071d81c641c5c0e3a0647a55000ed28630465d830d915fc47181b8709d426b34256a65bc2cfc9d0810d5996f0401454722e19096204b404b5039381d1c076c03b703ba81dde077c04ad10a74151e90902733939b113de09fe04ff83b3997761d9a09b80766673432ee876fd3994767437199938372a085d366a151e851e0294814980a54052803b321da99c861da60c9286585e5da1839baa42a3d1ffe4cb7073f83afc0ef20fab03eb136590b3807ec671fa14780a5205260295014a01e2c8f6e47ad336c8151c84fc0433c21387ff9374c21f24045471b238dd0e3886c906cb01b300db00dba06ed837980e0c0e1b071d81b700de00e07038901c881bdc4d98054723ffc1f7ece1b07ad3367c085c1675078b213f084268b7b99310a8e47ff831689c28079644fb92eee6c74100509048a8f45371214c08288ade26f7937fc9c040a07050fa11a4124c88ea02cd212a40855379e0802847602154dde824122a3d170c8554055b137c8124c84980a5ba287d0ad20a075e210bae8241223a8094c166a170c8649431c831bc175c86584304015a4dc1412090c92cdde05038287d08d2092648530b1ac32c41209151e864955dca1508150c0926432c22d7c6326bc55306d05ec0a03a2a39151e8fff26dd83d690a500c5a027e02a3d1ffe4bbb07dfa1e5985408beb05370386d0d920e3603908191558d71f32151e8fff02821367c9b588526029503db99b3c8a8e454b02a68153e146a09f3b3108547213f09b3204004547336799b020a96054d02dec5e46146a1291c28882910a8e854733604280e94039b294c60151d0fff07dfb0a913865362815ff364e09f90a1286a6cd9066c6940787ff936342cea3c5a151c8a46027e3b2887ff8219c1e2c8fbf42fc967587ff81f999a960b3b9ae50867280f2750422a022a80ce086724673a19c419cc067403440357c1a2c068606c349b28547a3ffc9ac6851e0294814a01e2c8f5a45472219c6df604fc88c10a8e42320148847f42a39085c4d5f66a6140787ff935341e2c8fff07dfa4b310d908d97436721b240d980d9e071b038f80e203d2013f90dbfa24ec2a39148d1276151e8fff0295133cc9a829084436d21b301b2e13411f7f4cba024122a391ffe042e07dfa21dc086c1341421d03c590d9086ca46cba1b3909f806c906cb01b301b3c4a7306d5036bc1b7e06e806f5838d81b5c06e20376038f80e2007966150032392ee2bd2013f9042002ede06312577933041edcae3b26818120111deccff44a78253829848d3a469da27b80a620671067301e850d4406c2096bc73d8241211b1126e093609d50482454723ffc11b408ef44a78253813dc4ce80f4347180a9e13261bc0427bc99740fff03f622cdc15fe471823c8219d00d20069e99cd053c0264051a854722a3d1ffe042e07dfa21dc26828f1643642365d0d9cca73036481b301b3c0796471b038f80e2009fa215009fc80f42bd20064723d691edcae3b0318814f009902e8904d7228bd115c85055e472e89115728d7170d0a8f47ff83c5909fc0796636c0fbf87ff83efd85485bd208028a8f45c32337c98be8abb02b0815881cce0ea7076d83dd80f7807d103e901f501f5407d803ec82bfc993a89ef04ff027fc0f20cbbb0f093b89992b06c906cd838ec1c74dcfe151c8a9e054fc8518547b31d40f088bef0294932388ccc1f32166c4c8103e6331880b420f9e47cdadc38151ca750088d8a6051536e0aa0ce08ce7638c019c40ce80f9b46af81a181b0c0b3f096b8aefc7cf531840f98cc6f459b016800b43319a0ae88df64366038b8186c8a8e427e12eec181c1e421f368f9e638c0dc3a5cc4168233342fb83e6427da539c2a3d170c8649660122e980bf40bfb02ff02ff817fe0e7b073f03aec1d7c0eee07c383e9c1fbe07fa05cf83298987685580555814a40a50078a454723ef917dc0c2f438b23658782e0f2b44fb4bbba61ca2fb87df53091166c0aff07df22a39151e85a002d083f5d1f96cb71238c09d409730298143c522a6c0a4409ff0d5291c08795c2a3d983a89ef04ff027fc1e56cbbb0f150c2f4715a1c591c5c86c906cb01b300d900dfe038c837d80e38042e057f83ef9151c92cc02c001e29148c04fc25dd8eca11e568b3b1f66af1ec7e5d1f7517dc4bcd45a5039d80e780eb603ae01dd00f8207d003f803fa81fd6047825ec92fc00b012faa151e89ef04ff027fc0f28cbbb0f114602459d810b8151cb73625eda4b31501aa2bf42d001fa97d148a8e454d90ac63b5c1e21148cfa2a151c8a8f428f014a40a4c052803c423da91eac84fc04339219a23042e190c92cb87461b830f8187e062003a103a1c0ec40ec7077b83e3c1f5e07f403fc92e5415ff2ee210cf29ce151e89fe33394ba30643a38d91c6e8e3a4364836581b3606c80703837dc97100fcf638c0dc384ea0111b25d284b303c642a3909f90d52151e85a002d083f6d1f9ecb71238c12e600f1885292323064485472291827cea606166c0c87471b238dd1c7486c906cb0366c0d900e0706fb82cec1f9e8580874d04004240b266c96d0845a045b0122009120eba03b081d610b380aff25b921a010d048671033a01b040d6212d73211042e11f50648434021a090ce20674036081ac425ae474f0b8304004240a2a3d9696887b021f021f809140916072501cc01cf40741039c2167096ae4b0e0e5108670547213f011568cf6467d219c419d606c1035904b5c15fe6422964e8e77075b83b9c0f840f9f03f4a1670967ca750457f819c12096ae5215fe040045472ae511abe86b14359219c40ce80ceb033801a0819f44b280787a291808fc88fe423801029105c15f8115f4b0e151f4b21452b01cc40ea20a8f65873c4f82002170995e084b204b30259c1c9e0e8f076b81dd81dec0b8e03b932c4510ce4b0f151f0a8f658683b2d13feddbe151c8a4602ce01205151cbc58427e034791a3e86904348a19c419cc0674067581a100d820d2a035c035d80d8c0d4703588341825ae047e530e023f93172b066085d2bba77ce2e1a08f04ae9459b016700f80f6a6114e4a3e1dbb0100509048a8e4547b2aed13de09f7027d013f0957e4acf422081108110c04910737a1ca51cac872c4ab7816840a5213ba33390580252212b250ea40f7e64e8b77c8547b293c958414c743c32b3940b42f46a8bdc85a11e368792839f01d780f884aaf1f9505c26551a1cf80ebc07c402e202e3c1fac8fca42d081600955c16750f130a8e452310e8895502dc7457fb8518547a14980a500f6b612c0f578547217090c90ca6f44d58291894e44a7a430e030e81876061e076301f200b8a0fda47e7216840b000a8f653fa156013fc12bc1c2b92a0178f68c5a071b238dd0d920d9603808381c0b0b0e9a84ae3d6e151ec33016e3b11800a503d6e94e63b28457f02a3d8d9289fe04fdbfaa84dfc5e1874301ce56d71007609048a8f6531212441d0c0e6f4394a16840a5209ff02c00a8208db0395a151eca5543a901f200f808f7e64e883c196d7005a104ff9289515fcb71e0b000a8f6522127788d8e4a4c4757a1d250a529622944c078642d08b6350a3c298a1e8d1183077f42a3d1d8c0fce478ba168413ff17ba151e85c243243275c943c85cc030e030e818760c9a074303b180b8a05c807ed2160094484a29078ba27fc8d8f289e151c8a4684a10f17457f85ff1bc8c2a3913de09f7027e03cb978da3c5e0b84ca0045cb01cf80ebc05c405c783f59941205800547b28400f1289ff53170a8e47ff813f0148c299714b4817b9dec42a39153c171014cb8a6050d008671034201aa14d94160093babb7605472dae093ce851e054d829180a40052224ef127c48c46c70293cd04014241222e81176045e231a03a791d368e966316999c8b8845fd8200a1209151e84410443039591cb689fe517f46c0933907ce224ea2a3915360a9e057fb780839901d481eee07c403e41272d151c8a8f428f014a41e0c84fc92d90a8e4547b270c1e0c84fc23c9a27f85b346672151e89ff8bc536b805bf2357d0d628671033a019c00d08f18e08c423ee08008846023c82c98081484160b11048145472192125ae49a705bf216d016ce048c432821189e3c412050b58189d5813040042df24c1111bc04a4447da1089b4d51c613a844fb0547c12090c92859202d01259114ac052e029801cc00e64075003a903b5c1eee07c203e201f20194e042e054722a3d92fa852a24c1213f2322d25fc1e3cc7938e050a8f44ff43128547b25d81e0c852904ff917890b0517b2151c89ab0523013f0151ec79344ff125b092ca85825b190a8e4547a14980a5007b047a5b219a109c666ccce42a3d909289ab2478227bc13fc09fb057f9254910f60e4b072781cc40e680e77039f03a188e7c395a92908459072503a3c0ea20754075b81d781d8c086790a904004240a2a392de83c4f0433924c4924c843e043f021fc080a090e072ba22bd148c0cf64338833f80d2c102b04730f6409ef4100109028a8e422d022d81d2e8a46023e21a090ce8067c369b4918477383e7c0f3c8f2742c00ead457288d5f4359219c419d60670067d2f0b854721709148c390b248923bda470c10010b84c90d455f0f6a53e6417091ffe48f342e2817200f448f2e5c3201600756a2f0b467ba19f171bc8ce6033a0227c0a08068c034101a400d6c1522447f217b857f4611e0b003ab57651086789a70a8e647021c981c9e0746074783b581dce0776077b05bd0148c0aff0afb0219c7b20afda91b2873403aa01ee82de808671ec83b76820021205151ec801428f014980a540528245e21168116c090f04038241c151c85801d5a823ed085c06814341213f072128ce6033a026fc15fe067a033e2a8d82170f13c9160873a03d521ed10b003ab5057f8ae511abeb71e0d630aff244492254151c85c2432421600756a489e430e018781eb68fce4232023f957aa84fc054d377385472170909f8486842e202e3c1eae8f6b4c652821820021205151c843e072d239b916760464047f21a090ce804fc301104004240a2a3990c24874443d810f810fc0e4a072d2115909f80580219a02b3819eebd1a0af3a33980e54860026db4872439f486882e1321a10ebc05c405c78160086683ab513c0af468a63c2a3909f92192152c0a9a662105801d5a91b1ddc343a181d8c0580158a10cd0159c3f221e8d076102bce95ee0aa525fd63f05178474b411a8130ce31a151c8a96054d04b5d28d42f23036224ba639d42a3d9084483e03a403c5c1e0e0f0f90810a8f641f0ecb83c101e2641e414a413ff2006151cc833428f02a6c90028a8f44ff027fc0e51202e151ec8162408320a513de09fe04ff8309c1dfc842e8cf30a8f640212008151e874902c010cd008f02b1f5d5a814a0085c07805e6204b5c15fe3d1223b62f4683c342a3d10f60e4a0394227fc0b0117ba151ec80944f7827f813fe0efe421747028547b2010900ac8020e9347fd8fed0a8f4394a14a40b00ac7e8e3027501b7dbd1282c00303876fa45ee077f2531c085d1832151e8c2f4715a1c591c5c86c906cb01b300d9006fc038081c181c360e3b06ff037d80e3810aa429481ca40b000aeb2a17058005670301dcdb51d408f248b3623ca03aac0eac0a8f63dda14780a52052a029401f801f2e0e6b03c2a3dee3e342e190c928639063795c285c325710324c2a3909f80ede03ef03de81f740f4f44338fc4d152c0a9a77dd0f7b8f6f0cf615eea2238457c1f841f7647ab039b01e1517de2e9a07dba16700fb8c79b09ecbb9184d581cd8151c8fb743f003e5c1dbc07de07bd03ee81cd6059c052301f718f360867670d0e3b471f21b240d980e36070f0b9ae022d1d2c547d178478f51d9c085d1e3e1b0d1ce6151ec77e473301cd01d4c075407bb83e7c0fa00fa607d703ebc1f348f0745f7827fc6d7b1c96151e8f7b093801f840eac073607dd83edd1dbc07de07bd03ee81cd60eab03f001e1513fe36bd7797476a1dfd0c0e0f290a8e44fb8db19dc2c1f781ef40ede057f83e5c1f740e6b075581f80085c0a8e427e02a39148c2b8e0457a22b9113c089b16eda19c40d0018ca2c7507e18e9b05c045ab904c8547b1ce113de09fe04ff83e5c1dbc07de07bd03ee81cd60eab03f001e150f22842e8bc313f1151d2750457fc7189e038400896bb73987dd02bfc0fc00478059d81cd81d564726073581f788e560f9707bd471687bd11c601f2e0785476f13e783ab472287cb83b781ef4ef2e1d5607de073583de88e30471a47cb83b793a843e5c1dbcef2e19ceab976e41370e020022a390f0a8ede027e11c25152c0a9a054f04b5d28d42f238e113720707508ae43622226c19dc040a4687ab9b87ff91b6115fc46fc237c216003fc43ffc280e0f1a42fc0ffb87ff91bc80b000ffa03bd03f9a37843ffc0b001f5a1ffe46e842c001d000ec007c607fdb1ac478b43ffc8db4c6e442c007c687ff816000e800760078b31b74571d10fe1ffe0b3b0b3a87e687ff816007fdc2a3d1ffe46c003bf03ed81fdc0745078d23fed1f2c0ff7076503ff80bf009ff8d9146c7803b46c18d8b0a8e454f43309e3202bfc6d8c17fc6f212590200f0a8f47ff8501c8d3c0ffa03a001d800ef407c603eb03f980ff00f16429491aa14b20b202170c86494322218e00c74065845d72303c5dfd1a9015fe443f62f4ab8e87ff82cd80b4005a103f6319483f341005151e8b864324a337c8cf284b404b5025ac1db40eeb03bc03be80ecc89ff0294813711b8c86e446e521b240d980d9b06eb838ec1c5c0e3a061b218690c0a06584333019a04a480c8e43b422cd9d9cc1005151e8b86632da15840ac407bc03e903ea80fb2078444ff814a48ccc8b3602d0016841f3cc6521f37064942ba21be51bec8df7436481b301b360e3b0717038e93fbc2e190c92c65145fd817f81cfc0ebe03c5296506174dae2158c2a3d170c86496322230f8187e0e87076381e310a522caa52c98e36843b8f06824122a39151e8478230621478153c4615231a1188d0922072944ff8ac7c0e72859c77b304824547a247c0e9289ff12c411898757c2a3d0c928e2b438b21b241b2c0de68c4b2b1f86a50e3b037837968547b187113fe09fb078303bfd7a4aece68c2c8b36059d8b71c1efc45eb0f0d0aff77250a8f439e01d700f1089ff2301318350b4117b285621faa151ec5fc439e01d700f1089ff029491809167636fb8c03377c0fc9171022f6216800fd48aff6e7b04824547b17c5123e074944ff814a44b100eaf5c390dbee00ed0c988bd03d25803b0a8f42948a03496642a3d0a52386c25990a8f439903c1913fe052904538964d6cb41209151c8a8f4324a3ffc1356047822d7214b814be073203a903b680f780f8a03e321f241f2c8cdf052310edc1ef68f4b45f7014a00b0045c521bac01d8200a2cd81676059c07bf21f0118b43c7b56afb12f01c6c8e37423501b241b2c06c8037001bc008288a1e456f0dc5d0ad215d208028a8e4547a2e191ffe4559433502aa8155e055a055b90d3c8ac20ffa03a001d800fac0fe603fc03fed148c4460164023efd1eb48e3b438f238f91c7e86c906cb01b301b360ddf037c838d80dd80d970377038781b9e42a0026f115b515fc3d1203f32168418b406465dc3216700fd8bc39431c831d808d40bae450381051175e0a1e44b705df8717a1e86803a840147ff82cd81676059c03f321fb1159c3c3942ba211a96ca42a3d19be0fb607f701d141fee0ffe0b04be50854723ffc89fe077e07db03fb80e8a0ffb47fb83ff82c1243b703f123d798a668cd7054b02a6825ae946a0360a36190d888671033a033b80d00254646878ef980bd807ee629b10a94763ae13a151e89fb21a88f478547b148d13f60f4742c0114ad0bd83c6476730a8e52a32953d0ce80d1e433e019c40ce10cb2799485ec0814a95191c368e1e433a01b240d98067c06a3836181c56072106e7038f809bc3bd84547219210c92938442c00b2c40cb086620328229a80aa28a77057f8def9115cabae044b895047a3c2a3d89a6851e02940149889ac44e66270113d1166c4395873544e3454723ffc89c00e5b07ad21eb00ed20f4e03d701e9117dc434b1ec8401d87ff83efd876e3d3e1ffe44e0226e8f5a8547214c887670a12876e07a943d2216706d703614457fb3a187ff83f99876e3d5a09048a8e4324a3ffc89608b4f02d483f99148c43b707dda3d5917dc44b6225e81f9118b43c7b471ba36581c0e0ace16370b3b893b06f946fba1b241b360e1b071d2e9e859b10e540b4005a103f530e483f24100509048a8e47ff91249104c08ba022f022f80ec0840c052310edc0eac8e9b45f71127070e40eaf5b7dbe8a82d0831685a06bc7b471ba36580dc00e070263215a458fc2a391ffe439b21d9310a01ff4074003bd01f580ff00a46059d816701f7e87e643f6311b10bd80beb2150295191c368e1e470fa19d00d9206cc06cd836181b7e0ddf071b038f81bbc12d7223003d6918b50f4e808a8e36471ba1b241b2c06d8037001bc088c48b7b6d8d4460057fc45f8282428487ff83d6918b40481424122a390b84bc11221fa33d919ee867c467d310e40ce20ce6033a033ac0b9c86840349034a80d202546435202ebc6e2e18360493224f809188534853908ae4457a2278113604460447101b867b219f10ce206740338035380d50069012a322ba8080085c24a94a2f180bc204b80b018afa854722e190c92c41521f7a2fec0bfc0a46059d90edc1f7c8fcb43d622fb878f6871c4366038b80b0030ba08028482454722e190c928baa05d5830f8187e0620074381915148c0b3b02ce10edc1c6c8e3743f0a3f3d1fb687ae43648365817dc06c8036c01c181c0e43f14235011a408288926456f023a82ccc2c7d0ad4b566170c88a721e922fb817be0be7059d83edd1dbe160903e601670876e0bae43ee23d3d1c368e1e470fa31680d9206cc06cd836fc1bbe0e36071f03778875c191608028a8e61e222068103e0a46059d90edc0ee287695e3da38e91b3606d2087943bd054721f300e6c0a4621db90ac07a7c582416763da947cdb0edc0b00b5a2151c850402991003912df0a6e151c8a46200eab5ee1bac2a3d0c928c7606378281c0cb085381891acad8200a2b383b0815f9163f0d1e4348a19c419d60670034203419df342cda1c7c16800b423b8643d4b0e4c3d44dbec6d710e3a2e210e422e20373d61bcc38c857fc357a1bb8ee2c7dbc10010902a99714c0a10290d0086814238019c419cc0684034501b040d123bbc02462b1800b68044c58f504b81dbabb5682d0016847e342a391ffe0cd7054b02a686df612d74a350948c0d8286c246c3a19c419cc0ceb067d81a001a2e069406b78b1a91a5c0d27047f211f985b409bb14dd8a7740c02590a6d8c17fc1bb98de4854743ffc7dfd0ac43acc2a39153d0cce151e8fff03bd2337c3bf42a58153412d7529181b050d848d8646c3a94b50ce20ce6033a033ac0d280d3b034c81ad01a4e0501150f895f044f889bb53bb058053150a8e454b02a6a17fc2a3919ae0a96054d384ea194a15200a7d0c96151cc2f5429a431a857fb6c682002120586368d1e468fa19c419cc068406950b35024650bb52a7d0c590ce20d1e2185a54f8200212050d080696862105801406934182462113811568446027113db8200217090d2842c342650132409ac227c420521760088c2229115712d75291851a80d8286c252b2219c419cc0694069742da8547215454a46146a03512953d0ce2069685a304004240a170985b8040a444d01324115689ae4447012e409c2048c513e21a150bc20ce644f304b802232d09820021709858e84ca02648135844f8840a42ec2956820022a390aa2c2c757918ad79099204ec020521118455c100176b689ae444d1377a15fa26b9113404b976f704004547217091a3c06a212a7a26b90aa284b9025c014d044f8840a42f0a278857fc2a39fa4238ed1c7c86c90366038d81c3c3c7b174f03edd166e1f7215fcdb1a77010a82166e37201c2537be85c3217c817d62eba17dc3b7e771e1546151c8a96096ba948c0d828d8646c3a617c09b28671033a033ac44f88694069b01a641a4e165b53f40502826ca1361115c84ba6f390a8f42e1219211ffe4213461b8187018740c3b030f03a181d8c077c03e401f601fd407fa02e2817200ff8c219210d81ff919be07e06132a2cd80b4205a007e7309407ed42a3d84980fda42ce0617084a00fce612ba27f884b00f6f4293016016e3ca429b0a42a391e5c95360299088a957d2067157dd0fff14cb8a5f552d217ba847e0fce459d8119011fc86814673034dc1a9606ac050ba16290974159a84720aff02c00e9f8311437732c7504004547a3ffc19ec867c6112019c40ce80f6f433801a400d6c05ee026ca1361097415364205227f8099241fd0f450fff067b219f10ce20674033801a400d6c05ee4ecf059e0c2098dc82f601f8117dc07fe42cf06104320c3ffc7978400e07fd01d000ec0077a03e301f581fcc07f807fda3efd803a8b36059d816700fcc87ec609822bf815cf074609048a8f45c32149818ec054120f0238d91c6e871c4364836580d9806d806ed837981c360e3b0c312381c1bdc0a061640013440a388bae44758315c0ad2b7ae170cc04543232b20118ae071e471f236580d980de7037703878140c0bae42688a378547a2e191ffe3c110b500f39c159c07a160d3906951554055a1640238ed0e3c8e3e4364836580d98071106f381bb81c3c0a0620d9105c81edc8c76051ba191909a24f120b848b8647ff825b812ec096f02e721e590bc00bae462bc157871b256d20b8c100109048a8f42e1219251ffe404542ac82a980a4c0f6e5e030c81982e4897604b7812e80b9c840a45e3017840ce095944338816c80b743c89467b01a001ade06c515eea1964115c860204938118458048897023e2188811b40c874637819610e3c872046cb036781b760db62d43413b7b9505c245c323ffc1c6c8e374364836580db00ddb06f30386c1c0e0712050310520175c8baf062b8173982ac0f6e5e03054a530be096e03cb218245dfc100509048a8f4293031d80a821862428e2134011d604144493211a016bc1646151e85c247ff817800c7205ce44bb104ec7b940f6e42930150409a2618a151c854805330299c57cebcb8446302d6d2d6a06ae4aa82b9b8547b010c821e855a1640238ed0e3c8e3e471fa1b241b2c06cc06cd81be40dfc0e3607070365c0e040e1e06fd82a391ffe40d603cb214c812de0ace1ee5057b91edc8c57063b06468200a2a39151e8b8647ff903900f2c853204b78f7281edc8526063b050c821f238571b9fae4e01c6c8e374364836581bb60de6070d8381c140c134d057f85a8079ce0ace03d0a15d10a82085602b70147108788bae4597020e818ae2c7e81a08e36471ba38e90d920d9606cd81b200df8070103830386c1bfc0df705c322bac159c150b42ba2182497d42a3d1ffe404542ac82aac0a4c0f6e6031902e90d9086ce4364836781b3e06f9038801005159c0574600d22158089210f2080084014241219251ffe0aff1e0885a80780c3ce705670c8190f42c089470da38790d9206cc06db81be40dfc06da06fd038f80ae88aeb042b053fd082886000305020a80892083a032c2102915de9b330637819c116ac09264643a19c4127c062203628af7558045222810c95ee430495da85c32192580e60bae42f0015b80c72227c42ba2321d12ec06f94315026b90d92065844c783898183c4186080085c24324a2ebc18ae05ce4643a54a50bc20bc60637812e80cb0840a432c8f224aca4f984269a8b86436421b290d920d9606d501be41c0c0dae0707021a80870404e05d72315c0ad20c8742ba21658a4f412090adc063902ba2321d162e05994597a12a0477442892b80dcfe170c85ec02f902fac175c8e1b4387238791c3e86c906cb01b301b360e3606f3838f81bbc2c800503100951a3c86904338819d00ce00684033e0100115fe16a0681b0a8f47ff8c81809b08f6e44c7814985cc4b5be15feee1a16bc044a15ed0b8643642365d0d9206cc037c81bf81bf405744575815b858c215e2151ebf43455b82a9c0ab0050004fd827f87fe08afe030b016001f7c07cc03f123eec0fc20f7b039b03b7c0eac0f3a43c8ad151613c3b8a4a1403edd166c14320f65040145c32fd757eda3fde1fe7a15840ac40fb643c821e717af29428059b016700f6285745e4b0f9e8240a2a390bd80bee07a3a1e614a9eb1f30299025bc4a8ca523433a014f80d0cefa2170c86495fe18fec10bfc0ff74795a1e8128503f47459b016716a2c2e190c928c3e061f818840ba40ffe4797a3d190c8894281fa3a38d90f70859c036483f6d0dc20de65cb93fac03a28f1907e8e1e627f523f471d9c8f1b8200a2cd81676059c1fd02205c081c38715d4b87399fce01f901f8c8f7e7b2104825fcba247c09203d900eb304014241219257efc8a5f079b23c790f80942803d8231d8191c8e36471d21b241b3606c80370837981bee2e5c451ba15b808542e450ae90ace1d3f212090c928b4f02d4816a80fd48f3e43ca2f9c528500df747b52366c18ec0e3a191d040145c3225a8096c077e476721da117dc14281fa3a1da9166c059c09fe028dd2f12323a1f7c07cc076f81f891f7607e107bd81cd80eac0f3a43c8a50a00f64bf4607dbafd1d166c3f4942f602bfddfcc50c815fed15230b8fd12167622a813b13df58547afc4d0e640752076d01ef01f1407c907cb2337c1ef68bee02c00fccc1efc8b3b7d150a8e4547a16845b8e8ace029301ec17e443f2403e0256fc33380f1e4299025bdee54167015fece5208028b8645cf0301c18ae2c23061b21c591c5c8d96036601c481bec0bbf4ec22cca8547a2e190c92bec845d302e9c0ba80bfb02ff02ff817fe0656073f03af8173e0ca607fba337c1f7c8bee0617a38ad0e2c8e2e4364836580d9806c806ff01c280e320df6038e016007dd48b36059d816701f968fd7456714ff820021005151e985c13b10f7d41e56bc1745558fb350b4205a007e5a88d1587a0fd74232015900ad0377b54cb823f9082884440340a108419cc040a4677bd8d8200a323d0c608ace0ec214fa8547a2e190c92bea5461f030fc0c400ec707ff2337c0fc28bee1f5c22cd80b423e8a1f9f04014643a38dd0e388d960366036ac1c0e0e2e1f54a2cec1f9e8ace0a4f220e858fc61704ec43df50cce0f2f824122a3d0c92be5645a7816a00b5205aa039e01d701dd607d207f72337c1f768bee02c00fa1830b827621efa81e5157683e8c42d0be8b9f4481f912e20edd2159c3e714a2d999c8200a2cd81676059c03f221fa97cd40ace1f38a1be91bec8d960366036981bfc0e07071702bbd0b1c999c041f2ca38200a76102324883a020e01639372c2bbe4aa80c36430d2f9847cbc934d56c9a1b210d92381a0e208d9e0367134d85c322eb9269a85e8031c81b29165e8d961c1d0a8f5f272337c0efc0fb603a281f89787cf32a0800848142e122e197c0885ec1f0aa2fb80be805f003bf03ed80e8a0bae470da38790d9206cc037f037e81c7c3e23161c0617009b284d844bb012e80b9c84cc0205219c119ce8671033a01a000d0c08fe423f21184141e048c42502d0789c221600159c0649457f82bac2d403bf91e7381e611e8e8c0e112bab74457742a3d0f980736076f81f890eac2e6b470f21b301c7c3bd842ce01f7163b48aab02930c8643d941005170cbcce5ed8a12d012d4096b025b03b7d7bd8185c13b10f7d41d9c9d85701d0a8e42e1214c812de185f1683af72809b2bd2444f90b36059d816700ee2bde61dcd1a12186d0a8f42c00f7701d9c999c438b242411b2c0aab03749460854722a3d0c92853204b78f7280ed493fc029304240191c8c36471b218140d920de6071d8f24c32c41205151cb3105963029e8091884611eda826b91a3c8d1f434821a450ce20ce6033a033ac0d300d3706a383418b6242898145405094b5e847c8200a12097b2e841202208f6a1166c073642c03ab5961c061700e6cbda3457f3b86857f8ce507a243700439ca39bd16ac2b9e0cc4039791cacbd8c640d04015ec0a209c0eacbd8f459b04ec90b00e8ce0b000aff7b1304ba106f048145472ef902e142a3d6728188a03acab5f4563e85261ba20e9e8200a2e197a94856102b102b1c103604107aed0a8e4299025bdeae42a390f9885801ea581e410a64096f1eae22cd81676059c02ba23e6d1f3c86f9437d237d90d920d960366036ac1c0e0e2e0a4f218690c54dbd60b84ac380c2e09d8830c62d074c4e213650bb23b8f4349234990ce2067403400339c4f44b62a36987e7a7a383d271deca1205151c8a8f459b02cec0b38079147dba1f710a64096f1e9822bf867948e3b4b5001b2479ce0e36188fa149877dcba380f650b8655cf01ec928500f3a457f8cf294ad88b9e2e4b05801deca2cd9d5ac17645b14bb8f433a0d268547a1498191ca7ec191f3d0a1e8abd108200a5610159c1d840e7cba65857f8ee19166ce9fa167617102de30aff19e5238ed0d920e2b06070c368547a1709170c8afe1dc522cd81676059c1e67a16000fb8b3ca471da38f90d9206cc0388838ac1c6c0e1e0851214980f648c0e0b500f39c780c0c2f5e0883ce918360bae45d782b5818aef31e08008481444f84d7c115c8cf6467ba19f119f486710673019d019d60670034c034dc0d0406a4035901029275484ba05b585b10246416007dbc1df81f6c074503f12160078c80aff78cf0bbf42e7225b8a94c1b051b0c86c44338819d019dc06800673ad7182cf3c688324a375c1c76b8e2080084814547219210a900a661e3802dfd1abe86b14338819d00ce00684068d81a580d5006bc03608363c0d0406900246219412da8040a4463012e808f8952904d7211b8127e13f713350c7606fba4e8864742a390c929090030d218380cd00768451b81da90a78cc42151c864845b582da878e0948803282118414cc06c1433881a001a3c0d3665cd0a8f462d014a0647c29ac497cce84311416df1dcf0dc014c3813400b810481432422dac9784b3949664219de3142a392c62f13278b43c1e5870ef96151c84fc1daabb1f9d8e93b483413be6820021205151c845a03b081d9111fc84fc784915410433bb7685472219c09f826ba139cd4ea1cf40eba03c4a3fd90b3cf12e1cbe07824433bc27827e3b558433bc47854723ffc0a483fee151c84fc76470b8645f3017d85d7411d9e0c419210b8290d20b8105f40615818480c2805f044af0b865640231681c768e3e436481b301bbe0e360377038780a248a1f4503a31d80c8c85dc02f90bae854721e0909f8ae320d008d064683a775d0ce20ceb06770359c0d2206c01511bb9082cf3b23863d2c7d8200a1b800dd204e944e7a20fc4c7410011ace86b446b5219c40ce80cee067b01a180cec3753115d0a8e468f2347d0d20ae560338833980ce8252346af01ac414cc0a675f1b04814547214c84a8c896f033a013652a9a867c03430b921291c2a3d0a4c052803d92cc407a7c5e5dd91cb13824642f5826a41671b4e4a88ddebc14c830c6096f1683a1739135c8a7a05130cb180bb22be909190aff770b0aff615b05c24324261045870064143212312c0c4805ce45e5818c830601942151c8a8f5ddda14780a520a4b052701f890f648f4f433602bfc571c188a1dcf374484473b5d8240a2a3d15fe111b15c70ee50311438595b6faee7876e8374142e0217051f6e8671033c81a00181c08fe449584c05105408c607a7a29b812fc129e0d1c19d3820021ac10d62931a0b88033980ce83707033f01a09b5fc2a39153617fc6edd36b71f6f3b8309b105c242ed0a775681826ba167e1f7215fcee220b001f32770c85801dbd17fc70b317fc1bb9b83f82e121909680a19060e208d9e036713418547a14a9bbf42a3919ec06a211152df08455c2bfdb5e42b29130c2bfcb78ce949200e8e3e43660365c9a6c17090c9086704673a19d90ce206740677035ec1b0c0d6a1511819090c828c4a0623aca7862505ce854721189617c26b913bc84e102700bc8c455c11191314100109028a8e44070203c087c087e073d01d040e88872843360219c11568cf6433e219c40ce80d676f333b381d9823a980f740fa607d703c1d1e6e8867057fb18b82002170912cc0ed60765a219c2be48aff6dbb3b2703b203fd80ffc07ca078d2219c15fe18ca70b30a8e4336010b870deec862ff8377370870aff145985ff06ee6de7e151e8b3609c22550c2a8415410b188ead876103b091d87227bc156e09ff1d83960b85670eb35200e95ee460395e782cf0f9682cf0fee8b0482b387602059e07cb03fb9d66c100109028a8f42e1227ec13fc10d50b05216781e8e876407fb01ff80f940867057f8227c70a02bae09af822b919ec8cf7433e233e90ce20ce6033a033ac0d4c0689034601a400d6c2546435201ac8275485ba05b502dac2738048c4447024bd08c004611c5e21029178c16dc4264a95b8200aac5053141d8402ba21051085c12cc056b815b8105422210b05a43544ad817871cdc816781e8e876407fb01ff815fee30e0b3c3b2a080284824547218f874fc8441044381cc41cee073e07430205c081c3871425601670159c3a61039ca15d10adc042e1d4781ca5148c3a970adb2ea59181c09f61cad3a89151f0a8f55f6a56d90a500c0e072daea3072b42a3d13fe052957db0a8f44d58ea190ab005001c9c043c8adb2ae784ad80c07072f256fc28503a0a0e5904015d1984ec870a6b86e05670e97874c21d8402ba210b82cea3a52056b8e91521aa1192441d820e808383a5d0b690e994298e386f74af0a8f44ff03038445079be151eab1442ac385782ce07e98547a14a018b42dc74647a1559b78c1670721207ce07ed01ce1d27c2a3d0a00298a269b0a8f445382bfc2324882a1c7e2e30c13f63a4442932dc782ce0f0e8240a2a390b38390903e701dc81fb40f2647b3a1ea50e700aff73810a7a19630123108c2088e2d750a8f5cb38ac5053142b1f428f02a98155605290293014a07444042e086a8531c70de3979740f040146070667144500e2b438b238b915d606c906cb01b300e020706070d81ba41bfc06d117490542d103c3872421e22b38089056da4584861a43073716845382cec72120aff1cfa81e240e920786439402b383b08057448c922b5c0adc082a12b60e6e5c7e41005733a89d61cda8e7940ae88ace02b402b3c70e411924b9285db0085404281b300c36856f015b84ad839de1ceda3b1873b83f3a0ebc0fca456739b99ce38100509028a8e420a220a80ad039b90af3a54580ee0079243d423d990c002e864299029e828a8b2c622070481454723a3c0ea80e96474da3a792d402e864299029e8658c048c44472e348af3a301c2fea15bf0c3504004240a2038101e043e043f021fc1c940e7a03a082018080a0484073721ca91cb484564567025bc19ee96b54af3a33980c00b73e080084814aa50e2a5159c1d8402ba22b5c72fc889f0457233d90cf88671033a01a580d2016011cc4221fc20561cba0b84b98545cb38498200ae38d10540414474b23a6d28503a7a1cae0f3f03a60e3f11054464a0902864845a703adc2a2e8ace02ba2579d15ae056e06038b14915fe15bf030d230580c1c10490f3d04014240a2a3d0b84864844f782a9c0aac05580280027fc13f609fe1c360e15421aa38a94567076100ae8842e056b815b87270043c4206020ec107438c60b690e4ac70de393642d302d381e1e879e43d5254e80f688aff044f854890990057c45c3840dcbc2c367d70ba1b4a080284144415020ec107438c60b690e42415fe390d5c928728863b032391c6c86c90370861a8c314100109028a8e42e12e435101c043e043f011001cf407410395239691cae84564824a50a00a64096f1791a13b82890954d42ec952282e12e3f1172c0b9770a304004240a2a3908b408b6045b81d291d348748423e214c812de2bf90d03048145472192171b4b8e3078b83bf90f008ecb171f214c819ec8cf75791a19c419cc053e053f01a100d820689024621941111c046158e905c25c6f0e30d0b8c1535717b05c242e283cb92988e2f608008f37077fa3b3c1e3687a203cca54e06d8c16a00205219c119d48671067581a001a6c06a215eea1a68b6245bec5d3c8c5a6de3040042e12dd24717884b205c70227ca9141001081485c2444d01324115c8cf6433e219c40ce80d4e06b381a4015d409ae426c217680b9c85e1209315160a8b85c2d085c3870020021205151c85c2459d829181d5c0fca07e703ced1cdc077003c92227c15fe08ae49af8aeb86d8c0cf6467ba19f119f486710673019d019d6067806b381a240d18069012a321a900d6413aa42dd02da816d6139c024622238125e8460023d01184081484c90427aa56db75c2cec757c2cec737c397d5c64397dc36c16707eb4ae303c141b211b2e86ce495e01b240d980d9e085bb85387972aeb83d14dd646e8c37cc1c22219d1c20c1b241b360e1b071d10a2888d8ddcdbba41be529f24db20df294f927050b3b02ce0fc69c260a8f83ff0db183cc49f885356a52a13f609fe709337ca090305c2432422fd817ee0bfa6eaf068621fb0a8e4292377485472291da05ce0f10f90378f1ef7382a42c001f80571c1b3c4457210011136089e0205253ac5736882e02e021a1516cc0ce6067f997b9c0d230dc0fc2ab8e0d9e2def8115c84440797a226c113c14eb02e0a5bc416ac19891f9f040145c32e02d0968096b03be03b7d571c1b3c5bdf011101d9c8c0e0274263c4cce41005170cb7ff42b081f480fb02b8e0d9e2def80888079046071e619beb8a6286fc807e01bf90ae38367888ae5bdf011101136089e1be087918200a12090882088715c7022b96f7c089b044f0395929d60c0e02e0a2d59bbdc100509048a8e5bdea1104110c0e8615c70ddd10a4437be072daa2fc72b412090c928b4f02d503fa8571c1b3c5bdf011100f288c0e6ef70d7b48800d7e867b233e90ce20ceb034201ac80b8298d50b8109c60aa314eb06070ae942e0cdd6c2004deb16f74875e25990a8e5bc8a3b186ee8ab8e028f01490115c8eca444d82278563e14eb0c84075985472de6c6f3c3774428f029184442ab1f07872ae3816cc08ae4b7f85c09110b77485472de483c4c109020542a396f243c5e0d200d7e68172a234a412cad032c22a180c701472148cddd26efe37715bc003df90800ab8e0d9e222b90888089b044f0102929d6044602e0a3c7916ac66266ef25bba0f90ddbe26828b47501b05a15b8f0c364a6d0579867b233e90ce20ceb035918e28b6f963a8340244003414ddb91dbc858053172b8e0200222b9115e889b044f010295bb694eb0c85220b80ce205c04342a1a0016cc0ce6067f914696528af684572d440457c359d2ff41ad21e54b7521e7f1376151d10ce0c352b9b2c070a8e55d70bc2d19ec8cf743388339844788d2a26ed06704338833d8da6c347922001a424f448680433881a100d8253c20c928b3f20f305c142e022d5c0b58b1f20d0c06b106c32bbf854722a786df607e4454722a78153e12d75b5c0b5ec0d8287ea433882cfc0d001ddd5add0d67435a219c40ce80d5f06c32dd58673a40255e4c19c40ce80670034127a2831601371133e2eba596410060c928e1b470f21b240d980e2b071f040d861b41a010d048671033a01b040d6212d731c506844687a19c419dc0d5f036204b5c2e0417053114b5f6151c8522029007a48b8e0a8e8360a1b110ce20cee0687987c8324a1c181c76152c0cb10e3749cf05128338819d00d0806c168090bc60b9d0d7b46bf21b010ce20674067701a100d620d071b65a4499b66c2a3913ee1e4608008481468f21a410d228671033a033ac0d0806b106830ae506d96b6cd447f2116889342a396d921702151c85c155ca019b00ec85d0a151c8cd6066b82a5815340a9e1791a8c08c87063c020542d1974d410010b848abe07cf92109b540a8e854723b781f2e0e6b07bd01f800fbc0fba0755812b06c068b36059f81f715baeda66152c0a9a054f02a7c25ae946a0360a1b110ce20cee03400343c08fcb3cf11fd082b0815367d436421b290d920d9606cf837181c56072103760c4386d1894f74ea10401488d8ce846cbe361403d92d9246c080791479d2d84513360428026e220ec43d4d92c15fe367253a8219c119ce8671033a0357c0d0c0d8666f30a8e4547a446c6742361403d92d9600f2289f70bfe0d97c5e1608ae479d2225c2072899b02a086198715c33d919f48671067581a100d8206b2577f040145c3240991c5c86cc03720d87c09b8842a04cf863d4175c860431a90afe15c736458547227dc0800911b6c6f04004547210b8223633a11b0203ce96c2807b244cd8d8a46c68079144fb822bd115c97fc6a21361f026e237191b8e86e44364836580d980dd70391038b9b08c100108028a8e444b810a0115c8414454d820a831144b8a080084014547225f810760f4f420a214880842188a16b808fe85472148008e211fa151e86495b048d6d4170c8c2f44f721810ab0c2a3d0c92855202a20b7a8ab946d3854742a3921f22dc749dd0425d5bae0afe071b238dd0e388e3a4364836580d980d9b06d381b601b960dd706ed837980df80706072381ba40de006f406ff0381c0e24072206f701b481b9435ce03ee210b86ba435d803c8ad5b56b7004fa1e750a8e44fb86d34115e8f3a42222de9867b2ae390ce214d06b33059c1ad58ae38151c8a8f42170446c369a08af445723ce9112e35b8026f01e455ce6b5500447029dc0a8234d0429007b28547a19256b68b51a5bd5040145c3230bd28be16e805d721051099c083b09b90a8e4547a2a7c153609f7027d0ce840f228f3a4217011f911b4047103d92266c0a82155544bf04dc854722a3d322010a256c80ba3c27620e36471ba1c711c7486c906cb01b301b360da706e58375c1bb60de6037e01c181c760e47037801bd01bfc0e07038901c881bdc06d206e50d581085c0ede07cb8d5b509f40f3a5aa88b8cd185e8aae5bd5356b4298b56a9ab0810050c92add043088ba4810f4885602148528594c4d54c547c2a39151e842e076f03e5c0f2289f71aa403ce96aa035510617ab7a9155c05525e9105765bd30a8e4298814c85bd40f4f4617a5ed82f7e5f5a151c9b4d467b233dd19f486710673033ac0d82068903520d4e5152e05485f390469093d0a8e4547a19210c92b51e42a48148011ec08f703d92d4906a408aae0a0f81961113e06620a39a194116b4088e125f0a8f4324a1548150cca62151eaf1815750a8e4324215456a3288be0a7454ae151c86484324a19280cb20cd7032c2b75c08f0d43e088c580e090284824547ad260115e88ae42220225c36f434ec1a70a249c111c0445024a01e45181c0c2f4715a1b240db00e4704932151469e817970b0c18ea82002227c11360f3a420525b283114859c0fb90a8e4547a14c414ce0a6a07a7a1e45149c0c0e1a4ca1550da9c1205151eb4d04251012310d088d0f4338833b81abe06c415eeaaf4d2f2e8b3b02948d3007dbc100109028a8e42a8a51a80d448d474338819d00d0806820246224fc0898047c4417040a82002120514ee04a2024621a110d0c8d0e4338819d019d60679034a034d819ce0d271a56ad291105eaf7616fe85c1459b016700fb89910085524d55272e38da08008648465b832d8693407914447ad264105c050c1e9f2f0b2c652bb0151f04814547a17091ffe0cf6467d25b7d0ce20ceb059b05e5d1676059c0342035380d5006b9036081a900d64052907dba1f7115d4199b138fa43e432200c6f085524ec41c6c8e374364836581c8e07121a358123116d6089e057da15f1275405e40c190482454722a3d170c8927053582d68124caf2345bfa15142d940b6e09aaa3ce925f00611029e02eb9284a87b242608a53cbcb4120509048a8e4547a192513563403455b02a9c0ab009fb04ff03ce90f22abae1785a33d90cf88cfa4338819d019d60684034b01aa00d7806c106c78b3680d6412d703f12d0610cb20a6a032c2bc8d0a7c053c024621ec9124e0b5a031c02dfd0b8285b2059b032391c6c86c9036c036e80e0c0e470493219a518340b66170807dc8240a2a390c908650453f0bc8d0a68048c4c038113827eeb1ea5736102a13ae26ee0b84aa230b222b3a10c8284d845db2c7e835894f0854721921679407e24bcb819b0311433cd4338833f80d080d6703608a88c4a4033e64340a1a091a0e8ce6033a033b81abc0d47035881b000b828641566786428200211f911fcb3cf19ee81029083033d65646964482002120511b6084a024621361125652fa0800848142010106011cc96444250abf782002cec4240cb1a930f89b83544704004240a2a39151e863e19c281ec90a4c338642c901670672833af454b02a6825ae946a0360a1b110ce20cee03400343c08fc88fe530e09544246410010902988a19d0811f911fca981130e011c008148460020c012315a78ce720d0086824338819d00d08af060d0886854338833981a3c068e04d7254a44cd410015af6188a19c5a19c40d00047e447f211c16b841a100d82183a4341219d15e04c7683ee4cde00fb8859c0238811f90d0086824338819d00d0806c1035884b5d5dfc100109028a8e4547a19210c92b1dc455302aac0a500f4f596f8cc4115340a660533814c80f22b3404338819c00d0806c106c78601c091886504237019880cb0860619a821ac50ce806820348011f1118c0a0f0a24840a85bfa170116ac0b36059d83edd0c5406614391236580e2c0e370617a321d182c06311997040042e121a001a3c0d3606af8c8196660047c446f811b82910040a425d026b92d4688aa080086484324a1190118c0a0f028303edd135c8b3f04cb010290ce48ce74c452522119cc0674023d034ec1b0c05184328218c40cc405b6032c22dfd0c54060605ab0c640643c1001151cae7b5291851a865f486710340034d80d4432e642a8a231825ae840a43612265819cc09ae4bc2a34ec141ca87e08008a8e469d01b0425ae2d0742a8a35191a8e8ce6033a034dc0d0432e64463011e80814899604d7228385174100108f888df0205212e8135c85140a1304814547219210a900a96053d829e80a780f3a59320cb18091884611964823f930f886824338819d00d8206b1081d8650859b02cec655a3ede080085c2434221a150d0c86710673019d00d000d1e069b034ec19ce06991903259e444f8a22a45e3817880974040a446f811f1141c146609048649449381184124cb2a0194ba386d0e1c86c906cb01c840e48ca660c928e2b438b21b241b2c0e47039105b28283e19620b848b8643242192564ee867106b381b040ca0865905ad0196118de060e05b7030bd0cd286000723a1b241c6c0c874bbc01888175c8cba42f0036390b9c867404bb01a7028642e190c928680068f034d80d74047c45150289c135c97854b2d8285912de05e0062721e45175c8659333d04004240a1b610db286da4364836580d980e2b071b01c901c3c3236024621184613c0fb7459f8c9150d828d864338819d00d000d3603510339c0d32047c4b622237d3b1c19210c928650432c82d680cb08c6f03070321d185e935503110180016fe943658050b864324219250d0886864687a19c40ce80cee0340034781a6c0ce7034c81b104f44b2064b3c81941166c0b3b113e219641f6e85e0032c22eb918de0c57190f05ec1735a32181c3686c903908c8191a3c8671036084b5c15fe2e5605472b8dc5cf6879145330299d900c170909b284d853b3a25d972a419210c928d1e4348219c40ce806c10c0381ac40ca08b7f433102d582994196209028a8e4324214f009901428173da136114cc0a67068f219c40d080692034b034e80d82048c44dd0194108dc09df4663051a854722918151e9787188f229dc0aa4055418a98b9ac639686d849d8a1b24167e0e2b18878fb7857f8c7111bdc86cc038e042a9167ec4820b84b18e45d78c6741e74b1a707dba2cfc5d1e10aa471b21b241b9609be0da6a33d90cf8af234338819d00d24069606b381a400b9cb17d4a94a13280bc2b38e08008b3b1130a446c2e2018ca0b6f822bd5e16082f31d504824547a1925150e0544049321961180c0629189022cfc16be10aa4330a55dc71bc2e19175c85e063152b8e369b309e07dba2cfc21548e36471ba1b241b2c0ddb072381b800de0072262e50a8f4324a136509b0a54f04b7013200f2287b244e7a2a18ab8c10010b84b162079d26d3519ec867c4338819d00ce00d6703480173959c285c242ed315d8547a15045c6607b24503b1288547a1925369a867c433a01a40135c84c80a0f888883d94386d0e1c8e1e470fa1b241b2c06cc06cd836fc1bbe0deb071b01c840e4806da06ef02bfc624285ec05f38c4ec1f6e8b3b0b8830a7859f8b9880f648a071894226fc5c660f3a4264013611a3c86904338819d027d2867c044d011385bb622be0f22ae8607a7a3168143e8a1e423504c68c880c2787dbc4f6485142a39621a86d8436d21b240d980e2b070f0b9ac27628b3f07dba12b0148c0867184f22bf88274c2950bd80be705ef8b9ad1c36870e470f2387d0d920d9603660366c1b7e06e806f5838d80e4206d4037101bb01bce072406e70377821aa042e185603edd167e0a8e4547a291861d20aba4298aeed8547a2ab830e00aff172d812090c928f4f45030c321184c0c2a0a0f8196118de0669425302499124e04990c2a813651a3c8d1f4348219c419cc0674033801a100cf4067c15cd9301985c0c2e9090486494a0f8196118de060e112ba19a5181c04a6026f05168a2ac3ce95d44b912151c85480299029980f22abe74607020a80974098e0d9b154d8b6f9b7b854722cec148c1710057f8446c24941702151cb07a07dba2568085c0a8e45233095854722cec2e203087454d017050b808b57099092f4857f81001151c8b3b0b880c21d153405c142e02622831b0867115e98af3820542a390c90b07c02e0a170116ae18d84990819c4260886a222030a8e454b1719854722a3d0b0c0b3f087c8424027b210a256e3aba3c1c6c8e37438e22bf80d920d9603660369c1b7406e106e58375c1bb60de6037e01c181c8e06e00378037f80e24072206f70bfd01e9e8a06029084354085c302e055d2c11513ac2dea0617ab7400c0007914c39a25bc0a6408970b1c08ae8240a1209151c8648479d226f85eb42ffb03c8a6d3519ecaf2343388299814ce06840360812310ca0893e0331024990932b9aa151e8531055701001080284824547a2e190c92842e18042b8a00a72053a079d226f85eb40926432c2b9114a46146a05b7031bc25f0066945d72184429760baf113e254a512dc04ba05dfa13a1081484204a5d0791426f0bfed5ec00b865291850495d9c985f04c7889f113d48baf20590f3a57ad050a0282487b244c7831d8bcb431682c120a8e42560219c151c8a8f57dca2a585fd28aae5ee30a8f45c3219251574afde56588beb00cb089be17ce8be785d741005090284824547219210c92879157dd03ce9575c053c053f014f85e1687b2467b233e918ec0671067581a100d8206b2024621941124e0b5a032c8249916fe865844a504d5529428a3a442d943497d98b868547a2e195f188aae17d42beb05f62158d175d0c1b16e628b0508d404d12a7706495658819610c1cb742170c8649479d226f85f38079157ce82eb959620658460d2dd083021b6485472aeb85e168cf6467ba33e95e4686710673033ac15340a6a029a035780d6418072b2f04824547a2e190c928aba57100b8590a620a6f0537014e01e74a5230a35024990f22865852a7a2db818de0c1a05d72b840175e0a07113e294d4a94c1209151c8a8f4324abd815c400a6f029c0b8591e748926432c214f016dc0c6f060d0b8403d943d3d140c2f5a5714013780b02b82e09028482454723ce95d44853c029f017800c7207b24bcb21471131e08eb0bc2a24990ce2092729130a8e56eb8bbf00f2284de178c0bc88140c2f29579d83ce90a782f070f65040145c3256a85ce6af07043d263d4112e07b2441d822b9283a84dc432c8133814ec8bae462b94b78a350bc8c115caf0b044b8b9cc79d4b9e454742a3d170c8649429c0b8590cb08611060d02eb909825096151c8a8f4324a14800a4407b247a7a14e05c2c865843088bc1d14345096080088af44572111951241209170c8c760a3185e390a388bae44cf023ac18ae18f55bd704824547a2e190c928539029d024990cb08c6f05b704be00cd28bae481f81300a12c2a390bd80bef0a03a2f7c5cd68a46070da1c391c3c8e1f4364836580d980d9b06f5838d80e4206e206f381c900db40e3e06ef0b96c1e9eaec81767213e413ec2e7c1e752e44129183ce909b2ae2804b78791854721528152c04814547219211e9e8a061751227585c50079144b78951909b28674068f2347d0d2286860693034ac1a8e0d8603388339819d609bb034c034dc1a0c2bb14b620123114f40a7f0a222196832842a391e74ae5c029e07b285c32323d191c862c20c1177343642365d0d9c86c90366036781c565c3a0802883b020e04ea837421ba50d920d96071d838dc855410010990089a2be904004547214c812de25230a350b8f02a60040a422308af971407919291851a93b3c33d919f48671067581b040d485022170c84f6427a252ec18361035026d050805d7444185c3419251c6c8e374364836581c7606e909f206588547a1925150c0c76032c218a8322c31d96674192518b4064546378b2c432c42a3914f4b9420cec89970677035a82e7434790d208671033a019f0115c88af444daddb8447022b909441232083c10520800946a12918136509b084ba535908ae422712df8a378a8e8547228fc0a421e924a481962151c85321291a52d8abf88af824122a3d0c92ae2842a901510150e06584493218a80c0c4de609048a8f4324a2ae90a72053a049325b2832c42a3d0c928c5a170c82ae95c2c85382a5704824547a1548b0841209151e8649455d229bc0a70612e080288eb02cd261150858429a08028a8f45c3219255bf286110a5d8b7a91836060e05d72196115ac053802d702efd2b56883f098b0a8f45c321925185e8c07030282eb90cb0863902a2019a530e6945a05b704528a5b89268aca8b868200ab788185e96e80607058c12f7e10520c9286110307062e00cb095a002d715ab8200212050ce006845183058116482cbb8324217050b808b57216105ae2a570c0e185f067e06950aec4465c2a3d30f2988042a901504b03cb620114e04824324ab689169e05a902d50b6e51f768c0e0cce22b3859921c5a1f76840145670b6a90d920e1b130321c591b2c0da606ff0381c15de858e420e2ca38200a1be40dfc0e060ec202bbd0b1c883e08292da049a0ad8e938fa3ded5b2c86c9070d898191c5e8d9b06df037bc964c1b781bd64b2615bc1052170c8bba05dd94778715ab60471743ded38fc3c1938fc303808906df60d32069c287d06c8436721b241b3c0e2b071b01c409dfc1b240d980e1b038e10a286afab2d8358c2a39152c0a9a096ba51a80d8286c44338833b80d000d0f307508c608150c76146f04824324a2d3c0b520f56462d2bb88200a2e190ac2056207a7215d118b40df749d10c8f8241219250a5c0a5f07a5a31689d0c2a3d170c8649461f018840ba007ae56a5a323d5a068a6e071ba13191b2c1b82170c8649461f01eb9424a939f191f0b864324a2fec1fae87b64617231d81c5cabe8191d048156830b4545a608671034201a28091887dc446f016d008a2129208008a8e4340034f80d440d5f162a211f90aa284021692298703ee41205091886854673033fc11ccad19454724e7114d40b67598f0648429b2197016cc2dfa080084814547214f8091886844338833d81a3c2c54420c020b8135c89db11572cba151d0a8e4264014f168043168191e939f0a21040045472b3cd0ce20cfb0340034780d4408fe44d721545141e041811970481434201a601a74048c423704f8d0a02985c1657a14144d741ad01afc2a230c850d974b8e981184efa13804dd4136509b0897753590a8f45578401d35be273e0d682a234a8d0a8f45550401d2b8c27aa111c08ab444d027685376102a196cb00608028a37428e221684d3c20ec20a436581bfc2bba0902a4a8024622df90d0886864338819d00d0006ae06738a6045adca554c09c154528d406a246a3a19c40ce806840341183a841d84c68547a181563642a390a78b286151e8538062b0a1f8547a337c17de19120ca086320b9d06fe564d8dfe8241224d844b4154528d40d4749bc27a285c3217c5648c1b241b2c0716070d838ec200e0b86430ca30d9179c0bea175d071046cf01b38c09c19211a3c86914338833ac0d820d7f03212190518cc0c6703282311915c42a3d58c619261796173a134c28ea0902ac760c910481434201a280948123216ce05b421d50b5a125f276257630d2a4695a33980ce806be06bba550829c19aa830519aa83400347809b0abfa09b30c5e03048261c5dfc19b819b419620c122eba090284a002510251c58122dfa0d000d1e06bd8b15111fc84d942840642867d81a00afd42e190c928c07030295c28240a19214a8ca54f5616a19d01a3c8d1f4a22234ac0ce20ce6032d013990d300d37024a18428241219250b72093b033005b186b3a1ad11ad48671033a033b80d000686033b183a829a016b0497c1205151c864852a3295900ce8065043430351c14fc9282170c86c8436721b241b3c0e2b038802eb917ce0c07186d04814547219211ffe0b7e42508123108c40461049501250189e055144e3833280c04600209028a8e432422dd80b580b570a64848c897a8a8e8240a2a390c90865045ada1990125c154654cc100219cc0d370a1314bd0b811601468f21a410ce20674034201b040d62ae4257d81206167e9c7e0d080d5a15ea048c8230abd58366071c82002120557ba8671033801a100814848c444d82dac9c7412050cf20cf60980a22b919ce889e033a177f942308fe846f26078200233d80d0008af441708fe8200233d80d0008ae4423847e83382339d0ce2067406af836180b82ab960b8106c10358817050b808481432422d9c0b68447621d8629a191e8b1e471ba3658703c3038186c94da3665096f2f110c0e05371b788240a19c119ce8671033a033d80d0c08af488208ae861b288a016ac07164575836581bfc15e6151e8b3f0293271f8240a22bd115c844531ad06742a210481485a06488240a1921169605a60b7d12d70c7b85c1867b25344d1b41205151c8648448b8295814ae052c052d0296c0e620e9f03a883b580f7407c107c303e1c1f1c0f8f02428325c0c980a460547a170955e0ab1903e52337c568689fb04ff01e690f1cab5f4338219c90ce20ce6068f01a501a5c29dd113e22f1d501c2bfd5a7410010b8486a246a32351d0ce20ce6033a01a581a54069014dd8a7740814a27c4264aa0382002ad1c0814a9bb4223034a9208222be0992089a0457252f04ef41001151c8a8f47bd2160053142b141592a2cd8564e852a0293014a01ebe8f4a459d89e780f7caa1e0567015453b08134d05bd84649105416720b01040a92c40ac7c9e1cac1c4f72258803df2ac7c561e3dfe0b402b13471da95b10d92063921d70a8e43360a88d0aa2943c1acf15880df305a01471842a927f48b0a151caa0214c0a1a090ce80d4702a8aa7f14a542a39151e85c24338219c90cec86710673033b819ec06a20697035a80aa2aa23033501f294f722aab113e22f1c0bc209df55b10a8e4547a170954c22a7103e52337c4f720f7a42c00aab055a88670433b219c419dc0cf6068f01a881ad404d842a8a17390994079a44fd89f885536a3b6151caaba155d8136509b0aaca46b3a19c40d0006a25507040042e122e190b9ca52202f0013300f1c840a460706671097429bc4715a2b3cbc34aa2454741001151e89fb04ff01e690f1ca546433a034ac1a5e29bb0205213241134277a15feaa62151c8a8f467b034780d280d3603510a7742cb6055143c723d2913fc0c0e13f10a3810f7c85a014fe0f7f951a0aa310ce08671033c833d81a3c0694026caa77412ee088f115f0a8e553e813650d208691433a033ac1a8e0d0602a8a9f880f7ca8ed42d00a6047bfc1001151e897604bb812e41e94840a43c7229b808420c0e1090999c8547219b00aa286a246a3a19c40ce80d670348035f85444591208fc88fe442501060205420bc20542cd854aa0a8f42cf01670167607ca47bd21ef919be2a5002c0271f8547a27f85468878e45bda5588547a17090a4c052807afa3d294f3c2767468f2347d0ce20ce6069d0359c0d780d3706bb0a8e5170e097606350142508f414620b8485ce46270265c541c285a08008a8f44fd827f80f34878e52a32953d0ce80d1e433e034ac0ce208ae54dd819c01134102a279c170a0b84a29d45db064293d205c28351235191a8e86710673019d01a740d3706bb01a402cb60c4e13b3a28590a1484d6023d0a2e8200233d81a3c08ae421204d89471895fc0c3490264a6994ad82f089df867b219f10ce20674033801a094c0ca7590ce086764338833b80d000d1e034a035a811fc846407a52170953b2a9dd02e72178053ca061a460b02d9815fe056c2b290b864715a1c590d920d96070d81c4852b22eba0b8484b9026ca176027241e39181c0ae6537929814340a1a0919cc0674033d034a80d6229b94715a1c590d920d96037e037f815d60b66057f816f9115e930145ab01110088c05794607078e910f8f4a825c011184e3c30d90c00199c03c7288b909700aff2603048145b302bfc0b7c937142d618d68264840a94d381fa11df607fe2e3305c243242168052ca8b9a030e030e818760e86076301f200b8a05c807e723f695320848143382339d0ce20674034001a194afc3ffc52d205ee14be83c5d259886c846cba1b390d9206cc06cf038ac1c7c0710209d0400447f211f9118e4b860800a96c434021a051a0c86710673033ac1ab406ac03488136109b2a3230205211c0084c2cae2e0a88fe5372047e86b5a35b90ce20ceb454712d74360a1b110ce20cee0687a7d3847f211f911bc0462091915fe425c89ae85678301c0c58a536088c139a0d908d97436481b301c560e3e209d04014a000b8685d782efd12dc88aa08008481547aaa5045268845a024403ae80ec2a05e09028a8f4245039e80e820e6e43a224b5d0a5006c1472d219c408c8619e09028a8f43242a4ad14b40ed607c303e384f761f2a151ea927477da14a5448c2a3d0b84a91a42e202e3c1fec8fca4293014a40a500f6b43c4aa4347abc2a3d0b84a8fe4293014a40a50281b5484217140b900fce478ba3d6d08c8185c047f29db928761a0228d412d74360a1b110ce20cee03400343c4f4417050f5107fe0a3504b5d0d8286c44338833b80d000d0f4d2f28ed03f421f280e880764077d81ff81fec5c66501a2814146b0a38c516e8459072501d440ebc0ec651c327fe0c93060520bb0aff22370c364715a38b9219a06c90366062b41c76071c4fe50bbe131d04004240a21ec1c960e4f039881cf81d0c146a096ba1b050d8886710677033d81a1e0aff0457a22b91136089e0c87840a945c88af8547a6671181c0a6e038b24c08274c1118111c595e259828af471b24b9838e41001090288b60dbf87488647a32390c440631140aa38ad1c5c90cd083501b240d980e3b06fb042a84fe427ec14470a26d1cbe0ed6510b04004240aa19151222885421f021f81cf407410a0e88ab83bb03bd84a46580608008481422d022d8116e074e474d214612918285a090286485438a19c10ce20680143c229681f0c0f8e03c123d294f3c3d7e50c8847e4238811b81fb40fd60a4407a9820021005170ca845112ba17a80ae8841e020a210840814a84e143183dad40dca1741eb60f5703d424b5d118ea05a0b848648446309e890d0086814338833980d820d37050b214310c3c04ba03c492d78240a192114b407be47a523d7d118e27a24b5e8a16820021005170c8baf02ef015d110ac04144415010295066878247a523d7d132c08df13d126e0028d4a0b00f120f1703c021e0525ae931b4f4505c25413a2e3c1ed6a8211eaf05c2540da2658504085c807ada61713b744b5d0d848ce6069d8237c28d41e911ede0f66423204b5d263623fa50022e1a14ac073003a803b5c0f8807c80b8c8f7e85c321b210d9ca2bf4364836781c560e36038801869191ea7ff191d061a461b22f3cb7ac386d1c3c86c90366038ac1c6c0e3e030d230d9191e8c8e465d905d85c321925191e8c8e431603158848c2e190c928638031d109a82e1225bc2850222a44dd81760bc443ffc0b0c27d203fe039fc1d7e0f8b07f784b5d0d8286c44338833b81a1e042e057f92a48200217094f968abe03dd010b815fe484209028a8f432429e3914ac0a5a072f83a7c1dac07c107c303e380f9485a1021709c7d0a5207824547a17090a4c052807afa3d294f3c27a2434021a051a0c86710673033ac1a740d67069b81a442cb6276742e721788178e28be080088fe423f22318c34c17090ce08672433b219c419cc0cee068f034d81a760d6a0b2d81739132e04d842f10a2f82e129d6d172e0e7a039f03ae80ebc07c403f801710171e0ff642d081205151e842e0b3a81e254b0e8526029403dad1eae985c13b7219c119ce8671033a01a000d0c271111fd0fff13b3a17b91ad68d6e4338833acc2bc100109b084d944cb012e820541a511a5486710673019c00d080681307504004240a9d4508b408b603b084b5d0d828671034008fb8217274d8200221780862102a09048a8f539c2247c09200e4a074783b181d9492d74a35016840d8286c44338833b80d000d0f138fa14a030743a6e0b8486485365a2e680c380c3a030f01d041d0c07c807f5017140b9007fe42d089c390d0086814338833980ce00684069d034dc4e30257f030d252b51c6c86c9070d838ec82742a3d0a4c052807b7a3d6d0a30964a142d047e4230811b824644ad92cea9c2e25784d060800848147ff811f911fca6e41375219c119ce8671033a019e419ec0cfb068b834780d280d6b1115234980bdc0418026c29bb81eb694c4023081231127e8e92151e8528136ba95fc97b42a3d30740f5b4294095fc4d9e186a08008fff034221a190ce20674068f035ac44548ce702f7010602d96102a090285040465a12f9092809cb44dda13b0455c2a3d30740f5b42942585824124b5d4a46146a0360a1b091b0c86c44338833980ce80cee067b033ec0d000d5b06ab0343c160c26a6443d8124409240e4f03a2a16844d52257f030d252b51c6c86c9070d838ec9d342a3d0a50183a1cb704004240a9a85087c087e11570a8f531fa1564154c269943ba03fb90a5097c64d160efb020021205151e983a023f223f91ebc8a4a03dca237c08dc186b08150a8f45c3219250a4c05290294016842c0225df133921b210d948d97436728afd0d920d960366036781c560e360715038f80e2026710c3526614cd914bb081a8321d0ccc0bcf183f04004200a2b3825d01d84020a220a80814983a023f2237c3d24120509048e1b4387238790d920d96036601be41c5606d406dd81b681c7c061a461b24d344c84048c4493824990c928ace0ec2018142fea065844530333c12ac88da08fd183a023f211b83d2412054c0889061300098c11c3686c90715838d80c34a58042d0852b5191e8ed74bc10401530a03e581df6261a130f098811c5c86cc06fb02b383b08183a047f210511054232e0c34a61b186d0b3e03f72237823f44ba12ed41b211b2e86c90366038ac1c7c8b0a0b4226064717295fd0d98071c064724f1c2144063103d821f0108e405b41655061a52ef0c368240a1231124e25f043ba03fb90b4225f6030d230d94bbc8e1b4364838d92f9c38b90d98071c0647a316830743d5a4b30259942d08975d1dae25e7471721b300e3897860c348c3652ef2386d0d920e360647a316830743d2e211a8e3a46cd837dc170c8ace06039ead824122a3d170c8649495e095fc0c348c364a56a38d91c6e871c471d21b241b2c06cc06cd81b601bb60dea038081c181c360714071d836ac0dc006f00703837b81bee09264813040d429760658460fa4f30197e0cbe05e7817a40bd014c202ba215a82cea1341026309688157498a60253259e824122a3d0a8404aa050381668143c05850a3e8b1e877da5748324a32a84b12a5914715a1b240d904b324b1a8e3e43660365c96648b090e208d9e036712cc8b00a57482d0895fc0c3494ad471b21b241c360e3b45850aff2e85106a09dd24334c56c17090990142804d7214040bb40a2f42f105ce82002120508fc88fe4230012500814884711570b86471da38f90d9206cc071583878208430da0b8486c146c3219c40ce80d1e035a0951909b084d9472ba13289c2c397c2726a546433a0d478715a1b240d904d3608c04b860c50190a09b284b902002170909b284d8425c013280992949619ce0690035a013650972948a0c92a53b032c28b090c1c14570e1d0e3e43660387820520c364603972582002100512dc04b802882102908d404210829040042e12136509b084b8025c8265c132c22ab0b9d060e13d5140e151d05c2515605ce82c3090514560241a128ca1c980e8c895a0800848142e12937d0812045a02430938849fa1867433881a841ace06c106c78173945e204d845e58265c179404ca0320a35f90ce80d47121422da8665c17090c90a4ed4338834781af604d84320a1909179606640623817390ca086b4433a0d8682e1219210d420d6702e728bc409b08997026501501199491ba0b848d5f514b86b18200217090c90a43342af015801ccc040602e48914d188e2478124f892e5498e0b7e46afa1ac50ce206740360835f80ca086640c8306484665019410d8286c24338833981a3c0d7b06bd013610c828a2b05b3063685472192149500b7e525781905198e065049ce050f4360c2a391af68d7e4338819d0300e8d47272b048145472357d1acc8671067701a101a94139509190481454721921120c247e1240219c41a36069603608601c0ca08b7e4358a35990ce80cee034101a401afc0d4a026ca13610c82855146630319809c0047e44cd224fc278c357c26422dfa09028a8e43242251c14fe142a16fd064842d602c3848da0650498221b050ce20d5f05b582bfc2e04192148ac064143320331818cc2465123184d89230013650d228ceb068308fe8c3402a391a36099a522b815451a8e8674034108fe8270223c8360233b81a0e23fa09028a8e4324219091af686be46bf235fd0d8086710673019d019d60cee034201b040d58067c06a381a441a0e0b0f426ca16b016ae048c4328229fc08fc8551449f82718455c1001090285c25211a8bc409b0a2ec45e5810f810fc23d40c830a8e4324219410a800a6a0aa305c242e72359d0ce2068006bd8190945fe8b0e11fd05c242e602e680e82076102e422878200217090c90a37e11f8217300c380c3b03a081d840b8a05c80c6e28ae01af686be46bf2136509b086710673019d00ce00684033d01a300d58067c06a381ac44640a32302d601029111e0424115704004240a170947b68409022d01170100e23d1435f235fd19cc0ceb03460352c0d580691026ca8f480b148bb70acd04004240a8f3d087c087e040308f451afc867444f50c4a2df906424625234882e128da4478c8671068f035ec09b0864145e5a3148324219c00d0806aa06b381b04473623bc032128e00c0c410010b8486be46bf235fd19cc06740675819e80d58067c035881a4416fc84d9426c28e8c081484cc02120173918940bb7058b263e4455c10010c908418020d01621162c8b074623904c820021205151c85c24324216b016ae048c4328229fc470086be46bf235fd19cc06740675834fc1a8e069102a8a136509b0853644bb012e8453c173a0c82863246290a8e432423bd82c028d1e468fa1a410d2286710673019d019d606c1069f8351c0d620d7f0320a1909188e0626465304004240a2a390b84864842af015801f5c040402e308d211af686be46bf235fd0ce20ce6033a033ac0d0806c1034601ab01a8e0691026ca12f90c4c058a4587a24ac141e0b5746030a8e4324219050c848c47031308cd4097c04d9468f2347d0d2086710673019d00d820d3f06a381ac5194c2a390c908d174346234690ce20ce6033a01b041a8c06b00350019410cc80cc702a8a2df90b5814da08008418020d058a820021205151c8b7e42c4a2c3d083204be44650283c091889470aa304814547217090c908642517fa3128188e062602d6017391ace86b44338819d01a7c06a2034303618b5cc12312d6c19420b8486484320a190918940c4702e72359d0d688671033a0357c1b0c10d116fd06915174233ac188e0d7f0c8505c2426c28ab117965ffe0c908d1e4348a19c419d606c106bf819410c64190609700446026ca27292728347e0db090ce036d236d90d980d9e070f01c8116142a39151e89fb079fa88f10a68088e04e5a34a919cc0cf7068f83518115684d844ed85518814904e86e58375cac341b210d9c86c906cf038ac0e201029186d05c2468f21a450ce20ceb06b3835fc31b8173a189404b9032126cfc26cc8a84200435a908148cee0ced0d1e4348a19c419d60670034203418b82c136509b084b80266040a82e123e181f1c139343512351d0ce2067406b381a401afc05ce514404d88625019091af686c04338833b80ce00684446b0bcb0c8305c25135a19c40d000d7b0c6e017390d688d6a433a033b9136c17091ffe5b220cf822ae1a5c13c209028a8e43392339d19cc0674069701a180918844e029f04f28343019d8b82c17090ce0068406b385c150b9c8d074c6e233b83604231ca524170944548671033801a101ace170542e723419366a54a6315e2e1a080085c24259025981dac0ee703bb03bd81df6877044d7a34790d2086914338819d019d606b10683035fc11fc864242310311c161c180716fd0481454721a100d2c048c429f01138278c341cb82c12090b720aee42bc224e82d8c29f8328412050c908a5b0272078e87ff96cf827609ca837e237ed0d920d9b0715838fc9ff42a1832c4582430703c6a08028a8f45c3226fc13fc0a6e1109212d012d60eeb03bc03be83d04273e09048a8e4547a19253fe4200210f3a2d28169e05aa073b03ad80eb807c103e901fc01fd40feb03f222bb90dfc8dfe438021b241b2c0d9e03640372c1c36071606eb066710c30866a066f8720d1fdc92cc022202ce80f1084fc04ad1ecc8200a2e19423221ab42b102b181d5407d9040d87985428c0448022507e88438e86c9071d8401c333887164717236580d980dab06ff01c280da2202d10e4010f111ae7eae374286fe151e85b9037f01c241c560aee4cce233782d8c2a3d0db00ddb071d8401c333887164717238bd1b2c06cc06cd837f80e140df606f782bb90ae88aba447f9c248200a2a3d170c864950ba2293c43108c37061f018841d8e0ef707d781fe40ca40fcf50908667119be0ffe459d0819043262131143f040142dc81198082886c846cba1b240d9806fe0384837e901ac1005428c2179109086671200e8e3b471f238fd0d9206cc06cd81bf81b2e0dfb29bf0401424122a3d1174045e42b30401424122a39151ea144422c822e808bc0e4a03a883adc0ebc0ec6076383abd09580b3b10a308569149c05280f1a21d251d94844403361dde8547a287d0a1c898710a7a1b241c5607180cce2337c19bc317e0df80e3b0803866710e2c8d9606ff01c2815d680b61bbe9e800de104014547a2e190c92a1210cce2337c0ab413840e58230dc187c0621077b83ebc0ff20ffe5032084b51bbe9df2436481124aa8c1005424a8a1e44c30105111ae86c843648daa85c321925187c0621143f04014715a1c590d920d96036401ba43140105208028a8f440f01040084208161051214780ab2055a05530293c14940a4e02940667127080e2b438b21b241b2c06c8036c036e81bb606fc070d838981c760dab0378037f80e140722107aa1128e94412090c9285b904932235c15d6202d0577283ad0ca416c608028b864f1a2281c08880511486a825b8130e042e0214810a0175c9f7444ab217800cc285b205ab083380fb4076403f421fd80e8807ca077d85c4015fe16fa151c85c24324219b016fc8d5f4358a19c40ce8067003420359c0d04069006bf06370415620b645cb03278193e0e7a075d05c147e5410010b84a0aa455f02afc1ccc0ea603dd03e7c08080aff23ab15f62c0320a403a401e190f040728078797058547213f0b2242a3d40ac199c466f8157019bc208b0803a38ed1c7c8e3f436481b301b3606f9037f01c240e220e1e06fd880a40ae8843639050a8e45c321925186e0c3e031083bdc1f5e07f907e7a3ff91674206404ad081e11bfea06b036601bc450fc16e440e08ddf4378a1b240d9806fc070b203585472287912fc078c4523a05c837f237fd0d9206cc036401b582682235e151c844a0ef90287912fc183803c6212b009f80867050fa2879117e096e3bcb048245c3219251c5687164717238bd0d920d9603660366c0db00ddb06f301bf01c360e3b06d581bc01bfc070a06fb01c201bde2034461f018840ca40a1f501b2112809382bda0b7205b1384b040148038807908520aeb02bc2112900d419250b720578500f8aee85c3219250b720adf05d722bac130e0578457722efd08948036151e9b84055d270b0e12c1005151e855408420235c10ac040142ba210a840189c254324a16e40cbc16c6170c85b902892287d130e0a0745d7228e9318a0c7a0b490b864324a16e417fc0bff032b03298302e871646cb01ba41bfc070a0274a2bb9089416c608028a8e45c3219250b0c1fca45d3817e817fe0e7b075d83af81f0e0fdf03fd0605d1c568716471721b241b2c06cc025601b200dd20df60274a273d0888044904bf010510f149d84427e0219c166c05a107fba19b0d9e41005170c9e944222011200892044a0f5507e690ac40ac603ec810403f441fb9437ca6e746fb415d10b441faa4364838ec200e199c438b238b91b2c06cc0378037f80da27e9e12fc144a1b3e0ddf037f010f115dc897e02c602c6828942a3d0ab40a4f0527066711c5c86cc0368843c8200a1209151e8b864324a7cfd0a3c055902ad02a9814940a4e02940667121aa0e2b438b21b241b2c06c8036c036e81c360e26071d81c480e4419aa0dc107dd1187e0620076383ff90828892642cf07790faac2a39170c8649432c22eb93ec48459072501d441d6e075e076301d251d9484fc0433819b00b3c6cf208028482420a2249908028649460d02b7c08520428021502559199c2f5e08028c3703b103ebc0fe807b843c623ff91fb68471031a0219c08fc8429021401a0112ac867102d901aa81ab40b0616550a8e4547a2e190c929f00461b830f8187e062103a101d881d8e0ef707c783ebc0fe807f9086a87c6d0cd40cdf07ff216780a481f1c43648377c143e8a1e445f825b812fc078c427e0219cef2c1b20ef341005151c999c4d00038ad0e2c8e2e43c621b241b2c06cc027e0291810ce06c80378037d80e380414450fa28790c881d84445f825b81ffc8b363bcb0401424122a3d0c929ecb4715a1c591c5c86c906cb01b300d9006d806ed81bf01c760e470378037f80e440df60803866a80cb09ee1020a224993b0885450e0ba1298eca4100509048a8e422c822e808bc0e4a03a883adc0ebc0ec602872287d12b4097e062d01d251d9484fc033601678085c6cf2080284824547a2e193338861842ae0401d1c768e3e471fa1b240d980d9b03740377c0df206fe06cb838781bf60aeb057727aad1174045e0d6f2287d130e058c05d7217a02ba4705ce93c12090c928b4f02d4816a80eb807d2057721bf91bfc8dff4364836580d9806c8037d01c580e081bb64cce22cd80cd46f9a09048a8f4324a7a15169e075c03e903fac3310998e43350337c0ab4059e0dd89dd18f30879b91d8e79f20dd086e94364836581c76071637331e72436481bf81c5605784cce2401d1c7e8aeb46cd8dfb837e038ec200e0aeb2b6d04014547a78f03cb4855a0cce238ad0e2c86c906cb01b200dd218ae0829040145c322b180fb21b3a4adb253e037f410053c9e04ea44c3010510d908d97436481b300dfc0dfa3a51040145c3219250dd086e9437521b241b2c06cc0364038ec0e2c06f1020a2667108d409860803a30f82894100508201e330f1a078a53822100748541d848f150a8f8547a2e190c928c3e061f818800c4206540f13a15683338934a2b6d0a8f4f09066711554055c0f0aa1b241b961df2050fa786c3c2613a60dd28dd646cb036780df407003bf30ddf0efd8a1f8f0509be838b238b91b2c06cc0378037f81bec1df9143f040142dc8186113ce1df2050fa11a43bee9de40efda1b241b740e1705b7810a44ab41be40dfc1d84458d0af68241277b0124c9d844a6906d886efa1bc50d9206cc037e037fce944120908d20b1a049322bd92b8e1b62088877723bae23fa167c0ade0475076110b3293f80df304fc367b08bf11fd0a8e421704b300f1884fc367906804683219c419d60d6703489644824122a39151e9be60ec12255c0ab805540cce260441c568716471721b241b2c06cc036c0372c1bb606fc070d838ec1c8e06e90378037f80e440df60966076880f7c0fc70757039b81f9407a847e701e1909f808670ec28720c36f08aeb04a5815e50934249a080284824324a2b383a508449022501051124c9d84425307639335406584e12a2c680b181896450fa3068b02c2a391cb40e9a07ab83d6c1e9407aa03c0213f0d9f41110d9e4100510ac15d208028a8f4e8f01ea1159c1d4d0cce260441c5687164717238bd0d920d9603660366c0db00dcb0380838ec1b5606e003748381c1bec0def055d24b303ac084490eae210510b0a8b3e29b106494cc4a6d4c0b5c196209048a8f4324a1124089408d6049321514150e065844df016b8139e8590462d898e8200a1209151e85b905550336c200e8e3b438f238f91c7e87204364836580d980d9b06cf01ba00df206fe0715836ec0e180d97070f037ec1b6c06184e93a2cf83a508449022501051124c842902141b34857585788200a2e190ae8885602f401051175c8449026204ea8200a2e1939041cf845670742d200e8e3b438f21b241b2c06f9071581be00ae88618442b017a02bce15c2080286494cce260441c568716471721b241b2c06cc071d81c881bec19aa02ba2196110ac1b53422484148200a2a39151e85240e580667130220e2b438b238bd0d920d9606cd81b601b960ddb038081c181c360e3b06d581b700dd206f0038501c881bde0584055d229dc385004824e6a02499386688cf38650401424122a39151e8b864324a1514298404aa02a102a1c0cb08f6644df03ced0cc284e944e7a2ef80892096e04bf02eb909f4041443c322b7c10ce04c802cc026b91f8c8d1e431a011c40ce24f0608028a8f45c3216e415540cde0803a38ed0e3c8e3e471fa1b241b2c06cc06cd836a80dd00ddf037f01c241c56071806f38365c0ddc0e1e06e7837ec0c308aeb0e41a112408940414446b816c415dc8acf05d72317c179e05e9050fa281d085228ea38b62e1a151e8b8642dc8705c388c8aaa066f0401d1c76871e471f238fd0e4086c906cb01b301b360d9e06d501ba01bbe06fe070781c241c56071806f38365c0ddc0e1e06e7837ec1b6c05a4430c22bac38ae85b14225013a509d489be44c3902c8200a1209170c8aee42bca2b3c0ad0044a05d72317c08288926446b82f3c0bd20a1f4475189e8547a66711c5687164717a1b241b2c0d9b036c0376c0df80e3b06d581bc01bfc070a06f782ae915cc70aa0894127a0c9288d74225013a936a60a1b286f1c1b046b9c248200a709538361c24441d08d785758aee824122a3d0c9285b90e0d824990b628542032f153b8324a11280b601b530cb104824547a1925159c1c110db1999c8200a1209151e8b8645550401d1c76871e471f238fd0e4086c906cb01b301b360d9e06ef81bf81c560de706cb81bb81c3c0dfb06db0186115d60aee42bc22d780b180b1a0224824990a248a1f420a2261c140e8bae423a02698179e28ea0800848245472192516940b4f02d4816a81cec0eb603ba01f040fa007f003f223d59159c04ac057721bf91bfc8dff4364836580d9806c8037d01c580e080618460b02bfc376c8b3e03f522d980b808d5f4338819c00d080d4e035402ba815f6889b0205210c4cc3410050ae8858e442b011a820a412090c929ba40ae706e55169e05a902d501f911eac8ace046701688dcc43f3d0f5c85a237290a8f42ae04211219e66720d9206cc071d838b8200e667215dc858e4ad98dff8dc39b8885c321925187c0620031083f3d159c08ce058fa287d0e0a8d9e0de5100737090e3e43660365c9a0c60449a0c402435a4261c18bc2efe25c634ea27bc889f1d2f04e94c788c368911988583070227c79d41005170c8c2f4715a1c590d920d9603640372c1bae0e1b0374813a509d489be44c38261813dc8bae4269041484c389cf8715a1c591c5e86c906cb0366c0db00e3b0391037bc33540aba432c2151436a6844a124d15b20da2a36580dcc06e930d904fa044f88ae8200a2e190ac20ac60607011200b0256da151e8649437b01c5815748668185f10ad0d230444043382bfc346c22be08028b8642b082b182bc41110275433ac348c2dbc4ab41128ac4c1604089015e6151e9a950d55a2abc1f7c0c0e0d87239a81d5407bc03e901f641f368f4e4803a25f81c768e3e471fa1b240d980d9b06e301ba01bbe1aaf43770373c09b889cf4467026f90a1c899b140f1b0503d421f901efc0e6f07e783abc12fc1aba200f040142412192535d48a5f029801cc80ea40f4b44bf0273d0dd086e9437521b241b2c06cc036401b401b8e06f1026e214392ee618130215011a843d46b9c33d01ade35a70401424121104110c04920743813a5200e90a70dd104014241222e808bc0490076383a6d200e850e471da1b246efc1005170c86494d5d06af1187c062103d7228791bbe86f04378a66840d920d96036601b200da00dc703750137109d49773352f1ab407ab1007871da38f90d9206cc0d57a365cbb9c66f8355e86c9071d83eec803c10051b3e0dc603741a9a860706a94354c1a8c07bf1a9c8d460f9b8547a2e190c9285fe05ff81eb1185e8a6e04bf1a128d00069ec7dbc1371310404ea42150112443d41005151e8b86425a025a812d60769426e23038d0bc12090c929a7e4297014c00e64075203de01f241e96897e06070273d345e685634d00c0e03e60100509048a8f45c3269b91174045e048f012401d368a6e04bf068bcd08469a51cb6897e0d17866f0cf3468e0d33c3038d00430381f7619e9424122a3d0c9299bd0cde0690d0aa4053a029c85dcd10d606c843652365d1b3495604364836580d980d9b06e301b881bce06da071f0377809b88926432c228180ccc142c4473851c8d2021b240d905dce0dd00e2b04e7a637c2ee689be46cba1b306e743038345e3d3e19ec8cfa4338833ac0d0806b2096985c08200a1209151e86494537025f834388d96037301ba409d489cf4220814c0137c8c1b0267030bd25f21372170c8dc7038b013710bd230be14dc1a111b8f19d70ce5a1b2437441c592604273e0a1c8ddf437821bc50d920d9603660372c1c360e3b038b01ba81c8c0bae44e7a56344df42a3d170c8649461f018841d0e07ae4537025f8143c8ddf437821bc50d920d9603660372c1b8e0716037501371139e9574137d19e744bf0f4f87a7a100509048a8f45370675c33a684410207013a90dd28d96036801c58186c858110f50b864224811a8336413aa080299cb43648367c1b8c06e8026e26208c7041005170c86c8070d81051175c8ad6062f02efd0e248d9606e3810a826e42338cd5c21ac808c100509048a8f45c3229b8119c19ab42208221809d286e8437521b240d980e1b0378860045d7466a4bb9c16b89cb41b211b2e86c9036601ba030060dce04df09cf86efa1b240d90604e0cb086042ae10c0e215f06494715a38b91c5e86c903660366c1c76071c06df037bc191c92c920c50a8f43ca21f911fdc8cdf02c002b38181c537232e88cf6433e233e90ce206740675833f80d0406b20cbc05c08240a23e90942451a09028b6605b5861ac8a341205151c8fff0c85227bc0a980a9b027e027dc30f8990e433881a050d048d0746b381b0419cc06740677033bc0d180d3706a5835d80d6206c002e0a17013224045644a30123108c005ac05ad02d9816d412a20c9a86264313819344c9b26370224285fa039f01d781dde07c403f803fbd0fbc8f2a47eb23f29253c0580060702cf8159c579e322e64ca320e170a1596097b106f0a8f42e1219211ffe0a1642862187812f411214c4c817e80f8807f007f7a1e250fbc8f2a47eb23fd91f94929e02c0030380b400cdf02948424061b417090c90861c062721710890c1205088a440a167e4f66088a1232080088fe4c7f020b822b41001320a120616cc17020b8805c5224308ae4457a20b8088a048c449f82518a6bc120511fc847e4230024fc246412050928223e0cf806b121f50401420f021e9231e105226041c5a08008481447f211f9307408472c2d048142e0a1701092c10f74447a1a110ce219e60b8298d80b81042a10f50dc60374055d026e417090c90861c061d064082d602d5cc03c2278246416b081d42e191c5687164364836581c36071205d72130018ae2efe0ce08ce74338819d00d0c4a921c568716471721b241b2c06cc06ed81bc00e380a1f4322218e8503c24ac24641209151e864942a902a1c0a880926432c22d78851c62b45d7426182754386d1c3c86c90366038ac1c7c10070c330a8f46ed8379814748a3b45250a0684c301124275428e8503c2378246417090fa807d80b9d05c2461b81fe42e742a3d170c8e2b438b21b241b2c0ddb070d81bc0175c8987062f160e83382339d0ce206740343187c89250450929aa170208900c0e09d504824547a1b602b0a61e60d000d5f0c0e05c18200a1b201b960dd7020a21378a2d4372c1bae04de09ed04824547a12b812be249a137c13a608c01232306e100611be102a0ce2068011fd06c906e58375ca9546170c2fc376c1bcc0a06146f0a8e44fb025bca94c34790d2286710675819c00d080d06307504824547a192512dc096f03c8a13a90aa40539029d024990cb08c6f05b706698200260cc54741b841bcc09a7147505020a130d7b4360219c419dc067003420341c11fc964a08fd0524151d042a134f0a8f4537811a428941361135e8418303b0400454721b051b0c86c44338819d019dc0680068b8347819ce0d0f047f211f909b089af420c0592813ec12fa224c17020c82864243190311c32842e190c928bfb02ff06188200a21bc9fcc1b211b2e86ce436481b301b3c0e2b071f01c40813419f0457c12050c908684036090b286ef85f8518bc144a197419420c82867043388d7b83382339d0ce20674067b0357c0d0c43ee080286494307040d50cb08e1b4388232f8197606c906cf038180d9c177d08290b864a87a5de80dd88bae46cb070e85c3237181bbe04dc42872133813360bae4503a387d1b36377a08028a8f4324a10510d9086ca46cba5ec50d920d96036601810180c0d9f071581bb01b9c0658443d2186909bc0544022c04f68200a2e191076083a026e2133813360bae450390408200a10a8085004dc4b0b89eb836421b241b3e0dc607158186908028b8643652365d0d9c8d960366036780dd80dce038805ba0175c84ce026e225f8107604de043d211604f5c16783f142a3d0a4c178e49ec84289140c8e3643648ddb8547a1498146e93d9085125b546f345aec547413f0547453e45d743ffc1a3c0d6b04d72136112ec17ba0d0c12322b3210060802883a020f05918200a2158b0a42e190c928bba060304188643c10050872565a151e852a191f0a8f4324a14a882bc1005200e1763020a21b210d9c86c906cf038acb88c100508540429021405d65206a973c070f24ed10d985d622e52186a151e864942dc837381bb40e1a0b742306c0c1c1035432c21c390c0c0d96026f038380e3404f442a082a1c18f605b80b350a8e433602a7c0f9407fe07fb14ee8547a19250c1c1035432c2386d0e1c8e1e465d818180d920d960366038d80dd80dce0647a1378154c13d21c5686c906e58375cb7442e191c768e3e436481b301c560e1e0816061a8a529007854b02a68153e12d74a3501b050d888671067701a001a1e5c160e2040e21abe970a0d630e36071f01c40b7f42cec3c3419c40ce80670034201a0808008481447f211f908c408c72c8d089e2b9f0a8f429492c0831304be870da38790d9206cc071b038f8aa042ee85d742a3d2682852a217b05c142e022dac97a422b9113c089b0a758170525e8170208028a8f4324a10a80850150f44f5a15102ae2137a19f494ce0675948a820023ffc0b3c059c02f702b6d084c13620d9238da08a008db28e70a8e4b04814883c0434781ad6152902f704d9842504d885b7018389a7417390bdc8d6743388d6b85472299808c20551423e21425144e140a0d028ce61a6f053209c916b5115f048c4328214d814fe15460b848cf6467ba19f10ce20ce6033a0346c1ace0d37034101a4008f8952904d7213650b9c899a42ec8145050bc255849342a390b84889b045724d7c19ec8cf7433e233e90ce20ce6033a033ac0d14069806a701aa01ace06c1069b81a400d480aea096b85a000aa2967902e72133015b404d842f08afa8240a2a390a900a6602462113011b64faa12ec165b44d72289828142a3d0a5212bc2599040042e1233d919ee867c4338833980ce80670033c0359c1a6e0d760348010291136165b062701739142c84cc056d011e8427c170912ec050a42ec84d98200212050c9086504a3501b050d88840a4338833b819ec0d0f0aa908ae820021205118c046102052236c246417092a9e13660800848142052232d1094092a024a0272caff423f9257611fa19ec8cf74338833980d240d2a04dd84e482cf0744824122a3d170c84de0b10813d913d4845244a581338136c091a05d722ae9180c29da151e8b864324a1510150e06584229030182ac227ae29aa23fa12fc137a08ac8494119704014324a10a82afa543e0a820a872c110511428922928503c167878d416783cc4291854742499140e0469143f0a07431e0669844d840a844d88ae82002170912cc57ca0b8484d844d72176825f4232c47f420e820a42a3909f83c3e151c84fc1d97040a425d09ae820021709096409ae1d970b86471da38f90d9206cc037c83878adc45768200e0c364715a1c591c5c86c906cb01b300d9006fc06ff037d8ae8438ed1c7c8e3f436481b301b3606f9037f0365c1bf60aeb29ff089b29d70b864324a17f81f7c858009a0a56d430c41b2437f41bb11b2c1c7a0c1c0c1b032c22eb927fa38fa170c8e2b471721b240d980e1b06fb02eb90adc15d229b615e21c5686c90d9106cc0e090a8f430701510185e8aba4717a366c6f7c2bac2bd41005151e86494215010a02a1e84f44307013790a74196208028b86420f02b5808288bae460d950f8215010a027a42d6c5bfc21ac20a45634816419c919ce8ce6033a01aa41a9e0aea15ef06494603830bd0c1c4df216bc127a0d920e1b25d104de13d50a87124d06f943648386c1c76100725d10a8e429915488376237691b2c06cc038f0389cabb4365839142f5d18ee1962185e89e6139f0c2f4303065883070c2f8547a19251c36870e470f21b241b2c06cc037401bb01c7c13e4032c21838a1d413385d742e190d908d97436721b240d980d9e0715838f80e20100727810ddb06f30281851b4113024641b2020a419c4342454a4aa5c50eca9e422bd2872136617b6173a1e2e95362a670400467b254a10ce204bc299f059e1df7059e0fed059e0fb506494647a323918ac418a26ae1002140e287e0f54896f1e4f0f1b44b787998a620f2e83d3225bc78fc1e89293684c81edf0400442f826b9084822ba2a2419260c1c196209bc13d22a28170a19ec8cf74338833980d240d2a2a2b05c247ff8219c115c867c433a01a400d6c04d944d722f1c2f742cec7e3c2cec7cd426ec4e3c1365178e26ba0ccc0ccf165f0d8625af04014214010a84f7423a8a50c1005170c94ff4567815a0159c057105d7210510b080639021485998200a15d10af08ade020e04148a6e841483648e1b8853900783382339d0ce2067406af81a181b0c12d70a6a05c1854722a7822284b5e0800848146afa1ac90ce20ceb033801a1019f4040a424621114457c105115d604490af10af6461b237f91b2c1c5a15bc15d20b8088fa49bc06b1889085c088538e36836486f9833881b0496bc19c0205433e9268e0ceb035905c0830306618252229fc32842a3909f809f71dfd0f1744b78f5b824122a3d1294094f157505c1485586908821869685c32192518ae062a204104824547a52c40b228937024c0aba824122a3d0934093b157506494647a3239211a862a0333038790cb086cc1c7d0837447f24fbc677c1925199e06660b350482458fa4eec58dc2a390b848648430e030e80c3c07a247b7a3d6d1e5c853c051f014c8145e850a469d219c469b41ac82e0c1a1024641205151c86484673a19d00d0c0d8602462194114cc0a7b28d504824547a235912340937024c10ac824121925169e05a916370481434201a2827d4123219f4941d46758335c0d481546151c86704673a19c40ce806a206c3140884cf818e851bc16007bdc30384e7c315c0c080c8f49fd0c2f89700e2e8200a13d910ae27aa09ec8d960dd9045209ed040044b7840bd0d288d2a4338833980ce00d1f02052217c132c26ba151c853204b7826b91a3c8d1f4338833980d300d370281050a82a8a19c4351419c43384151027b419f10ce81a420cc219620d608ce60d8d060e060d09a7871da38f90d9206cc071b038789e3c1838183426aa0ca090ae1abf0a8e4264014f0a0942e19185e8c1a05d72315c15ac2efe0c54060526f50a8e4324233d919f48671067581b040d4812d70328229ec2a8c2a390a64096f04d7234790d208671033a01b041a8e12d70aa30fff0a0183c5917dc1e161ffe0bef02fc8fbf84cf0267c96cc401c61b41b3070f41da918ec3b9a279a1c72086810520d921c1a0b848c170665a15f909e4859427dd0a3f029e055186730681828b01798635c27f813fe3bfa16d612920d2406962779040042180219820544f80547c2a390990053c145d0606029d04e98433811f9225422ba081484c913bd0649470da387920ec86c90366038d81c7c0c8e4647a31bc82ac2f6c9cec1b3071742e19173c06494328830189d5c2e19191c93be191f0c57175d07be459b8f7f869d051a88250c2f8846861a862b818e85d7426e84ef4127046b438ad1c5c86c90366038ec0e38425e0b38059e0fdd059c0eb306d846db21b241b3c0e36039010aa860f8c2f8240a2a390c90937416ff04824248812480b00413a1b3638ea191e8a1f471ba365837842f682e741205151c8648429a029a887541b24723c18b8330c14d02a8c339869541205151c8648452b814b02a8c10010ce0068a06a701aa0081484a445750212c2be412e42e74167816761fa20df28df743648366c1c760e3a21550658462d816b8330c2d7c330c19d0341412e0205414d0111c272e26cc8b5a032e108982e12192117ee05fc15f70d2a205f06f946fba1b241b360e3b071d10978324235380d5006c1057501941182e2bee080086844343219c40ce80cf60673822b910be0432081506484324a16c816d40650432c8196118de19a608028438043504148575a38ad0d921bf219ec867c4338819d00d080682224d108f08030481432422d9c26728671034201b0488ec12050c9086800357035ec08fc88fe4593824ac21a019020902864845ab816b02642048c498221a11198e06710340035ec11fc8b0e0c8104814324212840b6c047e4328242b83404100109028d5f4358a1ac90ce206740675819c00d080682067d011f911fc84a1024621180092849de1ffe0d6b06bd82f7863f4120525d619221b2c1ba608008a8e42052226c08ac88ae44fb888f82b70bae896d0e2e863b83068334c180061b429ac65d42d5c0902864842d6012311a1e8b6a067701b1032842d5c0b5843aa19dc343e0df28df6436481b301c76413e0ce21a0208fc8470081506cc1bed08ae4457a2268111c0446202b06cc0dc90bae4261041485472192119ac0cd70ca10cf6467d219c419d606c10359044842e0c100510ec086e082904824547a19250b72052e052f0246c091c04b0157506494647a431820ac30be0b4243e6080088af4457220b8108e102a08028a8f461b83a181d8c077c03e401f601fd407fa03ff23c5d1f9c8529043b021b80b4210f908290cf60340110d82e121921171e05c80ca10a8e42f60492824ea1296094ba19b09384493094842a3917dc05f8092603c690cd8128843422343d0ce20cee06af835ec0d88497e0800848149370449811fc847e42e0a12841abe86b24246219c419d60460024a019c019f4040a4423845685472149024e08bee02fc0f1a83c2a2fbc3f142a390d0086824683a19c40ce80cee0360819f00d6206c0092fa2a6c153c10f70b830a8e43242495c0f0a87de03f002fbc24a01f8a151c864845f7017e01e348789078b819b00c848641486905c18765a17e076f41001151c85c24523013f0244612254338819c0246886824683219d019d6067c0348822b9115e84d8426ca1090105e48460800848142e1223f908fc91424250819f109188674023001a4009b089660425040a867b01a008a1410010b8486844343219c40ce80cf603400347819ce08ae4457a23f908fc84d8426ca2138106c0966081504004547217091ffe0abb055f82e6c1ccc0734075301d500edc0f7703e803e981f4e0fab47d703ebc0808040602e4812b0223611d548f0017050b8090080783a44bd0d088d0e4687a19c419d60cee033c833d819f60680034a0349c0d88469608029029421c021a88014357d0d6286b24338819d019d606840341033e8201011421e0f040148de017011abe86b14359219c40ce80ceb034201a0819f411420783a3e5d10ec086e089f810510d908d97436481b301c560e3e21cd040147cba46010d088d0e4687a19c419d60cee033c833d819f60680034a0357c1a4e06c402e0a46941e0e88760437040088c6c1205151c86484523013f011fc88ae4457a24ac16d4089f0328226ec0cb80cb705ab8223d09c8896f11970401420a210f10d9086c91b3f04014547a27fc10ec041443642365d0d9206cc0715838f8200e058021a904014547245bc1e0e88760437010510d9c8d9e0388045c50ce20cf603400357c894c33f80d82459e225e05c14358a1ac90ce80ceb0341033e88a14100509028a8e4547a44840b8286b14359219d019d60682067d044fc22840f0744ff821d8082886c846cba1b240d980e2b071f02dac16cc048c48a321250115e89f7078fa160081342a3911f488fe429008e685472291809f8443608028a8e4547a337c200e87da471f214900d9808fe423f2365c22168414427e021d8783c2a39148c04fc0893243dd21301a0a0b829126454d90f78240a23f908fc892b0250848c8240a192116d60b6a024622d6832842a390c908cd6066b82a78153e06504360a1b110ce20cee067b01a001a1e08fe423f21205115c88af449f8125024642f9c17be2eba089c088e09190b6b09190cca0aa30671033a01a100cf806b102e0a43dc2e041b39201a43d2090288ae487708af83642365d0d9206cc071b038f884bc2518092c12320d920e36191d048c43282343d19dc1b12151e864947ff817011abe8671035401ae415ee857c460b0227c1e6e860c44fd81988206c30be12b42a3a186c90870c350cb606638650865b0b5b836c21b24715c38ad1c5c86c903660386c1c76071c210106c846cba1b390d9206cc06cf038d81c7c0710210106c846cba1b390d9206cc06cf038d81c7c0710215505ac05ab812310b6c194216d419420b0030da0ce21b0619d635fe0a8c2aea0ce81ac6170c909e0c9306f943648e3b8547a151416dc255a0c541986170c8c8f46472315c8304323d191c8c6f031c819610c522eba0ce819f2170c86494647a32390c540c5708280658883f8649821b010e820a42e19191e8c8e462b905882a8a14f824643058206a10491e6f04824547a256c12bc249a20be19261c568e2e436481b301c76071c0647a32390c54418a0c928e1b470f21b240d980e2b071b038f8185e8c8f4647218a882ec19251c568e2e436481b301c360e3b038e105786378658831c8bd7831c8bae8647241700ccc1962170c8c8f4647218a4179e2eba191e9054065d865885c32323d191c8bba06370bae8717030d9207e186a16ce19420ce2357e0c082eba151c889f027d022b915f4903719ed067119ed0c07175d0ce619ef0bba0a210b864324a301c0c0a408216b417060b681232186c90350c3506710d5106050cb10b864324a306c0c1c0bae460306588547214c812de139a18362eba151c84f9203d0b8642fa017c05d742e190c928c36430d218100c0c0bae460d06588547214f00990277a0800848147ff83e2c1f5607f2201904004240a3c1c1e1e403208028b8644bf81300801c36783884102909188ce7433a068682fc0f978547a192519b60cde0cb10bae420a21c411b3c1b3a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18183 22278 == neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18183 22278 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = true) (b102 : f 102 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 72, 76, 79, 97, 137, 205, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103
