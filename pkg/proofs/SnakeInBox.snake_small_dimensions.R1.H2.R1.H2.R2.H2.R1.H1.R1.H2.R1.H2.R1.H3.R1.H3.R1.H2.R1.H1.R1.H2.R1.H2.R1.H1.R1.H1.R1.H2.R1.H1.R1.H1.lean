import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 81000834017453136196747268) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 117108257235077))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 31337759301653) (.fork (leaf 48929945346069) (leaf 31337759301641))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397517) (leaf 86322065875085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 61027123585063)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 64324987412501)))))) (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))) (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 65425170161715)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681115943860034904130)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 59928551661581)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250453817950360633488) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007206611) (leaf 134705007206597)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65427317907539) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 122609976631495) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 142057860602721072089546950)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 48933972287513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 61030211084387) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202601)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 112434676557187077582389300)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971))) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4358455) (.fork (leaf 4227389) (leaf 4243773)))))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309327) (leaf 4342095)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4342103) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4227433) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473225) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4407703)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4489681)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4489711) (.fork (leaf 4407799) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))))) (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5306c982e4c10fa1f63049c834ac165617f304058a8a43bb621f09194c794c17e60c0b0bf98282c19b62a2905ed8e7c2425317f305f94f8a642121e089714cc024121136298b94859924c530d81063885e2254530b1d0bff8296c19b617c31a14c76f41b25242984e98336c505317f30aed4c0a63ca60a5b0f2d85fcc141615db0b6d8274c3ec60d9291e4c2ca41a713dc986c0859c46b9317310bc4497263ca617ff05f98302c2fe60a0b052d8336c17b617c31564c364c3f6609d29164c794c2ffe3d490bf98352c2bb6300904e9824242c96094b05058342c3cb609db0be187ecc1b253d498f2985ffc18960a5b066d824242f860d93180487ecc1196264984e98342c3fb52a4984058776a6493080b0fd585b12789308a50bff878942e8627889c24cd80419c617989824c2c743ca62a710bff4be262b461da304d849e26163a17ff069c834ac165617f304058296c19b61e9b0be18c626172621898fee859727d130b1d0f2987f742d4609d31544c22942ffe1e250ba185f0c1a722489852d8e2262fe60d2a9444c5fcc14b620898bff87d0c6c112f09858e8794c2ffe0d4b0ba58232c2fe60a0b06858296c19b6099b0fed899c262130b291330484262ffe3ef106a1898226c1315f50611498263ca617ff06258592c129617f305058342c2bb61e5b04ed897c260131f090452831a43f5217889bf8c794c2ffe0d4b046585fcc1a160a5b066d87f6c4be317c31cf8c364c17261f6310f8c34cc13a53ef1858e8312c70620b1d04a58b1c41a161fdd04ed82e4a59e31f0904528794c2ffe16c90f64859943c4a09d30b518f9424ee308010bb085b841b013371858e8794c2ffe0bf306058242c2fe60a0b06858296c19b60bdb0ecd899c61726165d1538c7f742d4622718be18f1c62e8609d29638c2c743ca617ff06258592c129617f305058342c2d3615db0f2d8276c2cba17c305c985d0c6b6316a304e9496c61416099a9cd8c59942c960a0b0f35486c610021e610fb0836026d6308a50bff859a43fea09e1048485cd459631e4b0f0585baa49632dd10f2d4e2c62cba15a305c94c2c6114a0cb90bff4fcc61ab615d11b98c342c1b1527318b8e827642cfa08d89998c20041816082b1d30836026a6317ad05e4494c62ffe1ff504f08d7445da217349f18c7fd46c612e318b4d859726c6327211b508f68454630a8b06c585fcc1a16169b0aed8356c53c138318b2e8a0c62fe6169a9818c5f0c406320d10b6d4ff463d460b9297e8c20041816164b06c0825c43c1133d19f688342247a30c6d1ee8c56d41ae92dd185058592a6ba308a50bff859a413c21ff50ae8487462ba23ed19b688592a5da30aeb1b68c282c3d1526d1996882b6a75a317f3066d4ab462fe609aa9968c202c3c3522d1852182eca79a308bb0bbd8232269a30b351268c796c14160aea9468c597417060a229068c282c3cb53f5184448329412a6177b0bc387c9c1ace3a510464824743b520bed0ef2876cc3c653151845d85e1c3bc93e5186c182aca5ca30d2b13304d94616e61e329328c2fb43c653a518f938359c44020d1c9128c22ec110d3c518fbc85c1c110e0d3b045d8301c1a0e0bd90bec4fe46117617fa97c8c20043e1208a506c085e24114208690ae84f6463e1209c90ae482aca4b2308a5041287c142bf131918f098314c1802171d04338599c1a760abb049d8229c3ff609dd1460831643db228918af087f8416812091840087c24162217110f6849c46114a1e530bff8f6044f420a229e88c7c243ca609d30aed87f6c2fe60d0b042d8232c3f06361185c885e224c23080b0595878e25423099b050582f6a44232a61067d4f046194a15e511008287470230967069d82c9a6023173b05e348046163a1e530bff82fcc5bc236a09df0c2c743ca617ff06a589c845bc317f30b8187c0c5a0139e18f12878e253c33d8119304c7862e4a0ba890f0c200458021f089770c2294163a1e530bff82a2c1b1617f30685828ac1a56169b0aed8356c7b023e611cb08317415a6236104d28d30256c3080106b089a0246c315d906a885ffc3e860d3892b0c7e0c144539618bff87d0c70c131618412822143df13e618400832043eae32609330c57641a713a61854c85d6254c3173b0b934c986163a1e531c3087c0c77423b8104e94e186114a0b1d0f2985ffc3f860c230b8189e8619e609d29dd0c2c743ca617ff0f818a8827b4308010f848229441420d810528835842ba23ac1053485e226d4308a5058e8794c2ffe0bf306058242c2fe60a0b06858296c17b61d9b1f10482863e120ce111608dc86758217889390c2294163a1e530bff8352c2e9608cb0bf98282c1a160a5b04cd87f6c7c433d8104e9833cc77020c231510c350c2cb9322185ec820e244430d510ae84f08611120ca504b482da41191382185bd85dec1a7608bb043382a9c6f8328c10b2949f063e121789045282c743ca617ff0b0f87d4c2cba0d430fe18308c14ca1dd106c887e0a6d831f0913208794a758308a50434879442ba122c18452829a413221dd09a60c7d0c184524c191008247271831e6304ee4a3062e3a16030401827727e8308010f8482294163a1e530bff8e9041b020a5106b08574410d20a6905328288c18460b0306a1859744c8316d30bc44e90610021f09045282c742ffe0b110b888255c3eae09d10b2e829941a860c2297c0c7c243ca60d8904e94ee06114a17ff06798360c14453d81845285ffc11e6174306114e6062ffe1f4306a882bd243030a5b1f40c5fcc17d52e818670832542e692681867083602750317f3048d4aa062bb21e389940c34ec16f522818b2e8f2061b022c818ecd8342c1215248186b38880451031fbb0bbd87c9c2fa20bd10444824741a3a15a905148232246030beb0bf9857aa5a030a5b0fe14d406114a0cc50b8285992520308a50bff87ce42c713e018452878946c0317ff0ba182ce27403085905a04a80611921f5105a048806194a340104a94b00650020d809a00c7bcc2be61e329c00c7c2450030c0b050585d2c2f11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e530bff88ad4776a0aa5063c89ed440eb17f306958576c78e21e3893dac5eac2d893bb584528794c2ffe31b504e9878942e8616650f1c8e22414d531b58f84822942bb61fdb0bf98342c14d608cb138a4cad62c4a1788915ac794c3d46173304d189254136138b5840087c24163a1e5313428c8d4150217110f888255c1512165d10848f1242d36099b068485fcc14160b8b066d82f6c172609d30f518a8d6134609b0991ac5ffc686a2bd50ffa8bc12686b0801058e8794c2ffe0d8105f98cdc42fe617030f818296c2f852bd5840087c24114a0b1d0f2985ffc3ffe0be5040a83054192e08b7067787e7c18be165f0f2f85d7c153e3b251eb282a8c4b2a3055172285fcc3b960a2b06958576c13a61e250ba18f1542cca16c9046288e641a1215d906c98292c3c961e3906718202c3c1617990ae5830ac2c321f589e2ac59ac3cd6080b050585d6c2c962644982ac794c1a661ea30acf82cb47b2a17ff05988f61413ea1e9e9ecac5ffc5b2b0d091f3c8592a4b2b1f0904528794c562a1ea30b998268c492a09b106848312c2c9617f305058352c3cd62714924ac7c24114a0b8b0bc585fcc10160d4b0b3589c562f1216250b324ac563e121e531b0a8274c2bb61fdb0bf98342c18960cdb0465824245b8a0d929b0ac22942ffe1e250ba18879447320d0906c98312c1496164b0f258338c2fe6080b05058782c3b960a2b069587eac3cd60c2b0b32857643c7217990fac821e42d8921e584528eb942fe617ab05358831275cb1f0906a5828ac1a5617890f84822945eca16650f358282c2c96310904844bd963e120c790aec834e41652090919248292a7acb1f0904528794c2ffe0b93066d82b6c2db609db11cc85fcc10160a0b068582cc43f160d4b0515834ac2bb6178b0f0d830ec3cd6094b0484886942f1216250594859946b4a09d30ba1899826b4b08a50f29832cc198a088d04d8486963e1208a50f2985ffc191208b10b6487b242b3e1665059687894104a09d305b882acc189a17830f4f82e5418da2fd89d92c22943ca617ff1e1282e4c19b616db0bf98282c2bb61e8b0f358796c14460c231ec08274c11661665051c85742784b1f090f2982a8c648a3f451ce285fcc18960a5b066d824247b020d9304e987f6c1a1608cb16e2c5e2414e225c58b388c2e2738b1f0904528794c1a9615db0bc48274c2c4a3d810b2d8796c12b6080b05058782c3f56164b04b583424418b26a90b324fd163e1208a50f298b9142fe615db04e9878947b021e5b04ad8282c3c16164b04b5834242d9216649722c312c16b626458684822c43e6208629922c794c2ffe1ea30599834cc2b3e0a2305968596c3cb6080b0505877ac2c960875068487a7c16623d8585ca831b455b135858f848796c1ab60a0b06858592c1b160d090564877424d0b1ef517028f214650b0801100883602790b0801058e85ffc3fca08150fa18354418462181067a4bc16163a1e530b9a8a56411d60aeb0b7585c0c2fe60a0b0f058576c3cb61edb1ec0887c417252e05840082a0456312605858e87c74113a0c9d054e85a7453323ef119b8824241a1222f9040087c241a0209710f38899e42d922ef905c98336c15b616db0bf98202c141615db061d879ac59e12ef9858e85a8c3fba2cd91db48c2e41b2522f9840087c241b0217110f8882a2478922b790ed18568c7d1209b10aed85fcc17152b798f2985ffc17260cdb0b6d85fcc141615db0f2d8274c1b0636789f3cc282c3cb636798fa185f0a4cf308010680831c44ab13279845d85dec78413c79849d87cec1a7608bb05938359c4981307985c98f12448513fb98f8482294163a17ff139c890e42d46163d1f7888b2459b20d0906c985cc44ab216250594829c42ce230b90ba185f0c14b61e5b0bf98282c3b960d2b041587d64709130b98f298274c2fc61ddb04058236a4e7308a5058e85ffc3fba0d8305c982b6c2db609db04058282c1a161fab0f358252c1a121731065885b14647316650b128956278731dd10ef58202c2d152439840082e4c41b209db04e08342c7cb12fd991ec8f08474a208bb04e385f1c53b123d985bd85dec1a7608bb0ee38271c53b30d0d0bc64c7662ffe1f4306a8877d42ba20af51d6ccfa0415152ad9842689ba43b8e32811e104b36619b616db0bf98282c2bb61e5b18244836617261e3d056d8202c173527598f84822943ca61e890b1285d44709209d29aaccdcc41ab525598f848bc242f1129598bff85cd449a20a229f2cc252c1a112e598405877aa6cb317ff0afa8822449a21734992cc5ffc3e861e389e2cc7d0c4f112c5985c58336c5f120b929c2ccc16469522788982cc794c2ffe17431dd08de66542209d293ccc34ac2d363ba1069c4ce662fe60a5a91ccc336c13b617f306858352c12962c9894ccc20043e1216810418830c41b12167705bb8f8a2553317f306a58c022453337f113048b26660120d089a4cc20042b821ec106848fb443ba12099858e85ffc147a083d138cc2e4c7633203105114ac6610021f09064085c443e220b8904ab8824478920a8b06c585fcc1a16169b0aed8356c7cc12a19840087c244a6217350b88833ac15d616eb04058282c3c160c8b0f458792c3ba20d09056482b042f2123e9841282dc412112de998348312a6bd308d504b8834d4129a3a810475487a61a76173b0fa382b1c7ba126e99d288213455d308bb0be34cba63ce23ce89174c5f8c1b253ce984b885f8a59d30801058e833541542165d0484883a62d363f698bf98312a5ed30ab106588218a4ed31f210f1c4eda6114a17ff0f1285d0c2f860a5b04ad85fcc3c160d4b04b58c0242cc93e698f2985ffc1456092b0bf98782c14b617db11384f1a63ca6173305c98576419b617f305154c1a62fe620698515857627f5315b504ba4bea63ca617ff06a58232c2fe60d0b052d8336c3fb617c305c98e6a62e86173304e94c6a62c7216f90bcc4faa614e217889754c30e42eb136a99100877924d530c790b624eaa63e1208a50b1282a942f121ec905594d2a6163a) (ReplayFast.packedGroup 6 0xa0b068582a2c2e96090b1ed04d58e1ada226292b1c2ae419493963855c8333a52c7339906a54c58e2fe60a8a90b1c5c7412a60c130b098998e3c6609dd06b38c98e11760aa69131c5fb42c393c63869d85c1c16f1346395918e94248c709fd0b2e4e18e10060c5905298219c1a760c7b06438a68a4f4709510bc44ee8e7872167495d1c77d42ffd33a38bf98202c2bb6165b1ad1c8a8c144525a3845d8359a734709670f194a68e13e20d0498d1c304c3c6521a386958576c7c0209d29b51c30042e3a09e905f4835e26547171506c048a8e114a1e530bff823cc4f4124a3857685aa271470c7106c04a28e3e72092e9851c22c41a1120a38b9a8b2c41a112f2384b882ac443c127238baa8360276471e190bec4ac8e11760d469991c57b43c65232384a98594c14a61eb31291c25cc3c6539238b6d8364a5247171904ee4c48e3d761ea69091c210c17653e238ef282c943c6536238ad1859724c470d6d0f194e88e3e1208a50534821a42f113c2397e18200258470801058e8794c1a56169b0b2e8ee8419062fc393b4834e26f870b1d0f2985ffc2e061f030be148f0e2b46168c9ee1c30643eb12dc384fa827ba6b87080104848342465d222c298e1c59b4119121c38553827727d8717ff1a688288a6d870c4b068449b0e13b227310f018277265873a81066d48b0e5ed20d809e61c20043e1208a5058e8794c2ffe3bbd0bd487a9418d21fa9123e8aa0c150217110f888255c14020d0110848890c5c861f1d0fee8360c60f12e438f2989e642fe60cdb05c9834cc70b12243858e85ffc5d0627990bf982e2c13961fcb052d8336c545217c306c982e4c2cba30590f518268c3d3609b10b0c8202c3c121f5905e582cac63512e83858e85ffc3e3a3c589d41c300c13b92a83858e8c0241a960b4b0ba587d2c119617f304058282c3c160d0b062587f2c11d60a5b066d8212c17960b2b04cd824ac3fb60d9305c982a8c5c06089d18244b80e10020889065282c743ca609530bff87ffc5cfa170306998274c2f661f631ec08338c11c6165d0f7a85ebc173e17e50ff28325c116e0cef0fcf8317c3cbe175f0f80834d416e20a9f0f04878b4166215d9192c85e6413ea1f590f4f85fa43d0a397d0f198259c2ece0d3b0f5d85c1c164e08fb0fbc82394138a357d848e895f63bda08c89cbec32943cda15c510bece94444a21f78973ecd9e42ffd367d84448329412a60d250592823243c6608fb0f5d85d9a48fb0801058e85ffc15d216e90af38c0243e86261105a54eef610020b1d12de878042e02169d0ece8b1b24b7b0b1d0f2985ffc407a393d1f9e8cf743e060c83044e87a742f86369d052d8796c2fe60a0b0b25824241a1217311ff64fcf610021f090bff85c443e2209570500834044c0a2c6d06a18c0c46951393d840087c24163a1e530bff85c0c67ba0b110b8887c4414020d0113028b1b41a8634a90b6d8282c3d1616d0901ec2004163a17e5048087c04153a159d1c5a4cf76100217ff1084824241a1230dd0b98898146d3a0d43119483604194217211a6e893743ca60cdb05c9834cc5c8934dd9514893762fe60d2b1034824e261bb08a5172e8ad744eba281d103449d7678d23e690aec4ad763ca6215d045985764145617f30bd58336c2d8a0c7905c948576636a3069162e4b9762ffe289d1fce8c6d458ba17f31ff68360c4d392c5d84528794c14d60cdb0b3282e4c3c4a21f09fcec2004163a1e53045989a742fe60b5b066d82e4c18f21fdd04318c1641562369d11948d2a45d3b172106c04da7675da3434934ec7c24163a1e5306a58576c7fda178904e987c7416523c48944ec20043e120b1d150e8bea42f120c710594829c42ce22a89108e85fcc17e63fed06c087c742b823fb8908ec794c19b62a2906c982e4c2e6630b8950ec22943ca631b51db48274c7bda16a31ff68a0762fe60a6b15148c8e27fdb1f0904528352c1a56169b0bc48ee842c4a23c89ef6c229417260cdb056d85b6c2fe6080b05058352c18761e6b1d548599275db0801058e8794c2ffe17010f808f5b42e061f03066985f0c14b61e5b0bf98282c3eb6164b0b6d8242465d20d929eb6c2004163a165d108485a6c3d3609090bf98202c194209710f3885c8419b60b2b046d8f80445d12c6d840082c745a9a17e511d68d0d415d216e905f387fdc1b1e0b8f197a8a7d4615923ad840087c24163a1e53064085c443e22095705448597442123c490b4d8266c1a1217f3050582e2c19b60bdb05c98274c3e1a2a349856c2004114a0b1d0f2987ffc686a0ae90b748775c151e1e8f06c78313c65ea3df50fe287894104a1df713e6888b417260d3304e98a0a45c89222d8f2985ffc19b60adb11cc85fcc101608b10aed82dac13a6178306ca49f36194a17ff12e68288c3cb60a0b0b2585b6c7b1925cd8f298b33447320d0905c98312c149617f304058576c16d609d30f518f03413292ccd8f848329416621ec90f428fd341546340c9fa6c794c17260cdb056d85fcc101615db061d82acc13a52d4d840087c24114a0ca5058e87ffc716a0ae90b748579c17ce1dd70ffb8283c151e1e8f06c782e3c189e32f506448a7d47bea1fc50f12820943bee298d0bf98312c19b63d8d868482e4c16620aa305c289032531b1f090f2985ffc3f1615db04e98b83417260adb04ed88e6410160d0b0598822c43d920c3b04a585c3c156609090bc182dc41a1e0c4d0636894345e0a1e0f04068c4324a1b1ef518868d9643c1d310d859682e545fb13e0d9ffa832925c1b0ca50f2985ffc15460d330f428b0345b293c0d8ffa85ffa581b0b311a06c3294481b16f70f6282ae43c321f791ffac5c1c3e0e0d3b0b9d82dec12ce0b871e108daa27beb08a50b32829ac2fe60d2b192c4a7d63e1208a50f2985ffc154a16c905628342440ea0c4a997ac7c24114a2b7505c98336c13b617f306858352c1a56094b0bc4824242c4a0b290b1c4add63e1208a50f2985ffc44ea0d0906258592c2fe60a0b06a5834ac2bb61e6b0bc4858943c7239a90b32489d6114a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0f0fc8820e2477708a50f2985ffc2cca371b0f1c4e6ee41121e0e94ddc9aec14b617f3069587d0c1aa20938935dcd3042ffd3abb86528aaee3d8a16f6995dc78cc14da161c9e5dc794c3da609570b3b8df0c157e1e5b1f1d8282c19c20895139dc2bac2e693b3b8f2d890ec141608e31c914f4ee3b7a165c969dc200419b616db0f6d85fcc14161e0b126d4f8ee10020a5b0f2d8356c2fe60a0b068582fcc1a960aeb06c58836a48771e53052d8796c2fe60a0b0aed85b6c7fa209d293edc576c17b617f30505823ac181634da96edc7c842ba135db852d8796c2fe60a0b05f982bac69b53edb84a185ffa5db709d31dc08bdaa4db715f50bff4eb6e2d361d9b0bf98342c11d6090b1a6dcad84616524db85f98352c3d1616eb106dc360456c23a23059a822842ba13b5b8452822143dc60d9291adc9cc413b23f9b0fec4d56e11120ca504a98281c1a0e17870f938359c17b21fd90ef2876a42e4a1e1d0ad9878ca58b71ee305a64d16e11d60aeb0bf98282c2bb61e5b13884fe6e127a09dc97cdc5c74116a0a7d0f5a4ee6e3ca2178895cdc5cf42c85339b9b398329247373e310bff4f66e6b3609d896cdc241c6b37173b05fd4966e111209530f9d8f1e4117615ed0bbd8359c74a2262304644aa6e1b260cdb0bf9822ac13561eb904fc4926e3e1208a50f2985ffc73d61e390bc48dc6e2e860ac504e94ec6e3e1208a50f2985ffc188a089f0579859924a37080104b0823841b01311b98498360242370b1d0bff8a82c3eb22ae3061185d64187a17bd0b2e4f06e144a09d2960dc791c1a8e0b47069d822ec157608a704b387c9c2cce3e8a93f5c5ffc1a5609ab0fad878e413f21ef90ba1835c43bc539eb8452829c4184a1ef890f5c7fd4153d3eeb8600822242e3a08c905bd85dec1a7608bb043d85c1c3e760b4104f482fa46d460b7906b187ec25ed709430b2e4ddae10021f09116082b241b021e7106044f5ae10020bf306c0856643ce2394a94b5c2f6c4545316b84878240c6cd53e6b8f5d87a9c5181366b860085c7413d215e9048785b64115a2c6b8efd85fec3ff6386b869d822ec157609670f938e9442cce26ca93d5c2c742ffe1ddd19d5c7d0c104523ab858e856f417312dab85458262c2fe61e0b0aed825ac454616649f55c7fcc10160bca9b55c27242cc926ab858e85ffc17e60c0b048585fcc14160d0b0fe58296c17b61d9b0fac88a8c2cba0c3d051149cae1002169b0ecd85fcc1a160a8b0485877441b220d809c95c2004163a17ff1415877441b220d811315c2fcc1816090b0bf98282c1a160a5b05ed8766c454628d09415c2c742ffe0a8b157185fcc17062e3093e5c36043eb216c10ee84cf2e3e061fc291e5c5c742d763acb0f5d8280c3ffa1ea704ee4c72e1a96178890e5c2c743ca609230591827e24d972323048e4eb2e12761f3b1e3c834ec1176086706b388c8c74a138cb85bd834ec3c8d30cb8400822943ce20a7106c08878417e60c691dc54cd2e17e60c0b0bf98282c1896174b17144e52e115609ab0f5c87be2429708c90af68988a5c971fcb0bac4d92e2b320d809325c242c1b013a4b840087a6c2b361d9b04058782c1a1615ab0b558242c4095304b9b858200240970d810f5c879c43df1378b8b4d8f02c771717f304588db0a671736d1041548e2e12a61e330fb68304c1ac6172d06294a62e3c660c59060988a2a7d17171d045683474123a23231545c7ff4140609dc9145c214c7917096304ee4b22e1802171d04a9827a42bd20be905bc878145e17166318d14dc2e17e62c2306c04ec2e1a96174b0bf98282c3f960c0b1a85c5d6410020b1d0b4c8e9842cba3dc306c04b82e44221e1c9b05c24241a12167117914a82e163a17ff057e8918a78171f090b4d8266c2fe60a0b062585d2c75e5200b840082c742ffe0b61057083604650a090b057e827f45be70d0b0ecd859724be7277116408f94a53e70b1d0f2985ffc2e061f0304114dbce1562089510514ebce2f1230090b388242245e70ab90b7b4f3ce10021f09045282c742fca1fe5060a87c5c2e6e1f6f054f82e7c2cd209e10f1a823ac15d617f305058352c12361e8b0bc4857442ce22e738654825326ce70ab90567499ce11aa0d809d39c20043e1235d10ee88e6cc2fe6161b0f8d8cacc57660d8110f087fcc16520ca904058346c1a992bb384b88235418a20b4d1b608346c4b67080b05a54e6ce3e120d4b048d85e2416520ca906a64dace189626b394188f94a756732b31559c59441b0132b3840087ffc1b221ec10560821b43d1938b38bf7877bc616708010b9a82cd44aa60895046a8f202766708010452859a46c6617f30545823ac6ba21dd10b9a82cd411421ec104a8887826c671f09058e85ffc17e60d4b0b4d8576c2f1222a31ee987a2c1b162ae305058342c15d60d5b0b9a82cd4184633d3841e82ef42cb93dd3840087c246ba21dd1062882ca41b021ec1056085cd459620a089369c229461a617fe9569c5ffc77c220110fe18d5647b4134d39b188934e5ec63e529c69c5f3c3b9e2d529869c2a2c3d160d8b0bf98282c1a163fed0b258356c1212086504114b54e159e174f1d294954e163a1735059a87c543eaa165c9f29c2c742ffe1efd067e8597274a717ff1ff187bf419fa08a50b348278447263853840082c742ffe0ae90b74827dc3e860d51049c8574467273163069548e4e10021f09058e8824c3c5e1f2f060b820dc2e5e165d0b4d8266c3b362be30bf98282c1a160ab1054585d2c12160d810ae88c24e18a217889049c20043e120b1d188985f943fca1f170b9b878d411d60aeb0bf98282c1a961e8b1b904c44e10021f09058e859742d36099b0ecd85fcc14160d0b05458312c2e96090b10488f68410620c3105044ff8e2dee1fe70beb8233c6c620d4e95f1c7c242d36099b0ecd85fcc14160d0b062585d2c12161789180489dc42ce20a089371c5ffc3e860a2e9571c5ffc15160d8b0bf98342c2bb60d5b1ad14e38e1802171d04f4857a411b13f6384a8857425ec7169b04cd8766c2fe6) (ReplayFast.packedGroup 6 0x2ce90b2e82cd43c860aeb04e9824944ff537cf8400894c42e4236b095e7c2c747d9e1735059a820f4177a2ce915a78e4ac2fe60d6b06ca4fb3e11d60aeb0b7585fcc14161e0b05f98d8cc3d161e4b1bb587742499f1f09044582a2c189608eb0ee8834242e6a0ac90fda85e42569f0801058e82fcc2d360d810b2e879c4107a36b094a7cd2642e6a08eb057585fcc141636331d27c7a2c45812a4f858e8794c2ffe2d3b1f1d82e4c14460c23069987f746eed204f8b42822927f1f17ff066d85b6c2fe60a0b0b4d8576c3cb6368e9ec7c2c742ffe15db05ed85fcc14160a5b04cd8a3427d1f165d0f218308a6d1f0c231347c2c743ca617ff05a18bb6a451f171d1a478254a591f0c5904ee4d23e2e461f2306294e23e7e1e09d29447ca30413b1308f8fc283292411f08bb05334fc3e2f060a229787c310c13b9370f849d82dec54013b0f852c82d02561f0ca50f6285b3a461f377706114f43e114a0b1d0f2985ffc3c4609230eff8264c15e63b189707c282c3c55360f845d85fec71c53a0f8bf98282c2d361e5b1e07c288c18460b8317b54903e165a08ad0adf4a03e3d7e0b2d0fef4803e1ae20bf89ffbc567c165a0a9e9bfbc2c7473ee17fe9dfbc2afc165a0bde99fbcc7dc13bd23f78671829c43d2616090fdc857e273ef16fd047e8597263ef3dd7059687cfa7def08010f8485c443e220d389d7bc59c447cd2af7840088e641212202706588e28a69ef0b950636825d271ef0b27068e4a3de194a17c510ab483de2fe615db17bbc2d0c13a53777858e8794c52ee09d30aed82f6c2fe60a0b066d8266c7a760d9294bbc2c743ca617ff0f2187ecc2cba29b706c94e9de114a1e530bff834ac2bb609d30ba1878941a7138778f848229460121665041285894137217890f98829e2576f1e530b4d8576c506d3db78600827643db20c211d004e6de43461e5294dbceb442d3531b78f848794c2c8a09b8975bc7c24114a0d291b144eade163a094b13048342c3b7a09db06c94d2de163a1e530bff8312c2c96094b0bf98282c1a16169b0f2d8276c406e0d92919bc20043e1208310618858224a6f082b0fac4e4de123a0d1d0ef68852a426f0b1d0f2985a6c2bb634d6931bc200419b609db0bf98342c3b96094b05cc82c8419420908941bc935c13a5303790eb82002406f1fb30fb1886242f8537d7858e8794c2ffe0d330b518f4ec2f853dd78516878b43dbd35d784a98259c15ce378694ebc966c3bda3c7890ebc5cc417921f4106844db5e163a1e530ba58232c14160d0b04cd87f6c69af35b10b2e4935e163a0b9306c98768c3ec6165c9fabc2004194a0b1d047482ba42dd21ee90af38275c141e0d8f140b83324170a24571f2b4855e1ada0bb29f2bc22942ffe1db911c38f15c13ee22fb18048eed278af34571933827da68af17f313da4915e3e1208a506528794c126609c51acb82a942e660b93066d85fcc1a961789153d827da6b2f1f0904528ae1c5a2e1df7138b8925c2fe60d4b180485e24792e16650b12827da792f1e6b050585b6c712d2497866d8e25e172616f7055187a8c3c321f790bd885c3a4e2f0ca504a985c1c7c1a0d3b05928e68a5a2f2c170bf98336c7ece0b931dad87bd42dee0aa30f518223c3c32170f0b36828b42f62217c960bc7c241a9609ab1cf585e22502f08a50bff88e1c67cd3fe79448830025fcf0ca504a985e1c1ace3d870ef24cf9e7bce2de691f3c23142f113de785c2832925bcf09f71e618598444ce39670f7a8fd44117616f70f0c8ab9a4dcf1e330b928779255cf3ac71e134cb9e3ca617ff06a58232c2fe60d0b052d8336c3fb62ac906114fd9e3ca631870bff4dd9e3ca617ff045985ccc4e3133678f848b914121217891cf5897124acf096b0b324e59e194a09f7155d832942ffe35270fa18779418461fc517d34c99e7a4e1e529133cab1c484e09f71e618b61c6012222706878eaec6f4e16f697d3c92243c7137a78f8482224114a0ca50bff8d49c3bca1fc514538232412520d250bc4877dc454e0ac50bc1859941446096b0f058256a454f21071d838223c2fe61e2d052d8e6ea514f0b7b0bbd87dec1a7608bb055d877ec3c0e0aa70b0382f64644d3d2786958576c61f5352786c382e1c2f0e0d3b0b9d822ec180e08a7048385fec17b216f71913ce91c2e39222784068f09e13c21e0e9613c576c684f339906114909e4b8e38278f0782784604f3cc304fb4809e3e120cdb11cc85fcc3e6231ca9de3c5fcc10160a6b0635824942cc92dc78bf98d71e151615d092e3c2224194a16f70f6287864758e08bb0bbd8d56c11913ac793a385c72558f08890f7a8ad1c119216f7065285c742ffe1ff50f0787b143c32355b045d89d1e2ff60aa713614ad1e194a171d05bd85dec3ef60d3b045d82aec3bf61e0705538581c17b216f70f628e91e3c32235a9523c794c1a9608cb0bf98342c19b61fdb05c98364c3d4627869023c59941b260c7304924de1e2ee61e3293c3c238c13a53b8784058292a570f08a50bff88e1e3e7209f69ec3c2f143c652d878f2985ffc1a9622fb0bf98c61e14b60cdb0511834cc1725368786008304417c20b409543c8bcc19493287852d8288a450f0d6713118e942590f1f09065287f143cca377b113d85e22410f16290ef24fc1e14460b9306c987ecc43e13b078f29826ac2bb609f906718274a5a0f088906528254c2c5217c51883ccc8c2c39210784528794c3dc63b5b066d85fcc135615db1e0d827e2780f15b105a04b01e3bca15c50f194901e67f608a50f2985ffc1726243b0b6d8288c4ff70a0b0459879ac2cc933fb8f84822942ffe16a5045482e4c48760adb0b6d8288c10160a0b0bc18322c3d16179104e84cbee62c208a4917dc794c169608cb04058342c16561fdb187dc274c41f708a50bff85d0c73c1377b84528794c2ffe1e510434858e41a560b2b0bf98202c11160a8b052d8776c13a20a231ec08274c2f061790953dc34ac2ea22900913dc794c2ffe0d4b046585fcc1a160a5b0fed8288c7b02098304e985e0c2dee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76a1858e91884d602251b04cc87d641032165ca550c35cc3c6572a18f2985ffc13a6305916135f286790a1e2eae50ce88c13a16ca184b39a2041a760af10b3d82c2289430b1d0f298788c12461692a450c2004163a1e530bff87f94102a1f6f0b2f82d7c5eee1f74ab90c229c154e1ea7069d822ec3d76167b0bbd85aecdb016321a09093884ac42492111cd978829a4317bd0f395d4863b820b0b0b8585fcc10160d4b0b459008292430b9704e687e5aa2430b1d131585ffa82431ebf04e687efabc431f2f04e685cba9c431def04e685fbaac4317bf04e682afa8c430801128d836043fd21f58a510c5ffc1586160ca910c598c3ef16221849d85aec1a761ebb0efd8219cbb8174218f84822943ca617ff06a58576c1476178904e9830942dda216ea010ce88c3ba17fc18600832ec3ff60b41052c87b62af830b1d0bce8f2ec17bd7bc1845d96f062ff60aa72ae052f063bca73c186c385e1c1a7608bb04539d702bb831ea727605b7063ca665c10bff5d7062ff655c1853393b02cb830c0b1cf789fbaf3830abb0ffd87b62d383167b04bd835ec1a760abb0f5d8229c3ff61e672760c5c74518238df052987b641afa09dcad60c318c14061652a560c5c7412a617ff0561820e42fb215b315cd5b3065c3e0a22a660c22242e3a17ff0561835b414526f4115cd85f62918308a50bff943063e7215aeb060c5ffc14460a75172c8596ade83088905148c882ee8308a5066d85b6c2fe60a0b06a5879ac74461664b9a0c7e54168153418f9c832bac683176d042650d063ca63e6f0bff575063c063a82b6a0c254c3e4e0d67132885872ca8332ef19ff51506118635d6bca0c2224194a17870f93877943b52161cb0a0c329412a6178706b389b9adc831eed0f39539063bda0acd04c685872cc830ca50f0c87b1416f15a418bc4830946a014a418f628573ae48308bb0bc38359c7c45424184a98574c6ac55c418f62878641af14c418f8c82d02e88309530bbd85e1c1ace1e330444832943ee20b250464820a43bc940418600822243f4217710464830a410524b81045d85fec154e6b81946087b6297030ca504a985e1c3e4e0d670ef28d9442c396d818b849c6041611758184018294aab03171d049d85aec1a761ebb043387a9c68fd718186008222415e24700a0c0c2dcc2fd97e8184448329412a617090584876c42b6208c90f54826a43bca161d0ed987db2a503171d049d85aec1a761ebb043387a9c55160a52aa40c299c44fe1ffd05295e206114a0825059c5a2061802088904b38359c2ece0d3b045d87aec2cf61f3b047d85c241612470185a0823c42b6208c8b580c946c2eb14b018f8482294198a35010bd1833e4184a0a790f5885e22ea0308010f8487ffc10620c310b18826242bae1fb7063b879dc2eee23df055b9d8047bce5400bb00c22942ffe08ad0f1682cb419ee0bb70adb85a1467fe32ef11ff8ecec1b260a23056d8cb4453bd540186528b7fc3be60cf7045285a147f1e0d9311ff8cffc756e32ef0b7187d8c7ece17f30fad899fa67ff325f0f2948ffe15c608e31e8f4b7fe163a17ff103f8308c14b61e5b0bf98282c14560d2b048d85a6c2c96165d055e8cdfc49fe2b7f05db493fe114a327f045285c742d0a1f05067b828dc3c262d7e9dbfcd37c11492b7f856a82d3266ff0b1d043e8d97c50fd2d7f84818294c10ce1667069d82aec114e1ffb04ee85c64511d267f845282f8c2d0a327f8b3488cda44ff171d05538299c68ff09dd0529834f418a5287f8aec8a97a60ff0d3b0453481fe163a1e530bff8c2fc3b7a1fb30b2e85a6c133617f305058586c14b60bdb05118274c1306178314ef87adc2b6e080d063682e541a3a0b270b93834ec2e761f4705638fea2617f17ff1bef8288c467e0b1d0bff8bdac3ca625ef0bff48cfe163a171d0f2985ffc2f060d330f5b820347db6165d0b4d85fcc2c360cdb14ef82a4c2b6e0cf7063682e5458363a510f5a8be6c11760a0310e14bf7e2cd209d09befc2c742ffe0a5b0bf985a6c5ed523df858e8c57c2cba169b0bf98312c7ebd29df8f2987ccc1a660a8c9f6fc2d0c463d2edf8b8e85fec154e0a671c6f8a30413ba3cdf8b098294a59bf15f9051b4d37e2ff216a50efc4e37e2e3a288f1460822f42ca53f5f8452827842cd20a0893afc784c1ac60c5318c88599c2c061719055d8a57a4abf08a50f8287be252bf1ffb04ec4c57e7db631ef05aa827841669365f845285a943d4a2336952fc78e4106d325f9e8f8354c563d3c5f858e8794c773e3d1f06a98ac7c41323f8f05c987f7413c2295893cfc29b417653b9f858e8794c2ffe1f1d19778e27c2f060d330f9982e4c15b616db0f6d8202c14161e0b05b58786c3cb616eb05468308c1b2a0bbd0b1a4e27e163a17ff05118796c141616db06c987ef413c23ec2958fc2c7479de17fe918fc5e0c13a53d1f95b7893ba5a3f0bdb04e94d47e10023a231f1d87b043ba1311f8f29834cc3e661e8c970fc99bc1845361f8bff82fcc181617f305058296c52d60a22960fc2f6c3b36268e920fc23ac15d631ef0bf98282c2d3615db0f2d89a3a4fdf17ff05f988fbc181533ef864a89c8a47df17f305058296c17b62aee92f7c266c73df0a0b05ed8bdda63df17ff047582bac2fe60a0b0aed8796c55df22a306114cbbe2ffe302911874f3be2cba37771a1385a6a49df0b1d0f298274c7ece17f30b4d884dc2cba0b9310188ee0256df0b1d0bff8576c17b617f305058296c19b6099b18c48288a42df0b430f394f9be12860b431ec78274a4cdf0b1d0b9a8cf4c1669326f8b2e8790c13a53c6f95278338460de17f306a58e88c4f5d306f8bff823ac14b63f67174088c3a4f5f0b1d0f2985ffc2d363aaf0b9a82bac2dd60a0b0f058796c3db60c2306c982e4c3f661dbd109b4eabe10020b1d0bff882643d82165d0ee887a2c1b160a0b068582bac1ab60b3505de8308a4e5f08010f8482294163a1e530bff859a413c2294f1f1d8288c18462bcf126785fcc17e6086b0b4d8576c6c660d8106448df3c107a) (ReplayFast.packedGroup 6 0x27713c04c20042e6a33ef059a52026155a69c0b804c2004163a1735059a82c542e2a71f0b7f8c5ffc6c3e17830f2985ffc1816512113f78282c3c862d1eb9f8c5cb451826070b1f8c2c743ca617ff047582bac63de17f3050585a6c2bb61e5b051182e0c2f06326eb8f8c5d5483e151f1857a987c63dda09d2a0f8c2d5445017ef18f2985ffc17d615db04e987bb416860af4a378c2eb418e97af1b6a082322b5e308010f84822942ffe0c81054082c442e220b893e989d3c299e328c138385d3c6114a4771053288a8c2bb617f305458274291e30ab90ff35c3c62ffe09ab0ad585fcc10160a5b0f4d8776c6d1d777197ef82292aee30a0b0f2d9e9c28ee308a50bff859a4eae209d0a5b8c5c74b5221e03065e87ad286e375710bff5f5c611763f510fc491ac4bc61757185458362c2fe60d0b0b4d8576c1ab6368ea4b8c5e0c9ba209d2a8b8c5ffc15161e8b06c58ab8c2fe60a0b068585a6c15d60d5b170f5e9c6a2c217fead38c5fcc2bb622a2a538d5784583670111440589c615161e8b06c585fcc14160d0b0b4d820ac1ab6211aa238da444123978718bc283292b0e3082b1ee18ccc290e35e3104645c1c614a65071bfd88594ac0e30a532038d9ec42ca57fb18b8e8254c10260a133a705dec63e7636872de059ec62e3a09530f318298cd76309dd0ff1878cae763161d0ef6857b411921e3316838298c45a14db18b8e82a9c14ce0a530b298284c718159b184b89c382d36316b10f5c526c675963fe73358546c63e1208a50b4d8266c2fe60a0b053585d2c60122714b358def04490146b184448329458365011045d85e1c1a4e1f271d28824742c5215ed3230532c61ace4ea0ba58c8c7c104554b184338599c1a760abb045392cc2d1631f390697522c610161ff2b858c7c241a9616cb0bc4829c42d515f3186528254ce7821de50be2878cc12ce503106b356cc610e25310b598ce0441a394b318ffd9ccc651825531144790cc6fec21ed8be98c7ce4182d5d318ecd8f02c1a167531848589dc2aa630ca504a98219c1a76168704b3878cc2f8a7c50a898c5a341a123b870f0d5f8c643d617feaf18c8a1c12a56e3185dc87ae29c631f390afb5d8c614c60a6d05c6598c610ce1e67069d87aec12760b7b06bd9b602a46316bb18918277284631e7105cc5f0c62cc61652ae18c2aec3ff56c318fff832ba986309a90bf65d0c62ffe0d4b2b6885fcc17063286ac18c32941572082ea418c2dec2ef65031869d822ecfba14031840087c24163a17ff0ff2820542e6e0b4306118296c2fe60d4b05f585e243dda1f74b1e8c338c13c60c7ebee8c77ec10ce0aa72760537462ffe0d8b14158342c3c860d5b06115674610026b01128d8b76c3f3151d18b76879442d5141d1840082c7415d216e9193353b46d38264d1058455b46163a17ff06a585d2c2fe60a0b052d8266c7d1d52d18b3483022c5a3088904a985dec3e4e0d6704648988c2c3954d1869d8219ac9a308890fb88f3445dbd58d1845285ffcd0c20ca50b8e9b144a6a209e511009d40412ce0d670aee834ec11761dfb0553827744e621e190beb54d4686a276513a8050d46163a17ff0f8e857743cb22ba33a289b14484a20ab7040687adc17060a23052d8796c2fe60a0b0ee5834ac2c965650bb28df6441949565184528d97c2cd223370f8285e64106e72518bff87d0c1aa20b38a128c2784b6217c518f9287792b8a3164b29885b146e62208a4a628c76d42c197451845285c742ffe44912cc8822ec2ff60aa7053396a4413ba0ab729c882bcc134a08651151833dc3bb628c105298202c2ec616130ad58b37aa7234d91065297644fb230ab90beb576469d823c5f067b53646114a16850f82833dc146e28c11e6f566462ffe177b0f938359cc2223a51048e856dc2b5a69110f5b82e0c152a0c8d0b0d8ce8c3c355a91860085c743e7617fb06a382a9c13ba2f9b060185ad42baa0b7d05a0858842db144918600822942ffe16612d8882adc142217e105a087cec479608bb067b9844415e61685104c9a0442b6d5b11845294c44fa227311843292842a62308a5050487e943c117d118bff8312c2c961e4b0bf98282c3c16169b0f2d85bacd9816911844492f8412a571118aea82d02a2236ee10b2958446111209530bbd87c9c1ace3a51048e829b42cda53e0a308c7b5413aa09dd052a82d02942308a5053288a8c2bb63f69119b5f04611121e4706a3834ec11760b7b0f938e944f023091d04b6895f2d02315a331f082e4ae02308bb2808c2a9c14ce69e0a008c2774ffc3088904a98229c154e0d3b045d82c9c2ef60d671d288247497c3096d0f3694f864ca208c8b1f0c9b44478543e18f2987b4c12ae16771be18a58c601155e1860088f2c3bc2081105a0567866146360ab4f0c5c74ddc254810b2985ad43d6a097d0f9e82772ddc32a8b0b8e53b86163a0d9305c982b8c6c4546e1840082d8415c20d80b570c20043b36378b068582d8415c2264abe70c5c7412a6161306099d38613ba0c630f19593863e1216ef055b85a5c2f1168e1841685f343e7d70e1855883602a1c308a50b34886c412117f61860085c7418b20859262082772aec3171d058c85c64d3417b61868596d86121621b0b5b0c2294150a08a5058e85ffc3bfa0afd04fe833dc113e09ff0f2785b5c2b7e0c7f0b3487b842cba1dcd1bc55458614460c230bc190d02fcc30801058e8794c2ffe17e50ff287dbc2cbe0a9f0b1a8c7bc11d60aeb0b7585fcc14161e0b0aed8796c3db63f06ba30c7ce43c5d54618f9c828bac8c355a10ef25118611820d80bc30c238c6f3158618bc199502d0c31f39041b521862ffe44a10b6d8282c3cb67fa1861187d0c3d5d6fa184009ac044a361e9913e559e8612aa0b4ca3d0c5ffc2fea173eadd0c573476756ba1840082c743fca0c1505cf85ebc2b9a1ee31dad8cb0c169975a18bc182acaab43418104a959686114a17ff066f82bccf94169a1bfe08277293430c01256087f6418420850a0d0c5c74127a173d04ec5ba8656c23f62a750c598c3c65)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa63147b5d7663fca08152f2c5976612761f3b0b5d956041a7608bb0f5d8219c1ace1ea728385fb6618da6b3139f85bb6618da0b9505c65db66194a095304f985bcc3c657ad990478294ab5b31fcd0ee68277a95b30c7f14eb93962a5b32e9d060458b669cb242d98f9d8f1e41176177b06b39a44474a154d98f84822943ca617ff26f49ad6480620b4306118296c12b60d5b0bf98782c1a160beb04b58362c3eea1dd10b398daaad6b31e530bff8274c2bb617f305458296c3ba23d110511535662f821fb0baacc5c749cb25d413cac515662f4609d2bcacc30042e3a1eb50b5a85e543f2a6159b8888277282b3159f06b89ae82bcb35be921f48e88a9cb3781906005d9661a9632e70bf98fd9a8cb308a50b42830b454316a598f848572415920c8ca92cd32643d3d6259844485decf5e17c598452859a4b7d16c59bff09766411760a6705298594cd73260590fe682f342b3e4db105cf581663e121e35057585bac14161e0b0f458792c3ba20d09056490e6479e56b99845285c743e0a17af31ccc584c791543998b8e9f66614263c8aaeccc5dec3e4e0d6722388e942ab3370e906a88b71c17d579998aec824e2b3331e530bff82fac2fd617f304058296c3bb66318af4cc22243ffe08ed04f685874125231c2a34cc22942ffe16850afe9f982953308b105d683232a53309530f938359c65757c99845d972661a8e6c99a5b88eb1a99335be93e8c950642faa689911519f7a43bb568998bff878bc1aa21f43387482fac2fd60c1b0bf98202c1a16179b052d858ac3e560c230aec824e41ab217fca98cc7f8c13b9631986118fb7c14457d19845285ffc15e61e5939f485fcc15160a5b388c90fa43e1261190bc45c466172263e904e8584663c5e08a50f2985ffc3e8670e90b128208c2fd61feb040d8306c2f06080b05058782c1a161ddb0be5878ec3e5609d313ac9b902a83309e1054f59066172246f0a20cc23b4914178198bf082844168168198bf985e6a90331e530bff82a2c3d160d8b0bf98282c1a1615db0fcd8356c13a617fd1f875efa63ca25848adf4d4fa4151617f339f4c2facdbd153e98ae898fa61aa21e2ea1f4c2d2cfbd3080b0bf59b7a6e1d21e2ea6f4c25442ba231633f78597a685521f08a2f4d78c47ea179e98f84952a43e1208a50f2982a2c2d16098b0bf98202c3c160beb0aed877ac12d622a32e7485e2417220c750ee487eb42cca09d30b3992282b9d31f0904528794c2ffe09513f78823d42f060aa9043a832cc2cc970e98bff835443e860cf4a074c20043e1215d10ee8836441722311aabb4c7c24758236110ee85eda6a6d21f58adb4d1b842eb255690fac5cda6141a4a70a9b4c2004163a1dd137d09da84b3a216c10f8e85862aad30801048483424194209c106c05a5a62fee1f6f28645c5a6100208a5058e85ffca4d217e50ff287dbc2e6a08eb0bf98576c454674610f2985ffcd5923ec2a934c2004163a1fff2864823a415d216e90f7482f9c13ae1dd70bfb87fdc141e0a8f0f4782e3c189e17010ece8aa1c114a0ca50bff948a419727a292714877cc955278a90fd285bdc3e0a1df70f0c87b14e35208bb05038341c17b217d90fec87a4413062ae30ee85c6a61802171d0f9d85fec154e288f14608336410b20c5905a082774178217c104b18f14295531f09045282994454642a98aed87f6c2fe60d0b05458232ca9531dd10ae882e444f4578a98452859a42ffe0ac33894834542e1e172d26948f084e9120aa705338a3042ca64db105298798c14c6088f0bb18858cc6531df706b88242476fe6d2995688312a9a530b7b0bbd823ec1a7608bb0f5d8219c154e176739f85c4a63ca617ff0b9a8a56411d631ef0bc1883da9c5308a50bff8793c15e6204f18135e8a6114a0ca50bff82c1415ca4c28a914c2294194a17ff0fb4910a4160a4c298b728c23c3c9e0af31fab510a6114a17ff3ae487dcc11e60af304d28219445461e4f0aed8776c2fe6080b0475856ac11b61735059a834542e1e172d31448ff9c1aaa088f0ef189d7c13f21df6bae4c22942ffe238704fb8a224114a17ff0fc5834ac83a21783135d8fb0c3cb60a0b0b2587d0c1aaa1e390b5287a942c4a23e8b564cfb7c63dd4ac990948296ae59308eb067582bac2fe6080b050582fcc1a96169b062d87a2c3cb627c11fa056326111a32d10675523263b5a0ba3055954326114a17ff2124878dc19726748b7a4c2ae42e9d4f498ee8857441b222ab2b3a4c229413c2166925a4821948c914b4984009c02411d60aeb0b7585fcc14161e0b05f987a2c3c9635d10ee8824241b222e9cb4a4c2c742ffe08eb057585bac2fe60a0b0f0585a6c3cb61edb0b2e8d0a418454649858e85ffce01208eb1d0782baae493359b0f8354926114a54610bff5092610021f093844820c418627449845285ffc19724250a224c7f5cf0935c410652561262bb23a76b424c5fcc3dd548498f0c82762e09357611447541263e9e171d0bff82b0c3c321fd90b2196e24167a498905fd51e2617065860bdc4c7ce42c5d5b898bff82b0c83421642b9c4c34542e6a08eb0b7585fcc3c160bf306a58792c8d11558984448329412a6094506a287792d31308bb0683526262e761f0733205462612120d09040087c243e620cb1131453a2614da0a63042655a26154e28c126d851a2689120908bd44c2224194a1f890ee299182e51308130af683332c5131f3b12d19e422f91308010f84825c47b914c899ae483602e91308bb2a44c7b1c2c1a6110a244c20043e120d0904588dbcc4c5170898400822942ffe0cb937f88ad84b61263f1308485cd4166a17153d84c22841b015b09845282994454615db0fed85fcc1a160a8b04758232c3ba20b3505c8836445f214509868a85cd2f213093b0b5d834ec3d7608670f539cfc2c21317ff35048e88c1a96174b0bf98282c11d60a5b04cd9b302f41308670f53933c2d41351710ae8528261112095306369cec2c41308010b9a82cd43d822722b604d50242ffd4c098bff91024a8136dc106c18d87a8813) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55658f198277416da0b6310915659614d61e6b0bf98282c17e60d4b0b2594622fccb171d04a98294c2ca609b33e70878ccb4ca5318bd32c7f043ef15a658b8e87974117a1659066c5499611120ca506b4879a411915c65a3448b2c4a4894c658f9d85fec154e6b813fb08a23af0cb724904ec5619610020c0137d282d043c42085906c08241415625b30b7d2c20042e8243c506c0825c4a62147a5854282292f74b08a50b428253ad74b0c0104d0856841a0953a586528254c834a65a50f028304c3c6615c51f068b22acb4b0ca504a987994164a0d250f19827c42cc63c63063d50696194a09050b0285e4c3f261e65066c9c92416f146a5af1283292f54b0c050ef256a963e720c36b552c8a3c17fd4aa5840082c742ffe15f5120f93b14981241f1059a532963bce5fc50587552963ca60b9306c993b843d467860b452d8294163a090b11948b7cac14b0b1d05f98242c2fe60d0b052d8336c3b360d9305c98df5c3fba25c8b592c2cac549222a2b992c22942ffe0af321f08df0c14b6165b0f2d85fcc10160a0b05f987d6c2eb6164b0b6d89dc41b2635c305c95049695921fc2bf12c5fcc4f315e258ae294882dc4b08013e22928941b020971046a82d34123666c5068d52896156208950b46944c45532161abe12c300411120ca504a9824ec16f616fb04b394094168208c90f1985bc463c1502586008dc3c111140258593887a42e4d5fc58eda9a912df8b09db1c5853f16100208eb067585fcc10160bf30f0d8360415620895064654f16116217ad064650f1616620b190bbc577163e1208890652879941a4a08c90664825b42f121e290b3882cc42c1151c5847585bac2fe61e0b06a58792c82094ec58bff857d4483e5244b362c5fcc10160c4b05a590412d58b32630bbd52b16114a0a6511518576c17b61fdb0bf98282c1a160c4b06058bf4411965984bc62c304c2cb158c5b7a285ffad18b0ca5048187e1414a550c5863085ad2c18b08a704ee50316968a0ca4bfa2cc024b6d15f45b088856fade8b09f53d3853d1614b61e5b0bf98282c1a96164b208256d16ddc27958b5a2dcd1469ed4b458fc292f02e68b0ac729a2ca9841a396345855888e64e28a6544aea2c31b4165a0b950bc68aba474a16545858e82e4c2b461ea30b2e8dddc453171458b4d8266c2fe60a0b062585d2c59316e45845285ffc129e15f705798f30a8c8b0a673f6c5e916ffc228c124d85a9162ffe0bf538b45c91619661e8ca922c5ffc2bea1755059a5f11617e60c0b0bf98282c1896174b20825911610021f090bff85f0c87c20a5b0f2d85fcc14160bf306a58592cfb096f85840087c24114a0a6511518576c17b61fdb0bf98282c1a160c4b06058232cfb0b0d092ac282422db0b088904a9824b4726d55858558822c44c5145858bb98316411855985be4482422d30b69890bec52616cc821ef6b8c2c7ce4155d51858f2994a149e720b93126b8268c13a62bb705ed87f6c2fe60a0b06858312c181608cb28c454a16114a0cdb04ed8809c2fe60d0b0fd482fcc12962af6b242c7c24114a1e53066d82b6c2db609db0bf98202c14160d0b06a5822ac13560c3b0f358252c60126d0504e98289419c61665046285e2414e216092e82db8c42bf16d058f84822942ffe09a3066285e0c15661fad2d205a41613ea0996a482c5ffc3fea17f50b6f58416656a0d38a082cc024b3c17e0584448254c2ef61f271e1087ab4135a0c1ca302d1e242ffd7a05860085c743d6a46110b5a5c8162bfe0903320258816114a17ff0b9c87ce42d5e6ff8a602c804454623be130025901618021f3b0bfd8351c3db216b50f5a83184e681600590d89cbe2800b21b10ae85ffe62fe60bf310d85bfe611120ca504a99f7e43d5a09ad39fc955e4143a16e53a7c5cfe6194a15e505729d3e418397df986529d7e415ca4b791e105d7e6194a171d29bc923e42dca0c030f019004293f3301104a35c7e61a96174b046585fcc14160d0b052d8266c3fb6368eab7cc5a6c2bb6268ea37cc5b043e420d80ad7cc5c0c67956af9845d963e295f3080d2a7c5cbe63e1215d11d60829442f1258b911608dfdc650974f9be4c87c9aa9f342d9327cd63e411760d4727dc563e61ace6b78b47cd48c4168148f9b41c90b644402096706b3834ec11761e4705539e562eef308b50f238351c1a7608bb04b39ade644025d98a5bcc2dec8272177aa9bcd0b64acf1637985458a8c42fe6169b1bfb5b5e62e964a791df05d5e618c21ed8aabcc222412a61ead04d685a3c3cfe0d7f051f85874101a0b270f93834ec1176093b0453969e2acf36a792ecc9ff8411765a7986a39d562d4f349390652529e64b6237f6b93cc25442ca221e0b13cc354463b215d12e3cc26d4d0920a8aa63cc5c7446460867069d8311c114e0bd504ee85e543e6970798b8e82a9c14ce548137708584c79161652a7dcc2a9ceab177b9848187cd2af730801058e85ffcc5727cb90ee885744dd7209510b28962e4541669b904a189a3c2cba26ab0f2d836041416082b1ee15a6e6100217ff061189fbc3cb60d81050585b044a6d6eb98aed8776c17b617f304058282c13961fcb05e58302c13362a0b3db458ae615165a7131385f2e62ba21f091d6082944b1722a0b1d858ca1445821788ac5cc20043e12099b0ecd8282c1a16174b048585e2445820d80a79cc5a6c13361d9b0bf98282c1a160c4b0ba58242ca3117339865287ffcc6730ab90ae750ce6194a0ab90b67574e6100275d9058e534e6111209530ae9879b49862161cbc9cc3364b2730ab90f7b5a4e62dca493984f28880412ce0d67209cc34ec11761e47364c5b8e618c20ab4a71cc5c7412a61e6305318998a8c7308890bbd87c9cf0220d1ca51cc351ca0217239863682e541a3a1eb5159187c9ab8730889160d940441176177b0f9382474f07315ed0ef6921c2d073080d3bec520e6194a1fff0ffb87a3c171e0c4f0687820343be677d9bff09766485b208bb06a39e562b7b309530b298294c14c62522a9ecc222412a615ed0ef6878cc1192) (ReplayFast.packedGroup 6 0x86532a656d36e69a6b4d845d87cec9ce9734d8bc387c9c74a2091d3ea6c2224194a095322f48fd4416e62086b2a6c2294163a1e530b4287c14fe1a684d069187d7c3bfe0d6f2f0a90d543d7e444d0fef9693411760aa728c6569362ef61f2706b38e944b1f2091d36c2856b41a7e08ed0fdf983941a2a35e927e251136194a6d952c26c2ae42f9d684d860085c74ef1a0a150b0a8257c15be588d0b4f9b454ef71778da6c6827fcb11a0c3f39c6822ecb1f26bd50ad75ce363e760d47055393964eab25c9935ea9f4529b1b17ff2cc69d9d486aa0bdf0ffa95f02b31b588d2f0a9d234c31a086ea8c6c299c9a19618dab468a304c11a177b0bc38349c3e4e428cab46c229c194e0aa7069d85cec11760d8705938249c2ef6428d86b382474db0a339b357282b3ae91b4e5936ca928e4117645153e8a562362ffe1ff528b88eccc45824aa4b046c22ec14ce750cbf86c59843fe221b104f082fcc3fe60c0b048585fcc10160a0b06858296c1a360bdb0ecd8df0cb21a2ba33c86534365182750d8b298294c12c6166310b15e4366d1e17feac86c2c743ca60923069187d7c3bfe1fdf04818b06cb87216b533d087efaac1b08a5058e8794c2ffe5b750f118248c1a460ad30faf8327416a60cb90b3492fd42cc221b104f082fcc3fe61fdf0bf98202c19b60d1b04c9877fc94720903160d970e4117616b50fdf87c9c12aa1e4d04768247297eb2ba32aca85fcc17e60d4b048d9c7d43bfe3d0f04c982b6c2db6080b05058316c3d1640e90fc15c7d6bc2a6af50fef9396412062c1b3afc85ad4b8720d3f04aa87efcbd2a5f6505a65abd6100244f506c0973d41a7e738921aa87afab9eb7fe12c7c822ec14ce7ed92e3287afa89eb1f091a4c894c46d621735059482bac2f120a0b1d275fdd62ffe17f52aca85fcc17e60d4b2f4a903a467165b68adbac2294163a1e530bff9c1d42e061f0304af832e42cd26a7532ba945d417bd65758bff87fd43f861e5b1f1d8282c6932273aa8bac22942ffe767504ff82bcc79860aaea73ad3964b9317675af0a9b65458364e59280899c54155d6a758bff85984436209e105f982f7c2fe675f9052d878fc2fea1fc2aa3ac7b04f61164758bff85fd48c0a76591571921d6744640e8b83ac22942ffe46b50b30832e413c221b10fb08798418160a0b05ed88a8cd14a5db5258a8351c117658f915d19bfc4133d5db5b4da996d411764a3919cd96f02cb6b58f915d18ca14dfe20b2eb4dac30fcebf2173f23d09bfc2c36b0c010f9d85fec1a8e0aa725b882d04bdca50c50b6c51ad661627555329a822942cd26cb53e4a856bac56b1f090bff85e243bea22c0b65ac20043e1208a50bff82bcce9aa5185068482424158217313a9a85fcc1a96169b0bc482ca42da2168b0f458262c1b16080b05058782c1a161fab0b6d825ac1ab60b9306c98badc6fae16c4ba9ac5ffc3bea5594b29ac2004114a17ff3d1a82b7c2cd2703505798f30cd14a74d528c2836041a120909386a831c43ce249d4bd1ac22942ffe1669381a988d415e64234b11adf254e7a94235840088a8c958a15db05ed831fc2fe60a0b14eb8312c181662d5174e82422e06b08010b4d8266c3b3671450bf98282c1a160a8b062585d2c121609092eea83602d7ab47a13c8a85cfae7ab0801366a83604ebaa74d50ad7577563e120c7132aa85e22ebab0d090484831c43ce215af28c29c35493ab7ed50bf982a2c1716655504d85fb563e1208a50f298352c10d617890b64995543d16098b05058782c2db6096b102358b56151655951ae8933548f416cd5b452856ba99ab64f9061f5d3561896094b1d5b85fcc1a1609db05c98d2dc426d70d5858e97d5412963ab706859bf12beab1f09058e83424121208b1063885e241a9617f3066d8b1641b26165d0ede8dfc286ab611106b1822ec154e0a671be05d556114a166924aa5955610021f09056485cc45d3a16d0a4aac30042e3a17ff2d4a97154142a16150efa956542fe60bf306a58576c4546639504cf963e411760d473bdc85a7c47366054ae2adf2542ffe5e1536ca877d4ab2a17f305f98352c2bb622a331ca9fe54c0ab272f3e8891a22ff2b171d0b6f9ff84b1f228c1045d8299c14a6165304b1827741afa7be50f0c82b3ac72b1e530bff903a492e22ae2b6cac22249cb27d712e4c5565610021f0905458312c3ba215d106848242415920ac10b9082ca443c15e9586258592c2fe60a0b06a587a2c81d1469584b18598cd7615a95b44a9f454194a239b1cb19525485b27494be4ac5ffc3bea0d51151885742e92b4e5919cd55256194a0ab92f0a93964920a5114b44ac32942ffe7d1511cd91c54157251150bfa92414133e2c1b280899c5611764514a38ad63e411760d47328a92c561802171d050a85854116a169ebe8ac3294ba2b0ab906a75b45612061e4706a38e1ac168d6515a8088ce6a8a2b58f9348a5e45677c22a312bb45a456194a0ab915d19445640223be11518903a42d9d5e158b5d8f9ac75954e158600822942e3a17ff04f4857a42bae080f0bc78293c2f020841065c9af94802a541537229f79462d55415845285ffc13c2481518b582bcc129d481584f0886c462d668a504a7500562cc277e537228240cb7ca7be4bbf2c243c12224ca5357c856eaf7cb2c6b066c56f96b2720ca4b5f2c3294f74a7de504878240c58d67938bef2c8e6c2bed5de58f5a85ad4cbca1621065e98562cbcb0c0134f282b6418c20b40b4f2c5c74bdca1eb50b5a82b6414aa7ee585be82772bdcb5d410b8e5bb962e620d80a772c296c3cb617f3050585a6c1056350aad72c284ccbb16ae5bd448fd4295cb17f3050582fcc2d36082b23708d42ab9cb0c0d2c7c5b39612761f3b0b5d834ec11761ebb04338359c3d4e28c10b299f38414a560e58bff82fd48a117f65a5128c32abecb7c8906845bd9612126d290afc5dd963c960d08abb2c22942ffe47658f9c87abaf6cb08a50b5282a143e0a1e391e1185e62c6cb37771bf850d96194a1fff2520575961802171d0b8c82c64d1f1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x643caa7ec946c90e964fd8bff87d0cf10178fda96882292b1fb0bf3048585fcc1a160a5b0ecd9567281fb3a230efa94772befb0ca50bff97af43ee61df30efa94df28efb080131a283604e06a70d4a5bec27d42e7d737d96e185ffaa6fb0b1d0f299b9f43c460923056985b4c16ee0c9d05a9877fc15260cdb0bf982fcc1a9608a50bff832e474465e7d90d894772dcfb08010f84822942ffe607d0418830c41b121677067b832e4a4fb08a50b3497d3284fb08a50bff85a142cd2465931de9e0f441320c23051185fccd292169b13375c1f612320d1934d0581f6114a0b1d0f2985ffcbb7a17030f8187b4c13fe0bc3052d85fcc17e60d4b065c8e88cc77b08a50b42886c48d595dbd845285ffc197208a534de8227c2cd2168537ae9ecb2d37b729d325e526f6114a16853452956548d5a17f32c5657af619a215f1246e53af610a217d8bb5ecd83ce69956bdafd68ad82cd7b080d3bbc51af62d36272b0bf9859446b8d4abdb65e85fcc15160a5b0ae8956742ca2272ab65ec2fcc2d3666ad1aac95672c97b17ff219e90dc4b0da68bd840082c742ffe15d10b2882544b172733d0bf98296c1846268f04a187f6c2cba0d0b36048232c8279733d840082fcc1a96413ca19ec2004114a17ff06798299445466dc10aed87f6c2fe60d0b05458232ce27b15d10b2882544827b62b506c05f8f6114a6ff1251e82994454615db0fed85fcc1a160a8b0465903a2947b1e530bff9a9b474460d4b04659d0c42fe60d0b052d87f6c711d643d8bff87d0c1271783d8545823ac2e6a62dd059a5c0f6194a503d855c8773ac07b0af3061f500f6163a1e530bff85c0c3e0616770fe18296c3cb60d5b1f1d85fcc14160d0b06708352c15d60d8b1a8f85cd2dbbb08a50bff82bcc78dd55dd845282b146a6145dd8fc88329412da1dc50f145277617b60a0b2c38547762ffe0cdb056d85b6c2fe6080b050582fcc1a960c5b0f458796c81d22560b56ec22942ffe1f430b12834e2c5bb08010ee8951d42ba15cdd840087a2c2e9615d10b2883604dd4262b4bc6ec20043ba246f90ae8523767bce7b5cb86ec794c96025f5cb06ec203c2dde755904f757d7613c609d2b7aec29acfff248acbbaeda0e4101a7fe1377051d76101a75f8bdaec20043e124b2d0f7a94a742cc2695d0418830c41462163106c48575c3e6e167705bb85804160258d0b4aec7c24114a1e530bff9167494ba0a450f22832e443621ff3040582cacf4b9465d840993a82f4bb0a2f13719a9761aa20d38a52ec22942ffe0cb9045282c743ca6419d049182c8c133a1ee110d8827843cc20bf30ff98302c3fbe17f304058282c101a0a8b052d82f2c165615ab0ba5834fceb3a09a5043294e742f327e1ca9cec872c2bf20b990538835446d820b913bb85d676ff4217feaacec2c74781e17fea2cec2294163a1e530bff85c0c3e060cb92092886c2833b08a50bff832e4e5396e9d8f84822943ca617ff0b3283094144a178904e987eb4eb41729dafd6886c2a53b08a50bff832e410021f09204e820c418620d890b3b82ddcd8a25b11055b94c44101a164b2bb887ada813b0801045282c743ca6541d21f685b4c133a1669270e8269410ca55950bf982fcc1a961dcb069592eb43fbe080d069f97a54feea0d090484984741ade0a710f389bb946d81611d847c97874fc3b72510f575787610020ca10bcc53876b43a0bf30bf982a2c2ba20d510f57568762ffe6c1d0fef820341a7e621db3568362c1a160d5b3fd05b0763d5e208906a88fcc2a83b08a5058e8794c2ffe17030f818320c3da61e9d0fe1859a414b60d5b0bf98342c17e60d4b0ee5834ac1b1646ad207482194f6ca7a6d1a8f8a56287db08a524f6823bc2cd245ed0432957b6454628292aca517b6d4da099f0406962342d3d49ed845296eb43f4a08650452832942d0a1f0527368203c113e1daf3672913b4101a0903383c939641176177b0bc38589c1a4e0ba706b385b9c2e9e0ab923b6513b62ffe16ef20769a1b415d60a0b0f2d89b8c184540ed8bff82fcc121617f30685823ac14b61d9b366051db611120ca536b6903141a4a0b25046498b442fda7d6daa588784cd1896d6d865285c7412a617ff0561879942b8a09c5312c878cc3fda238b060985dcc2cce08c30f3e9e7029cdb588d35369f254f4d9666d848782034161d7a6d8697969b6101a0b2eb536c794c2ffe6ff1323685fcc15160a5b20748288c119674310bc189922c8db0d4b0aed98e52f0db5ae52940561b6e3f23a22b436c2c74c4127809059a8774416aa3831054557eb617e60c0b048589fbc2fe60a0b06858296c583d5bad8452859a4e3594bad8400936b43d160a0b057585cd4a48a349906c0536b610021dd10ae8988242ca216eb06c08782c15827764b8d6c7c243ca652ad052287914145e26e306a88574467260d38b356d3d24100146ad8f2d8356c14160d0b0b258362cee5952ad8f84956542fe60d4b0aed88a8cb15a0d5b1ac28342c2f120d8b1fb1562b62ffe56f90611522b614d61e6b04b585fcc14161e0b05f98592c1316772d84849f0b41a11672d8b779a5a413dd7b2d8f848794c148a3b1aa596d3854865a46cca996c2a9c14ce5110a196c7c24114a1e530bff83114148a16450f1b823bc2c3e0d1f0b4487a24197216693a168227c15e616850b32829ac3cd6096b0bf98282c3c160bf30b258262c436250e106848ae8cf85b08010ee88574415822e9cba16c5ffc939a16ef0ffa82784bf8a09ef3ff0963e411760a67045285c7451827ed90b298294c3bde176335e687c14c7321daeb5e6cdbcc145e08012ae6876bcdeca1e7106c082fcc2fe60a8b1110557362e3a1e130b098e2cc13ba15dd396452736194a6f492da654736180217c13d32507361802171d0b098784c13ba1f3d0f9a8768417a946cd840087c24114a17ff3ba6820c418620a310b1887cdc2cee0b770b0082c04d8a20cb90b3497d3419ee40cd055b88f2c9cb22ba329a8503362ffe1ff53a2457d36114a16853a6a85822ee9b08a52b0685e943f4a) (ReplayFast.packedGroup 6 0x64d3bc6987c2289a71f252f985e34e1a960a2b06959958c2f1170d386a887d0c74ee178304115fd4e5b5608a4afa9d92f4bf5a251aa7a9c2544eb457753b7d19ba8aaea71fff0bbf823fc18ee34d306575ad4e10020b1d0f299b24c3efa4713204990d8c8a2657930b8187c0c11060c83055f95884155e0d153a298ad8494a617f306a59118c2d161e8b04058282c3bd60aeb053a878d41b222672a529c2a2c11d615eb1d60878d414ea6419046a8364443c174538f848229417e61ff3060585fcc10160a0b0af58296c1656174b320c8a7cc2f1209a50f28834e2af271f09058e8794c9cc61e2304918348c3d7e1eaf2090834549d260bf30ff98302c2fe6080b050582a2c2c360d1b0ba58223474460bad2bb48db04186a0b4d0f94879329d270ca52d498f6841a9617f30b0d94a4ab5270ca50b458202c3c3652938b4682cc42f9e1709055c9a702d9271fff3c499224c2efe08ff1b18832baf127167f04bf8d8c4115d4893afbe98c8486c6572114605024e3ffe1f7d238990d8cd626177f047f8934c195d47138b3f825fcb62724d304575ac4e8a264d1336898242c1a161d9b1f29825fcd2256d1395b09d44a9a27167f34895d44ed2264be304bf8f94a8a271f2f0fdf85efc49a56913858e8794c1aaa5de315b092f8c8c26088305579c3a4ab3217eb12d98e88a8c270ca5058e8794c2ffe3e5304918348c1a7e1eaf209087d0c1aa2441304b282ae4bdc64ee2a209c2294ef624809045d82c242e120d270f93821c49a720b4d3a208346c16360d6f04058282c104a162b0b958998297c7169b04cd85fcc14160a8b0ba593e8abbc71ff306058242c10160a0b068585fac13d61d9b30f19c3a4155e1eaf1f295878e163a1e530441826d2bdc70d1b245896d8a9dc70c01044485c7412a60b4d0f26821c411da0b090b3d879ec12f60d7b069d822ec15761ebb0bdd82dec2df608a704b387c9c3ff61e670b0e8594c14a6096d0f36823243c660ba90ff18234413ba0ba1045e85b62b6c7091b068d85fcc10160a8b05a59b58a86c76ca12b90998c4e0e16d639ed08353a9ac717ff056193142aac70d550f1a5958e2bb26adca2b1c5fcc14161e5b2c565a58e17e65d22a4b1c2c743ca65af90bff5858e1112177b0f9399a8abcc717ff0561952229cc777231f2985a6c13361d9b0bf98282c1a160a8b0ba58242c88c5626386b18594a84c709a511518776c2fb64c6384058782c1656092b13305118e56c24874bc31cf94c2d36099b0ecd85fcc14160d0b054585d2c12164fa2b7d1d1e8c7ca54fa39d119b68aef47080d1a3187cd2cf4772f9069751e8e2d36099b0ecd85fcc14160d0b054585d2c12163a2315b09b68e2ba24da3b7509d68e2ca258b8aad1c5c7412a617230451820fcddb2080d35515c68e2e3a0953054185a0c2fbe080d35a25ba8ead7a64bca751c255c3eae5af0ab51c5bbcc97966a398e1858728d47177b0f938359cdb096aa3a9a282f1a954709d50bf65ca8e3d6a16b50f6c8276418c2162105a05b28e3f9208c8a651c5c74127616bb2940834ec3d761e470f539bb843d6a16b50bca825f413b97f238fff8777c197e162d05df5dc8efc7a6ff115b059c8e2fe63d6aa391c2c743ca61dcb0aed828ec736e09d30bcc821f49a417d238605886c2ba47174b1d11973729a477923058e5d48e123a1e6d19915948e1086279ea291c299c14a5792385f989fbc4d5617f30bde8b92aa2470b1d0fe5820ac2fe60a0b0b4d8796c6f86165cab11c7abc5dc22220a311c32942ffe4a432fe182ddc3bfe1df33bae834fc13ea57653c115b08e14b60d5b0bf98342c1a960d8b2e505e08e114a17ff0b349008c17e617f3052d9fe82804717ff10d898872bf8708a5065282c743ca617ff2ce185c0c3e061ed30b3b827fc3be6775d0f1f827d417860a5b06ad85fcc1a160bf306a58362ce30a6082ace1c329485861e37044f877cceeba09ef39be9492499056ec384009eb0c3e1176c3840087c243dea64bd3d61c20c418621eb70604892c4b18952c3b7f88946cfc7942c38bff9f90c8eba74c32a615330e2ffe74c38bfa9830aa98708a5065285ffc2e7e1f85219c96d3419721ef53a415830e3b6a08a5065285ffc92860cf7041b87e1412061f392c628296c2fe60a2b06959d944b78273c1241898884b69a08bb0b138349c174e0d670b739400c8eda0a36a4a1c2294d48617fea8a1c32943f0a09850bb75f90e114a0ca50bff85b943be66a79067b87bd4101a173f3521c32e4fe054a43985887964f70608893c21822ec2ef61f2706b388804c222091d3c1c9a382f0870c010b8e87cec1a8e0aa72f729e8142d6a1eb534708215418aa6158bbc1c59a4af0743712fd6886c4d1797b838f7a82034effa65832ac19760c3c7e1eb7069f9a6f2bb07703d3ac19d944fe057583ac2683292ab076f4906525960e3ca65f033a419c60c3da616772a415c60e3e1217ff2181824ec2d760d3b0f5d877ec3d4e4c8306c496314bdca0a5b0bf9828ac1a563de70f6c82264106e1f4306a89e662990758fd26815d20e3c7e6ffcaa41dfc0c6f860a5b06ad85fcc1a160bf306a58362cc1073a2322ce99ab2fe0758fd3d7e57c0e3ca616d305bb912841a7e0cdb0b6d85fcc14160bf306a587a2c7446630390d899ab286076ffd2c7e9940c3c6e4d038452859a443624abcb281c2004163a1e530bff96314b3320a5b0bf98772c14560d2b064d8f79cf5fa0b010be6820b42b6e08370fa19400c1aa20a372c018576411763a77321e85dec3e4e0d530bcc97a6418fa16f4bc01d0cc413b158038bfd82a9c758e5ee521985400e114a17ff0fa183544104a2660b7fec7adc13de69bcbbfec32942dca09e511008259c1ace0b67069d822ec15761dfb0f9d82a9cb5fa45fd2430997f43d6e69bcb2fed63f4b3f945fd8b8e99bf42e9d59fd840087c24f5fa70f10618828c4758e5ee50f6c820dc11327f61197d828dacdfb3ac72f729c1f2f5fb21b1325e56bf6163a1e5306418df0c14b65ee50bf987b641a560aaf044c9d3f61aa2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70eb84099d604ecd560eb84a99b1ac3efa28c104018229c194e0d3b0b9d8771c148e0827293583344b0d65f7d2cb59d9ac3c664e39294c9798c14da0c530fa694f643cea0b8cacb5c22942ffe71ab3ed55c5ae180208130af683334159a08610eea5b9ae111244d304645d9ae102615ed062985874c2c6098d2720833342de21dd4a935c22942ffe0cb904f0859a4ac456c6b84a98294c2ca608133c3585c7c9d41786bb035961ae114a17ff048f832e469a6162eb035d3a8412a5406b8444825243dce0d37045b825dc3eee5bab0b5b51eae114a7dab0bff56eae114a17ff29d587df4fb5553ab84a98294c8cba1652bed5c32e4dd455dabb4d58766adb570aa70533996aaeb571e31049891122cb57171d14608294cfb321652b4d5c342cea627144b8d5c7f34157d51ab86528ff9c2d724ec0bf55c2adcad455eab84448259c2ece0d3b0f5d82c9c11f6357cbd55cae8c9d455aaba9bc8ae8ca4b14aab840b9caae194a0ab90f0c87b14d30a3ac6ae55d290cbef96cab845282fcc778e1ff2aa55c5e442da164ab95919842a895708010452859a4a1c259b106845c2ae114a17ff065c859a4ee597f2b86b88b16abe574a39045d9f8129e57672b1e105dcae1206786d272c59cae16f6177b047d834ec11761ebb043382a9c2ece7070a195c3004194a08a7065382a9c1a76173b045d8791c164e08670f7d8291c1ace68c50b2996f64c2c652990b0e85c943fc60d8d055a82f5410c217a105d45a8ae17d617eb0bf98202c15161ff333565f0ae12a60c6d060e857b48a161e32aa15d188cbef9642b845d910ae3e765802bc15c22942d363bc70f4d520ae17e6090b0bf98342c19b61d9b277057f2e127616bb069d87aecf41157cb8baa859446ba23ad9047a56f2e10020d8104d885c84141153cb845285ffc15e615fd207697f1484f94dcb845282c743ca617ff3ba582e741a06178f048f8257c2cfe089d0f4e85d4c19a61e3f3d65827fc2d0a15fd06169cc92f59708a50652877cc611e658b055f87f34155e48cb14f98269410ca55950bf982fcc1a96304b1ed082ac467a148cb852d8356c2fe60d0b05f98352c1b163da0b7a5c20043e4223aabba5c3294163a1e533b858788c12460d2305918293c2e3e1f5f04bf87bfc193a0b530469834fcc1161dff0ef98f79ccb161ebf0fe69052c1ade758326255052e100208a50fff87c14feca559537129289466966f650bf983604184a1eeb05f58326c13da61e30b2885d5411e94c4b865285c74b7160d650fb282da478423e0d05bd85dec1a7608bb043d87cec154e4c6531858a304f5167f61062c8f22c3ef15b8bbec59ae2e3f7e4b8b86aa87abca7170d512acc971e46ba17d8b8496918e43c267fe1045d8a3048a45658b8b96934a4c2163c21045d9ff848c89718b865285c7412a61e650ae28a62ccd156e8b84ee8258ca399768bb98583292ad171e91266959a2e154e4c653d45c30042e3a15bb0bfd82a1c19b21fc10b8c8244413ba161335d25322e114a08fb269487aec3d7e17673fd89f3843f7e0d6f0f829b892c11708a50bff82bcc2d0a15fd28ee91282ee17480b115182f6c1416099b1f29992f2d6170801268587c22e6171ec50f0c9c6a2c6174d59060050c2e9a523c20be85c33647f227e04b685cca043bf54d0b8bc485e4416520ac13c7e5142e16c66522bc85c222412a67e053c059cd32e217162f04579842efc0a58f8a085d882caf061f7d05298219c2cce0d3b055d8229c3ff6680b06529482c157277f2a905dc02cf4d9620bb71987df414a608670b33834ec1576093b045387fecb3e5780b8f5683472b0175dd304525a02e13c2480bbc3195e0ae01734d32bc187df413b277f324799bfce2fbe080d049f5dfce2d9e080d056759fce194a1ee5048e823b415720d4f19cd85ad412aa43f38bff835443e8616f505f585fac2fe6080b054587fcc800959f3bfb999bcc93e70ca5055c8353ce1e641f385458362c2fe60d0b05158356c2bb274d2b379c3004114a1ed904ec82264e9e60bcf048c82d04a3a6085904b785abc104a7250ba79c2294f0066973247982d3c104a51d33928523cee0fa171cb879c77442ba20b9106c89c9e2fee721b105f987fcc181617f304058282c15160a5b059585d2c3c560bdb0aec9c5ccfae54373af3987c22fae71e530bff87b6413b208992cb9883ec13a6178319d5565ce2d5e69738b8e9c1f41a9d71738f84832942bb20ab906a7979ce1aa26add1b089ddc2ece70ca50b8e8254c2e461f23065187f4c10665073276982cfcb066607326d982ffc3be6228f04338599c1a760abb049d87feccfa60ab90fe7541ceff661fceb039dd8cc6fee6e32bfd9c2004114a7933059f8958cdb6609a505d28219445467f5305ed87f6c14160d0b06058232cbb6721b1389e5b6ce81664db3845287b34bd660bff0b42906cc6fee169b0ecd85fcc1a165b612aca506ced14a21b124de57ace194a1df3045685cb4125a083f04df821fc13c2588d2559c22943efa3e53042985a6c3b36378b04338319c2fe60d0b0f82834ec2e760c4b048582dbc12760c870f8396192816776d33f99d5e0c114a1f7d291982ffc2d0a37f70b4d8766cc80a17f30685822ec1516090b046385b1c43621dd12aca87a44105a09bf05ca88f42f2670ca52731960cc107e763337198dfdc17fe08ad055c948cadc676ff110d89a9b2ec67169b04cd8766c2fe60a0b068582a2c2e96090b2be9548ce18020ca50ef98314c120608670b33834ec1576093b0ffd82d1ce5455833845282694174a086511519fd4c17b61fdb05058342c181608cb2be9c86c481d167d3a76982cfc3f9e51d321e988a8c17b665e931e9c282cfa4543d3a64187df49ba55dd38f7082a14af714dd3860087b6413b20899048c82d0410b20b6f04d783544c9f951d3869582cac2fe6080b054587fccc6054ed384069db4e107e6ea304f09e18a8da70c010b8e828542c2a085f06af8267ccd7a169ea169c2ad42e8e1ebb04039212299a71ec51d915d34ee1a617feaa69da9e4b699) (ReplayFast.packedGroup 6 0xb93056d8202c3c3653c53b4385e22f78f08f93b639fb1c2cc26dc70f4f91d74165a1e2d294382e7adb8f1f09045285ffc2fea178330609d9646ece0a2305c88256c2f121e0b06128959afd8f3cc30f1757b1e3dea080d292c53b1e3dea5b4cbb63c7c243ca609d30aed87f6c2fe60d0b06258336c11960b931dad82e7c3c5a54c704848b9147d5154c78bff859848eba1e9f0bfa9f282d18f08a50f2985ffc1aa6614724a38338c144a0d93066d85b6c13b677410bf98282c1a160d4b0aed8796c129645470b3087b848eba1e9f0bfa992147b022637154d5151e3e122399048485b247d514947865285ebc130a6446b0a3c7c243ca617ff1ffb878b4173e08e32dd08a91c1b260cdb056d85fcc1016091b0f0d8316c169a1e4d0b38829cc2f1217c3254c87e0ac88f60470b309534c8eba1ef5292c5211e4402704786b3822ec950d60478bff877d4a9b17f87b1c393e1cce0e1696a7c3ce09cef0f08013a6a9a294befa50e110d891df4b50e3dd73c438277ac70f17ff37439361afb0f0ca504a99c904950d4d87865298a1c11d20a0f1fab82d942dca1ef311008359c16ce5087045d82aec154e6886b743c77d49d454e87bf189f982ed0f1df5120355a1e14a23a76b343c7c2419120c512a5556a1e2ffe1ff536ee52a1e3e764e592c0154a1e82b217aeb143c2004befa74d5345294384165a1e2d10d891df43e7e788784b89b2d41b016887a72c9221e758e5ee52bb05421e194a0953049d87cec1a7608bb06c38359c44022c06b383c5ffc3fea4ea2bd83c5ffc1aa21f4336118208ae60f17ff2751857f42dad4307840087c24edf61e810fe8820c418620989049b859dc16ee0ab72483db7ece40e08a7065382a9c1a76173b045d87e1c3b8e08670fb38291c104e177b06b39cbaceff572078452832945182672b3ffd85ce42d72083727fd822ec2cd209e13efd87f342b6e5e630636876d42c3a08ed313c5ffeecff60d6737fdc22ec9ff756893bfdc56dc3f9a7dfab3fdc222499e259fb063385cec178e08e73efd87f34fb7615b6befdd7df46d663f5eb6fdc2c9c3e4e0d3b045d8229c12ce0a672678567ee2ffe0ac32fe5933c414ce1667045d82aec3d8e1ffb28bd85832edf70c0104449b6ac1176177b04c385e1c3d8e1f2705d38359c19ce16e728cd8219c18ce1667069d85cec1576093b04fd8229c134e1f0705e387fecb4761f7d3ad595dec108a0d17391d55dee3e121e532abd829143c8a1f6f0b0f8347c2dde3e530f4d8202c165608a50bff832e4f4b9557b845285ffcc6765f3b303d82a7c17be0cb930bd545ee7fce7048b0bdc22942ffe0ac30668859a4acf6160cbb3dc56cc9341567b8eda929ec1a5d467b858e859742ffa68190b4d529ee1aa2427b0b309666c511d427b8f848254c3ffe62790ae8823b41516161d0bf99934c3cda0c9b0644878cc2f6609ecb03dc2294163a1e530bff87bf4cd76085d0f118348c15a60cb904528334413c216692510876d4f3761eaebeddc31b4d336161d0ef694f6411921e750bd898d02f377627929c58354411da08350fea9ccec2c3a168b0ad6831b410161ebf0f0d82232cd7708a5058e8794c2ffe0cb9245d85e7411060c8304f0859a4114a0aaf2465956641aa229f3041a8269410ca7e252aca522ee10020b1d04f09e18c3fca08153e2c57cee10021f09054085c4412ae1f570b4b9ecee7ca6169b0bf982a2ce67708a525f585ffac67708010f84832942e720ab919cd9c4ec1502171104ab87d5c6ba2693b9f29924ee50620a8ab89ddd60c100208a5058e998ec3fca08150f17827842cd25598b31dc773c49a60d4ebd1dd3d4c2ba15a3ba751908ec108a723b867785c7cb0d61eeea11dc22942ffe4c3b065c9e0ea98770d37045b825dc3eee47ab0b5b5e0ee194a0b1d3ded821743fbe5f7d146087f343d7e67db1ff385ae4511e57dba47985f3acfb75e63250485f3af7b70801058e90f6c3fca0815054f98f6e13c27c58a1edd7df4b1b628c124ed9bd6cf3b60bdf0557880444ee179dbbacd97eb44ee169dbb8d582f7a93b7459d3f6d9076cb2d6571aa0edc27842ddd7edb8600822242e3a09530bff82b0cbcc60c6d34cd858743bda15ed29ec823243c6608430f3a827749d120b8d06618284c1762174d1d8785df2b1b7088904a991d6c82b616ef146087f343bde765b37adc32942d723fe71447923cc2e9d475b845283294163a1e530f818320c17be496314608296ce35617f306959456c2d723fe735c09e00c155e08990f37820943c71515b8ee792824bcc5415b84448254cc4b656a32cb59d96ebcc60c6d0b0e877b42bda53d90464878cc3cea17b127445896eeb360ca5222d85ae47fce288f1460923cc3f9a1ecea22dc222480b652990ef682324194a16b91ff39ccc280b70c0106528254c2ba608130af685874c2c6166d0b929f0942ee60b81065285c742d723fe735c08a304f0061e7d0b2c5d66e194a3fe70b5c8a23c5182599ba47982b3ad337095306368298c620d519b84a9901acb6361eef0b4b82a7c3fbe0bdf0b77933c4114e0ca70b53834ec2e760abb0fc38771c148e08270ae39cbac121a671b0f1982294194a09530bff832e4ae361f7d05298594c3c261eb304d9858743bda339b3e2855c6ee53a7eaab38dc204c14a6080338b556c6e10020b1d04a99806c2fca1fe5040a830543e2e1f6f06778597c16be1f01054e8567499e208a70653834ec2e761f870ee38291c104e72eb0acf87f34f8361e330409857b414a60c530b0e87df4154615ad2c64858d2f8370933045285ffc197209e10b34878d4a4b208eb0f3685fcc2c3a0beb0aed91062c03708010f84822942ffe73eb0b888255c3eae4ea31f2985a6c2fe60a8b25f5c32e46ba173eb8452983ac108a161f068f933c4114e0ca7069d85cec3f0e1dc705238209ce5d61def0fe697df43efa3e53052985a6c3b361e130bf98342c3b5e0a8b06258242c3e0a277138555cbae180209533875878cca5320a63053696f64a7b20c530b0187d34171a1f8d0f3a828842ca9))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b328918baa42cc9720f8f298274c93ba72a0a107c7ffc2c7e76f73607d603c15fd4c0fbc0785ffae81f08a50bff85fd42cd26e32bc07c5fd4a585580f8bff87ffc82ce37f70b4d8266c3b3617f305058342c1516174b04858e88c3bea6005065756fde114a16692f8b52fde2e3a5ee50f5a85ad43db217953f72577de601217cd06a585fcc19b60b9306c98238c15c636d6b4fbc5f34436250e138a299554781541f78b8e8254c1a2609132ab253bdecd0e0d80bb7bc3294c5ee76d90fc29328c194a1fff048198ce4a96d52f797858594ac5ef096706b3834ec11761e470f9d82a9cb68954f7840087c2419621f3106c085e243d3239eb0bdc82d62c1ef57772fbb902dafeef0ae52f9557dde1a2e093706779679cceed57778ffb902daceef08890452832942ffe5f37205b87d24108a091f0b8f921dc3ee616e504f2877cc193e59171bfb87df42d361e9b04cd8766c2fe6080b05058342c15160b2b0ba5878ac1216300910d89525c17de0b950f5a8791c2e8e0d3b0f5d824ec114e08073c0187b642c5e0baf044c9cbe4104a09c31540521de114a17ff34db8327c15e659171bfb87df413361d9b05058342c2e9609eb04858c024136a0ca510d89525c17de0c6d05ca9c8e43d6a1ee506a39cfe4117608ed18ec9c42ad36f08a506528240c3f0a4ca3251c822ec3e4e54b70f7282474e21608ed0b34932dc43621ff306058202c141617eb04f5826d4b96f17ff0efa8e602996f17ff0efa989e2a96f7fd70f2382d1c2e8e0d3b055d87aec114e1667040393b02816f4b372d9b83292be6f08a5065282c142d0a1f05219b9acdc966e5b378f729bfe2d66f0903064f52cdea66e55793afc54cde194a09e537fc50cde194a6c372a9b923e416fe1df32abc554de1802088906528254c3e921e490be98327c175e1df32651928e411760d270f9382474b46e1eb50b5a87e54cbcd5a378b8e8791c168e0d3b055d8229c2cce165331cc8294ad86f0ca50af287b94dff20c9f05d79328cffae1e470ba3834ec3d7608a704039e00affaf0c0122f387ad42d6a0d3b0fca877eceaf20b40bdebc2294194a171d04a987ffc1a060a830b41828cc2c660d570f3b82e3c3c3e1e5f0f7f8357417a61f7f310298b5c2f5215e5057287b9478427e0505bd822ec1a760cc71a7b85afc95ae1685390252b5ea5ae1f7d320254b5ebe2e7204b16bcf79caeae4f573b8b9135c2d7d4cd7853592b943cd554d78bff877d4bea544d784529235c1206166922ab5235e114a17ff0aff82bcc2d0a082d33738c024be2d4f57845287dccfccd57578fbe98d5cb6ae16bebdabc7734d5c15b578452832942cd24d570b429555ac6af0b951a7b87ad4158e173b04a35355e194a54972aabc57fc3be64557a4ab9a55af2af17ff0efa9602ad2af5657272b5255e2ffe093b0f9d834ec11761e470efa9a65c2d694e5786009be5c168156578600832943f2a1eb50f238251c1a8e0b470ba3834ec2e7608bb055d87aec2f4e1f070563918e42cce080705ba8294c184208210589827642db217650402835e2df2f08890bff9265c3c8e0d4705a3834ec11760abb04dd8789c2f4e1f27231c8599c123a0a530bf6877d4162615a904d48216414c2699784aa9725a932f0c01065285ffc2d6a095504308275418c21df52e4b822ec2ff60a870fd38299cc80a16d905298594c12ca0b130f3c85812b92f1f27048e85abc11da43f2aa4bc20b46fee169b0ecd85fcc1a160c4b0485886c41a120ab1381a5fc5ef6c21d9aaf8bc22942ffe0af329b35dc5e18da71a2ab8bc3294143a15e5060e5ec5e164e5b17869d824ec9cb14b17845285ffc862e0cb922d350c5e194a591704748775c3fee0a0f2a8bddd9ce6ce75f8a28bc7a443bea1dd0ac8bc3294942e0845048b834dc101e08ef3d0b98b642bca7e05045d87cec1a8e0aa7306e5e85e114a0ca50b4292d9a942f4c17044b87cdc12be1f5f3e0bc22942ffe0cb920b35305e114a16852a0bc3294163a1e5335f382b4c3eae0b770fbb8293c2e3e0c9d05a99128419b617f306a592d9c114a17ff0b30832e481f96be7a4f38345c126e091f21f358f9ebbce0800a1f3c2294b3ce7e66aef3c5f34e9aa68a52870886c4f10d65e7a55182d028bcf093b04539d562b3cf08a53dc485ffa93cf08a50bff832e4ddce1de70aeb85e3c82cd6ee7aa739339c3fa2097728b359b9e163a0d4b0ba585fcc14160a5b066d8266c1b260b930ad18df5cc6ca165ca673deaacd6cd74e7bed39fa9aa9cf166106529639c12ee5766ac73c20043e1217ff27b3820c418621df53c7e97d9e189645630b2553d9ea2ce7767865295d9ec5b215e523b3df814f6cf08bb2db3c7cec9cb16b67865292d9eb95673678f729f7e2a6cf082d3eb39a29443617d6784169a2948ef96d67863682e541ae9756784a987c9c1ace75231d285e59e3d9a74d534529b69ce2cf166904525459e3dce1dd720b3c2294fccf16692f33cae8caf056e678f6682cb43c5a74d534529699c3dce6da6ad33c20043e1208a506529b69c162217110f888779c1a2e089705cb87e5cfb4e54a53fc38336c2db60ae51e1085fcc14160b7b0bbd834ac3d160d3b045d85b443bf60aa70b3092a1cbdca16170f6c8305c1132082514805f69e194a1ee524d35b69e100250e110d891df4f10e31f6a2d3c5ffc3bea65a0acd3c5ffc3bea5598a4d3deaac114a1669154398a1cef0d7ea7860082224114a16693a53878c41a621ee70eeb822dc836668a510d891df4b50e64750f7a876dc2d6e5d4504db5d29e10020b1d3fc382f942fca1fe5040a8305414ba1f170b07824043e020a9d0ace93a1c2faa68c73de385ebcfa4e0ca504c292a1c11760d67110090c9ebd8e5b4cbe93c32943ca63ff70f1682e7c548e1db90f429009c13a615db0eed82f6c2fe6080b05058312c2f560a6b066d82f2c2b560aab06c982e4c636e52271e6187e6466cd5227844482294194a16612215822ec2ef6178706b388804119e1ec50ef287f141a4a16650464833242d8940278f8485ffc3d46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec504e28571411921e33049485eccb57e3abb0417820043e1217d734df82a04162217112f6f5a6fe114a16850b348233cdaf263792602981cca92e72f90b308ac3c3d9e77f30596902dab57f3abb0452859a42b5e08a50b429b2acf05608cf1bfb93a8c2fae37f73d7e592fe111208a5065287794fb0e1fc50692824cc17b208c90664835b4ba7e15af060b820dc13ee1e2f0b42859a4c0e60b2f04069c42c165a6e672a4b85cbaba7f0801058e9e8fc3efa4ea3249f82ba42dd209d70f008b21a927f1f090452859a4cc7e0cf7066f8ef84546220110bc4886c47581663fa2d39937cd9bd7a3f840082c749dbe16f73cef87f94102a0c150f8b85cdc3e020a9d0ace8337c3e1208a50b3485a14bd8e52593c85878743d9a1e2d047682e7cf7be17893eef87944151617f323915ef7e3ca60b4b04658202c1a160d1b0fed89e1c3c997ddf8f8485e243ca2472304e885fcc3d220c4b2ee25e77e10021f090452859a4c9be6edf058885c442dae5edfb1bc9ddc2ddbf6cdf041753b7e111209530f0c85f643fb21fc90b5987de42e0e1f07069d85cec12760bfb272c8f6dad9bf6d7931bc981cce6be72f8b26fc20043e1208a50418830c419ee168531bc95d7c105a15b70bd8878a41aa21e913bb855d7e8ebe527cb3afc83a46fed475f9bfb883a42c115b5faa4b96fdad6bf1e190fc885f62e6bf21b10fb08798417e621e10bf98794411160a8b0bc89ddc2cabf0ca504a987ffcecbe1df304f985bcc14ee098f050f829fc2cde1ddf3823878caecbf0ca50fff9f67c14ee098f050f829fc2cde1ddf25439396412060a11045d824ec2d760bbb0bbd8281c1a0e1787069d87aec17b21dfb0b8387a9c94821fff3dcf8573c9f3f171d0f0c87f6418862c8f066c5ee7e11121fff0ae7878642fb26e6f0be482142873f6ce5272c5f67e194a09532e4f82fdc2c6e0a6f05d7821bc115a4e59048185f8412760b3b0f9d85aeca5020d3b0b9d822ec3d761dfb06c38219c2bf6177b06b387a9c2ca63c213f328598c95421de4ae4fc2224194a09533a8f8577c2d6e090f0f7782b3c3d8a768b0f0c822ec2ef60a07068385e1c1ace3c2105ec85f643bca1e91069282c943ba208c90f1982a2c199209330bf98352c14567be932705d47e1802171d04a9822b4cc3e09e90af48303c2d1e0903066c877ec3ff60d3b055d8259c2cce52f705295987ee0f208bb05dd8281c1a0e1f270481828442fc26feea10fc30041112171d04a982514168a0b370af782d048bce16bb2940834ec3d7616130b8387a9cbaca3c8b05bc5bfbe180208890b8e8254ccbde09450ba282cdc18921f4f05a0878642d7652810fec85f643d761613042887a9c5e1d65ef84448329412a60bd9277787ab4135a0a4904e7830743d8a1e19040693af29ddf0c01044483294d9ca0b410f18824c410921fd70f6287864f0921fd90bec87c1c10a2173b05218310c18ce216305295e3be18020889065287ffc2c820c9105488795c3d2e1ed70f0b877cc115a7079045d8341c99a60816adb7c7ffcf4de1f7f053b8263c143e0a5f057f859bc98ca08bb05038341c17b2616f0ae75e5be10ce1667069d82aec114e1ffb3824585be194a1ec50f0c93e3c2fb16e6f844483294fb0e1de5235283494d9457a6f84448329412a663af0aef85f7c2d6e090f0b4f87bbc187e086f2632877cc1176177b05038341c2f0e0d671e1082f64159e1ec50f0c85f643bca0d250592823243c661f910fe485b7c8d4a740f0f8387df47b3563afb11782fcc3fe60c0b100885fcc10160a0b0fbe82a2c14b60b2b0ba5878ac17b6538f34179faba835f7bd7049f5fabeb65e48af05bf8253c193e176f2215822ec2ef60a0706838359c78420bd91100972bc105d7cafa8e885e22b95f0ca50f2985ffc3d8a1e190fec9f61c130609331e388208a915f0ca50ef9822b48e5e0c0f1c7185fec11761f273c85999b42bb24372a397d20c4cc9e7ccead97c3004194a171d050a8585415de085f056f87ebc3be608ad055a8791c128e0d4705a385d1c1a76173b045d82aec3d760b7b0ed38259c15ce0a270bc387c9cf216166704038f084101a68c50f6c9b5b4f549622f860085c744362538f341799f3c142a1615056f8333c115a090321695a0be194a171d04a982a0c3d0615ff05e78240c3c321ec504ec8b66c3fb167cf860082224194a171d3767827a43bd20c0f0bc09ee943dee38e30ef9822b43d8a0bfb0bfd85cec11761dbb048387c1c3e4e790b0bec8da8c101a1fc904285bb3e194a0953332794b3c3be61ef30af982dfc193e176f2787878caa59f6b4f0456920c4f99f088904a98240cb78273c13110822ecab120a0706838589c1a4e1f2705d38359c2dce790b05ec82034ce9e1ead04d685872ce9f7b4f23b682d3af69f0ca50f6297e3ad69f088906528254c16fe0c9f0bb7820bc88561ec50f0c8a29c11767d8705038341c2f0e0bd90ef29caac3fb20d25052185acc11926bd50fe487df4f0ca1f78b327c32942bca1f6505b4825a4849e0b7f064f92e3c105d424f84448254c115a678f0eda920c4b78208bb05038341c2b4e604f05a285d143ba65048b027cf08417b209cf2fc7dcaac3c324f8f8f4887f6413067b06b3c7dc23ce71e080d3bf9828fc971f28a71e105ce3e1206658ea9c7c300411121e31049882bdc3fae09030f0c9e194f091658f8b8e9a63c11ba0cdd2c475a63e1802708f374796a3c2d1e178104208fbacf7496e8f860085c74142a1615042f832d471963c20ad47d0a3c78420b7f051f822b4994654b6a147c2dec2ef60d3b045d8791c10ce0aa73c4792a1c2edd788f84569a782b11f093f3deb822b42bfd708f859b8303c15de15ef064f82034115a6776a787d90ac1acd770f858e85ffc2e863e010411856f4d61f1ddd0b2e52c3e14d61e6b0bf98282c17e6164b2e87c86c489556d0f85359ffe4b2c9750f8452835c4104a39b10b045e43e2ffe1ff52ba95a43e3f061fdd19595c43e77c2300904528794c2ffe4ee5266b8288c18463d8106a19c83c7702) (ReplayFast.packedGroup 6 0xcd8d150c22942ffee4a104748779c2bae080f0b0785e3c149e094f46a082bcced7a94a1e060999b3c9430801045282c742ffeed2104c082ba42dd215e704eb85fdc141e0d8f04278793d1a820af30f07b0c843efa683906879534c3dea0cb95790c27dd9e431f090f2985ffce9fa1f4306a8834ac16561f2b0bf98202c1a160a8b052d82d2c3bb60c1b3bb88208c17220bb50bc185e24c3e25cb6e190c22942ffe0cb92a6987bd4537609f6f690ea885d241ad218400822943ca617ff0fa18208c2f0615d904e9883ec3c4a0ced0590879cc13c61798f490c22942ffe0cb940908337c2dae0cf704ff877fc113ec121f9a0830fb024308a50bff82bcc2cd2da2146a082f7c2d2e0ab70fef85bbc1a5e96218bffb98863beaa621a60298de4daf272f93f8b8dfdbb4430b5f3f1894ffc153daa218beab908394430983041c628863ca617ff0515858ac3c56092b0bf98202c14161e0b052d82cac133617db04119dc3c463d8c21845287a9474460b4b263187d2bc84308a50bffbff0419be16d7067b82b7c13fe1dff044f856bc3e72166923ae85cfc8f42583328e9aed0483e696c0ffe0c20043e1208a50bff82bcc2d0aa7c1054082c442e22089704ab87d5d3e81a7c1845285ffc1972166979e082f943e6e08ef04af87d7d818246d2f9e0c2004163ae8c176e087f94102a17370b2f82d7c3e020a9d0ace90c9bdb830b1d0f2985ffd4e82542b0fbe823f4d072f1c10641859dc155e1e3f0bfa8a7cc1ab60d0b28e9aed041b164372f8e0c22942ffefac105bb87abc1a7e17f506a887d0ca3a6bb414b6082a2c2fe60a2b0aec834e4104aff0106b765b06e1e643735360c86c42bb22e0f06057eb06100217ff1bfb85a6c3d36099b0ecd85fcc10160a0b068582a2c18960a5b0fb585fac2e96090b426082c04106e1eb7119b85fd42f9a16d506a89c3a43e8609d105da8208b0983c0c110d882cbca9a61ef5397c7a3063ede161f068fa2306114a16850b34950acf65a37f71418829ab818308a50bff832e42fea1669303967d06114a17ff065cb5d043dea17f5307b8265bae834ea33bb8924ec6feda7418bff91e943bfa5caafda0c76d4c1edbb4186a585d2c2fe60a0b05458302c436270f2f9a0c7fd54281b341a6078a82c2d36099b0ecd85fcc14160d0b054585d2c121654fcf6a0c282c2e963a22e6a0e41043c1d8d418beaa8603ea830c4b2d3897d9baa831dc705e385f1c1a76173b045d8259c18ce5bd9294c66506102672890529953443f8d8941840087c24bb5609090538879c49911a141845285ffc19727752ff20c22942ffe0cb9273167906114a17ff065cb21039c83092d339563906abda5595135996233ac8308a505328e88c52c629f2e320c5efcdbf6672b3b7d824741a3a6d8526e5823b42b5a5eab351587dd415ea57cb066487f5412a221e106c88ee8bb8831ecd05e69a76da88217bee620c7f34179a1ebf0fdfb5106ad1276fb7c20791067ebe36b337ff71106860e8441ab44be1061176734cdc20d76ac11625d30cc20c22943e0ac08138a2721063fea7752c420c3134860df041858e8773c2f9e165cc820c2004163a0ae90b748579c13ae2b8769c077e06155ac98167c07be063e763fe7263273e06180209533bd8858441176480924189cf04c44209870b1387c9c2e120b093f40a1604168240410bb88574cdcd5d3818bff87fd5bb023a2305a58202c1656bd81ba7e827dbbb0309e11c296760611124b8130a08232412da4cc0fac0c222412a615d30f9287e24f2821e6d3b3d6160618024ed106788f01bb3030ca50f628c544ed15a9818f82877db93030c0d3d226260614a61653267885d8cf9c26329044768606114a17ff0fff85c4c15e615fd59408579c17ce09d70eeb85fdc3fee0a8f0f478363c171e084f0627baa042f520cb90ffaa0c03d50308a50bff85a14185a23873a736ca06163a1e5356408788c124616d30fab82ddc114a17ff065c87fd55001ac81845282c743ca617ff4c408255c2cee089d0f4e85d4c19a616850616832e4e6499881845285ffc2d0a0c2d065c87fd42cd209e131ff9f444466e53cae040c2424156230caff80debfc8bfe63ff6c80a64042f523c2105bd85dec1a7608bb0efd87cec154e8301055b87f7c17be1e0f054f9a6f43efa37f73c0185a6c133616610bf98282c1516174b33d160c062ffe15fd66808275c109e0c2d04f0938a39a0308a5058e8794df202085d056982ddc193a0b530b42903fbf20353ff39ffb0003b2031e4f21ff66406114a17ff33ffa840413ae084f0f07857f42d0a0c2d1c1368407c8020ab70fef82a7dc4024167040087c246fee0c930b4d8266c3b3617f305058342c11160a8b062585d2c12163a233039886c43ba215d1358583224159258b90b9083023c40308a56a008dfdc2d36099b0ecd85fcc14160d0b0ba58242c7446168510d895653a80308a50b429fa9bc8030b1d0f2985ffc2bfaa001042e8788c12460b775400c30b415260cdb0b6d8b4ec2fe60a0b06709a58b400345a76000c22942d0a0c2d2d439bffe10021f090418830c4819967ff858e85ffc2f3a1f9d05ef857f4e7ff0c2d201e54ffe185a4698b1ffdcc1c2d2d43ff867b8337c2dae1dff04ff830fcabff34d30ad7597fe2f52680aa2ffc22942ffe0af3067b8337c2dae1dff04ff8793c187e22a305ed8282c1816099b1f298ad8486797aff845285ffc2faa4a87045d85dec15f60a07068385e1c3e4e0d671e109bdfc91fe0d8f04278793c15e677bea47fd29fcb4fe757f0be79defa81ff44a1066d884a4bcf96f7f84448329412a61ec50f0c87794fb0e0d2505ec823243fb217d90fe493b7c2d661f792f728c1fc2e0d757f858e85e7412ae167714f98296c1ab617f3068582fcc1a960d8b1d11822942d0a21b12356903a43d9a1e3f04069e42ab4ff1dff04ff9defa94ff08a50f2985ffc11e60cf3057982694174a08650532833dc19be16d70eff827fcfea609d305ed8282c18160bd90652886c4105e568b0ee85defe11120ca504a9992fc3e8a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a505d2bef43afa3171d0f31831b4172a09dd04be9de8bf7a31dcd2aca9f11412126f650bf98292c2c961e4b06a5822ac1356080b05058782c3d72200f0f5587a2c185654f73c6e859e39ba308a50b34b1743eba3080d3ff09f044e69a6ee1045da9d438ba3c2d10b30886c4eeba0bf30ff98302c2fe6080b05058296c16561e2b05ed877644546542b0fbeb7b45a1a25c38ef68d6d34c4425bc12085822ec1aced6d12195a6343ada30b2f06a7bab441a7608a77a288594c2cce0abb0ffd9f5cbd5a30c010efd87e1c3c8e09d90f6c824641a320b410f2a9b8e385a369bd0fbeaed44b0669cd0ee68c773598a19cd1b87982a2c3d1617f3050582fcc2c965b4d6868bc344c5124e592de090cac11760d674c68f0244e7e2288f0b3382aecd2e5f0d18f97bed442e5dd0d186528254cee565bc12085822ec3c26081305dd8281c1a0e09870ad38359c3c660d4f05ec8bf9c178af580d3a8c299ca65aa1e12a407ed463b9a44aadda8de9b4b699db51845285a5c156e0bdf0b34af544150ab3518f7098ae4f9726eb911519602b86a30d2f41a8d6dbc2cc2655edea8c2c742ffeee512de0920c411761ec70f938359ce69ad4512b8d8277c9ac60d2f732887d0c1aa221b105f987fcc181617f304058282c14b617eb04f582f6c136a22a3067a8208c15aa8250cf28c56f54121ee518b30b99441a5dce518ee88574475820d9105c88294443c1e651858e85ffcf92a1f4306a88574415160d8b0bf98342c14560d2b0aed8356c2bb2643d1151856f4104682518eee919ebf8a3164b050587a2c2ba209510b289ccf398a37c452f4a9743be8a3171d234a8254ba8a3884136c2651469a46710ef228c2a9c14ce707105298594cb5b267b10f6f66146114a086537c26a14610021f090bea89b6d9122ed91602885c4540a37b3b27517014610021f093ba9820c4186215b70fe6b91035f2388410f099eb64e699f79186528254c7fce15e1049d82cec3e7616bb3672834ec2e7608bb0f5d877ec1b0e08670afd87a1c1ace1ea705298594cfcca1de506b987c943c661eb33ca07b646114a0b1d0f2985c0c3e06088304ab859dc113a1e9d055f827857522909134ed87df4155e9e9164c0926c43c7e8841068a85efc1aaa1e35057594714141608650f2d8a7cb3d2308a52465b590453e6c64104329f114895655950b2585fcc14160d4b0f458f68375230ca53bd882abdb882a891045d97df42c22368705f082eec2ef60a0706838261c2f0e15a706b382f643efa093b059d85aecd9ca2f63069d85cec3d761dfb0433857ec3d4e7e650ef2bc105eb029d80d448f7e04d6a5c891ee88b824412ae16776b88a4247b8825f7cf048f1c45de21a091907d9d2c381231dfb0ffd834ec157608a70b339cfc3de235bc1045d9cd351082ea112fbeb5c463efa971186b19e5bc2ca5a7118aec9ed938e2308010f84822942ffe17110f88834049d460bfd067e8f94c3d36080b05e582cac182e643d0fa185e64104a3ef6ee88c5985ea22b51104ab93a8cd2762090fa88c31358881b511845282c743ca617ff4d0882ff419fa1efd7508b18442e061f030641859dc2f7ed64105579232c53e609a50432956542fe60bf306a58772c1a562c2318258f6843c721e8b136985e641416173106b8971438c2308010f849e18d742308310618b910334235f7d7508c2f342f7e0bb750a0628463e121e530522859143c8a09170f1b8203c11de161f0b4487d4d1bc216ef0bff87fd483b6cfe10586822942cd2b81161f082f342fdea3e142206e046100208a5064290d5547c20bcd2fbe8f94c2d361d9b0bf98342c15160b8b0625823ac1216733b0ee896f2c3d825562e7f0c2004114a17ff0ef7859a43f9a5f7d61f087bf47ca60c850b4d8766c2fe60d0b05458586c3e360b5b04859ccec3ba21fa31d5968f86860e17eee1f0d7df47ca6169b0ecd85fcc1a160a8b06258242cee598de1e2f09dd74e6fa09ef0452b97862cd251d33d2e717862cc2b9e13b9585fbb73c308a5272c9b394c51252810ed7877bc2ec6166906b887c143b9a6f64d0f0c5c74e0e20a1304b3827741a761f3d059387cd4119a091cc770c22942ffea2a10b30b7a8579c209170f1b85fdc3ede08ef0b0f8347c113e0af346a085bbc19725b4d0f7a8203413de4c8304528dfdc2cd246bcde70c22942ffe8761066f8793c2dae0cf7056f827fc3bfe50c10bffb0484114aff6104d282e9410ca0a6511519fd4c17b61fdb05058342c181608cb2da687bd4101a40e90b9f7fd865746bf61845296d34101a16690b9f9c3cc15160d8b0bf98342c14560d5b0aec9d34c2b5d8761840082294163a17ff0579bb58413020ae90b748579c13ae0a0f06c78213d1a821e0f065c96d343dea080d57908343bdac308a5058e8794c2ffe9261042e8788c12460ad30fab82ddc3ebe099d0469a35043fbe0cb9102796d34100208a50f7a820341a7e4e59049d87cec2cd2bb4128e9834ec117670f3059385dec15161e8b0bf98282c17e60a2b0bb58326c2c9616db7f5087a4c105a1ebf2f4c87abc87e616d50aec85a84e9f99261845282c742ffec4610bce8255c2cee095f46a082f7c19725b4d0f7a8203453e6d6410f1f8356c6e6270f2e230c22942ffef7a157d0b7e85e0c20a9f065c85ffc3fea5d38f830df05c6fee169b0bf982a2c114a17ff065c859a43bea7a3aefd0c200415028d410b4b6be8610021e8146a082adbef4317d51858830042e3ad3a105f2828542c2a08970f9bb0304133e080d258b9cd343efa08bb06a387cd3a74308010f84af68415020b110b8893b1dae81bda1840087c24114ab9a10f40820c41862f9a10eda96d342d0a16693c7e99d7ced8585a18b349bb0bf34391a10f5b6e686114a5b4d0f7a974e4c97a16691bfb85a6c2fe6d1a185459e8eb2343080d2da678686fc7a37f704cdbb5048d79fea18be6966141a11dea18600822942e3a17ff06a0823a413d215e90ef38575c101e160f0bc78293c129e8d4105798243cf74ac0c10587999b4a82e734d0fbe822ec2ff6) (ReplayFast.packedGroup 6 0xbf30515834ac15960d5b0bff835443e860801045285ffcc9a615d905c8834e4e9fa0aa504d282a641846082306c0825642e6275210bda82f2312930c2304d2899836293171d04a9824ec2d765281069d87aec2c260c13043387a9c13ba5ac10f197392612761f3b0b5d94a041a7608bb0f5d8219c1ace1ea720387e9262ffe17d50ffa822942be2166904f0b6124114acc410f5797df59ca21f7d054587a2c2fe60a0b05f9826ac12360aeb422487efd1082af9121aa835bc3d7e1f053fb28964308930d550400b4e241699d849bba5a2104d715e849b9b487f7d00920d3f060697394ffc242d9045d85fec14ce51aac024c5ffc17ea08010bff87abd98825f7d0fbe926c5ef2288410fdf835543e86e38918048352c1696174b0bf98202c141608eb068d8302c169a277169c4c25c465461e34f1c4f0e241a2ab588e1c4f56244ee20bf30ff985fcc1016161b068d82d343be2168d5ac4e5c443d7dd5898f1a823ac2dd617f30f0582fcc1a961dcb0515834ac12361e4b05a69f2254e220d08d8c4c2004114a0b1d0bffbaa251e120be50ff2820543e2e17370b0787dbc2cbe1f01054e85674e8c2868948d0a9a26153e7e3131ed61a26114a17ff0f4f85fd535131669264c7aa26100208a5058e85ffc11d20ae90b748579c13ae17f705078363d9a820cb94044772263f961df70bf9820944fd5cc898f848794c2ffe0d510fa19d3f41a560b2b0f9585fcc10160d0b05458296c16961ddb060d8e88c454609d1041182e442f060bb528f885e2301135b4d0f7a820341a1e09f706a8990f4d64acf20c784c22942ffe0cb96b84c30042e3a17ff4508b4fc4142a16150f0a87b74112e1f3704af8310416ba83090f7a9cd3411760d470afa9dee42d3d8309b4de87df59a12734d045d8351c3e6abff0e684c2295ffe2099f7f20acd042d3e16692c19a80242f3ea4090ecfb38251fe21661055a8791c1a8e0b470ba3834ec11760abb0f5d85e9c2cce0807052987b64199e0b1306028bf9b9c1308a5058e8794c2ffe17b3710485984e1e665e96e6885a2c1b1609d30ad28202c1a161783061d8356c104648c90b5e92063c4130ca504a982ad41a8e0b470ba3822ec15761ebb0bc38599c100e0a530b29827641ae609790ef269027c0128ff10b3082ad43c8e0b470ba3834ec15761ebb04fd8599c100e0a533c6287b63c013ebf104a968027328208a50b34b7fc3ffe3080d5ff8e85042d3ddff1ff20960cc2d3efbf10b30a3fc6e1e60a8b06c585fcc1a160a2b06ad85764e9a6092efdf8c254c156a1e475c7882d1bd7e3d5413b18878cc12ce0d3b04339898ba7e30c010b8ebe5c413d215e905f48779c2bae178f0bc08210412ba175d607887bd5e9e20c8f6cf89a6f43efa0cd90ffd82aec2cce6262ecf8c7c3cd37a08a50fbeb23c419b21dfb05fd8201c1a76173b0f5d8311c108e17476378a8504121e666d04068795417aa0ab50b30859a4b066dcd14458857db8de317ff060682834161e090f068a833f47ca609cd06aa85a6c3d36099b0bf98202c141608eb052d82f2c1656163b0f1582f6c3c6a22a35690857dbe9e394f10409b43c4d37994f1b4de8254c3efa0cd90efd87fed71e30d3b055d8259c2cce7c310f19723c62ffe0bfd59a0999b361e31f7d066c743c63efa0a530b33970c419b1c0f1b9a6822ec14f6088705438591c184e15f17ab88243c12a67be50fbe97df43f9a0bcd0f878323ddae2eb710f198298c9309eb7184a98574c2bdad571040982474164e0d3b0ed3822242ffe0ac30eea85b343de21ea922a07b5c612ce5eab069d859b471edf57184819ef936ae317f559a0755c6194a0c130592878134ae30ca505e28290c3fb1f971d4288ae8de2e1d971840087c2410620c313c7e725c6f6ae2a0ac4b8cb7441211f171840087c2419a2db51533882c442e221f1104ab9ddc415160d8b0bf98342c2bb60d5b115196d34101a09973a698305b4ce308010f84822942ffe85b10418830c42cee16692da68240c101a1eb7041b835443e864263045285f5d28e21f05051b9b394950e4e59045d920c4e7820a0706839bdfb28e308890452832942ffe0ac356d8bb6c5144216613110920c4e7825bc1045d82eec140e0d0704c38589c1a4e1f270ad382e9c1ace16e705ecaaec43e8a1e650ee282f15fb622fe7046498964104a0bed0fb6828dd81220c1322c287b6357630ca50ef282224194a09534ec08574deb020d2504649f5b48481fdb184528599414d617f317287b6c643a278fcd6d8d330c2cc276c2c6d8c2294150a1ee13c7e8312c2fe6169b1505bd5030b6308a5685887e9410ca16a54c58ba2c5116208a50f829d8cce81e0b1d0f2985ffcb69aaab10b30886c482160bf30ff98302c2fe6080b05058296c2c760bdb6868bd2c412860b430b2e8274c2bba093310b1830bb55630ca50f2985ffce1e665e905458362c2fe60d0b051d8356da1a2f4b105a18274c12660c2f06a787b14fb0df4b1858e8794c2ffe08230eee85e0c2cba09d30f5e879cc19da1f2ecc58ea2c5d163be3105576a2c711625a6d2da6622c6114a15f10f82a0d43a16308a57c18ba8c57c62b3310b349a6f4163a17ff7328886c417e61ff306058242c2fe6080b05058342c3e860d51052d85fac13d60bdb0ecd826d445460cf50411826f4d61db331845282c743ca617ff0b34960ccec66740f6c98b394443620bf30ff98302c2fe6080b05058296c16561e2b05ed89eac2bb23ba14f28919ebb2630b1d0bff82a2c1b1617f30685828ac1ab615d913d58ee848cf608230ade85e0c64cdbe318f8482294163a1e530b8187c0c1906d6412da6820343c7e0d515da09474c1a726add04d285e2417227b06f518c2294163a1e53461887c0c1906d6410f70ae0c43c7ece5105458362c2fe60d0b06958356c53e609a5352e630c6401662b93e5c8229414ca1da50634a5144a3622a0afc18c2abd9ba1b83184529dd74101a7fe17ae89cd3458366ee10bdf822ec2c8e532d2a4082a8c2ec641cd0f37835c5afa20abf0ee693d1453e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff06a0827a42bd20be90bf382f5c181e168f04c787e3c2c9e178104208796554321f7d7c8cb9c642e261df30fc2abc64b7ca0cd93685a42a35e331ecd045685cb4125a090f0f87ae2a4191de719845285ffc129e0af346a08dfdc121e169b04cd8766c2fe60a0b068582a2c2e96090b7e8c82cb43e1e30092a4b7f466194a94a14ff482b942dca30090bffb0304a92e21b1058787c3c172a0c6d068e9145c8049f919845282c143f4a7ba50452832942e261df37b0c822b4155a092d048787c1417ee8e196f0c85ae52f51de19866c877ec1a760c8704b394e931c331ef550a07d8673fd21ef550a083294ccda15f1599887bdcfa2a1ec558c482da412d23eead50cfd064114a17ff410c8253c15e68d4104879d03cccdae3e8c10cc32942e261df30fc2b6fa43dea15f750a0accc4ccd9f419845285ffc3d9aa0196c0c822b4121e166904f087fd51c81d819845285ffc129e0af346a08243c165a1e2d0f878323cbbee5366d00cc229410ca7ba504568243c13c2588ccff4c3295b7d21f7304f2877cc4402094f04b3a35041a76090f0efd833643efac0c171f476fa6114a17ff56f48253c15e68d4104878329547d25939477078fa6942e0b0ed1f4c32943dca7e05045db03042ff60b0f58789285b5bd308a50bff85c4c197208a5065285ffc3cb2eee904878240da3d20b0f0bfaac7a43dca316b0afb859842cd2e650d8f4df42dae11d1e9845285ffcc21608bb0bfd85b642cc215f70b34a7ba63beae650f774c5ffc3fea34d30afb63ba6180208890652833455ad20d11064882a442d2209e705f382c5c192e0b570fc085925d6d217a90fb287b945746c2e950a087a5b85d317d579d4ba6a4947208bb068385b1c2b4e0d674274a2ea42e3a09530bff82b0c2d660b3d0b21613a6114a095353b4aaca4dace68c50f1985e5c2ec6081306098215c3c2e1dcd0f82835c4142ecba910d882fcc3fe6160b0bf98202c3c160c4b0ad585aac2c1269b112c869da610ce1667069d82aec114e1ffb05a392fdbd6d317ff4f2087a5c583609030efa822942cd2c3690b30bf4a386d350110b5a822ec12aa1f27048e823b5ad51ad69cfd4ac6256ad2558340b46d5a610021f09064082a041622171104488255cbc2a0c1750b485a5c58364e59048185ad4574609553bb88eb64e1d1a1698bff87fd540a18169fe34820043e1208a50bff857c42cd2e4690bea87fd413c2da690f40820c4186216777220ba844dff646a2ed34c3294a07a0801058ea5ea42fca1fe5040a87c04153a159d292c9b164ffc228c0fe34c2004163a0ae90b748275c1b1ecd4111e5939641206483915d1bc2a3c8d30801058eac1a43fca08150b9b8597c3e020a9d0ace82a7c47964e592d556c1a6673623cb160d9396412065011045d8ae8c3e4e765133f967ea678427e05047d822ec3d760aa7053385d9df75197a98bff85f543feafe4104f09dd2bf75338211460bd14414a59ba9bb19ac2a3d75308a50542b9aa39753b329048462ea610720816f9d4c32943f0a090329968594c117608670b338349c3e4e0d67069d82aec114e1ffb05a3832942e3a15f144d487b95d3521eb50b5a87b6413b20b7d065e82773d35308a55d9487c14f1dd89a99d288247411da08a504a9859a52d520d973ab385fb4ab424c7904b98e18c3c2e1f055d9485ad412aad6a9a1f98285b2d531db5579479aa7b15208a4d354c329419ca0ae572547eaa6194a1f851c109bd252151eaa9840087c243fa2083106188279c2ceee4412483ba84345530ca56e5487f4413ce1f856654772a7e952308f665482d5cd379cca9afbea2105d421f4a984bb91eab69530b5750a0752a6eb06acc8ca54d61355991e4a9865282c5c1a6e0d1f0fc2ac6237153b8411f29762a62cd2b350cc54c20043e12ecc90418830c51b61f0a9e644827db61530ca5055cbc10321533c2158c4782a6100208a5058e87f94102a165f0f8082a742b3a9a88d794c22942ffe0d1104f382f9c162e0c9705ab8335c1b2e0cb97664af4a3765316616e9482f9c192e9328d594c254c3d6616b30bba7cca7f6a2b3298bff877d55d919329845285ffc3cb216690efabf4a7cca20a16de94eccc4142ddd2986528254c3ffee5290ef9827cc2de60a1f0f199ed9c1acde529e6e4bdf25eb920cef549487bd4101a15ef7664b60a3525308a5065285c743cb26b37272c828442fc2093b059d85aeca5021669069d85cec3d7617630efd8791c164e08670afd87a9c2ca6b42905f7bc8a43c260a1304ee87cf4ef7208cd048e87b94b4c9f2298ff787734f88a5d0f062585fcc115609ab4614876e4843e1eb905d7835c44b22162ec614c5ffc2feadcd0da14c5c742ffe1e6304ee825f4ef720b950af785fd5b053b3310b17660a678427e05047d822ec3d760aa72a4094cb42ecef450f014c22942cd2ffc94014d1d9d5b91ffc98f7a820353b92acc92e9ca3f25cca20b2ec7e4d60cc93e5f7c9840082294163a0ae90f7487fdc2cd20903272c9dcacc512093b0f9d85aec111e170f069d822ec3d761dcd04338359c3d4e8980c1e4c2d643f9617f30695af6033b933c2176e4ded9c2ef5adc991e5939639b931fff050fbd72612064e59049d87cec2d765281069d822ec3d76a9c8dce4c22942cd27956cce4c7cec4b46b148d4e4c219c1ace1ea77a288594b639308fb241887aec2ece76d8d0e4c22ec1ace76d8c0e4df814c221fec9840087c243e620cb1277b85e235d930c4b0bf9bf1431d930ca5057293cab6d9308a5058e8794c2ffe17030f818257c113a1e9d0f1f827fc15e68d410efe85f0c17be5123052d8796c101a49e70bf98282c3d9a0bf306a58592cfe89ecc9dab885ffb599308a5058e8794c2ffe8ee10b89ac62410ba0c5d0f118248c1a460b23056987d5c16ee0c9d04ceba125f4921fdf0b34877d5fe920d3f040690b64db29ff498bffbad25768251d30f57835443e8696c1045285ffc15161e8b06c585fcc14160d0b051587e6c1ab617fd44a47ad263dc21eaf672882a2c2d160d8b0bf98202c1a16) (ReplayFast.packedGroup 6 0x1f3b0553939656bf1bdf98bbd87dec11760abb0f9d82a9c9cb25ee55afcd5f6c758dd5f98452b07e4160a17a50b42824bc3d5e08af0557858bc194a84790ef9ac7e4ba2ad708d8fcc32943dca3c210bbd9ed9c9061c1f9849787abc2c5e84f90557a5be33df30a5b06ad85fcc1a160bf306a58362cafa5d6f9a418a42a32df308af06528c2c59d32d2f90af282b943dca3c210bbd822ecb7825c995d2c8203539f1d2f9a3ae83294a8561f7d767ca73e508f21f853e8aab32339f3c0c105977b3e6194a16e504f2877cc4402cc5970bc8359d818208bb2215831bb09f316616c7c7e3e6e28a08b11e05763e6194abf790b9c87b9413ca0ce5045782abdc1f2e0290ad7783e6114a17ff0579b030495f20b2edfbcc2294194a17ff272c824ec3e760d3b045d8361c164e177b06b3b15e43dea080d1858a0de42cfe1e3f1e108880559921669387987e141b1609ff068582bcc1ab629f2c1bcef5e4115e3c20debcc2224194a09534abc87ab4135a0a3f0b0eb86843be60b7ecabcc329444020b855664715e7e2f2e9791e3c8e94444023de73ea67a5e6111209530f56826b4ae2df179865285794fc09d1798afc908c413f1e1798bffb56e43d9a84790efe8dfdc1126169b0f4d8266c2b361d9b0bf98202c14161e0b06858222c15160c4b053582f2c2b56174b0b558242c6012a4790f8482295818221b15a3c9e3f518f216650612bfb242f121eb905648edfcde9616d0c63cc2294154ae478da3cc20043ce20a71209e791e6ba0a78fcd23cc2294104ad878c23cc2ffc15be15ff5d2c761e610021f09045285ffc6fee16fd04168224c2d361e9b04cd8566c3b3617f304058282c3c160d0b05858272c14d60d6b0595856ac2c76174b0f1582f6c2d56090b0b32a0ee43d7209f912c88566410120a710bf8836042f1209c9050c8770581821e94c1dcc7c24114a1e531a808231413a630590bc4857643ce60ca9069c756e610021f090452832942ffef0b90bd482b943dca3c210bbd87dec11760abb0f9d82a9d197208256e5c8dfdc2dfa98b96a1c85a6c3d36099b0acd8766c2fe6080b05058782c1a160b8b0625829ac2c360b5b066d856ac2e960bdb0b558286c121616650f5c878354eb2b759056285e2414e209090b04823041361dcb985ff82b7c2bfe0c3f272cb0663197315af1bfb85a6c13361d9b0bf98282c1a160a8b062585d2c1216e8b8cc5cf50e5c5b1e8b9a870886c414e262b5381a7c2e610021f09045285ffdb47215af1bfb85bf42d361e9b04cd8566c3b3617f304058282c3c160d0b06258332c14d6161b05ad8336c107615ab0bf582a6c2e9609eb05ed85aac1436090b1804a64e43ce20d710538836043c1a17890b989c514198295390b32b50e4158a1dc90646add632a7308a50f2982a94144a0af9181b8274c16661e92cc9cc20043e1208a50f2985ffc3ffe09090b04823041b020b210490ae8e4154a0a2506128274c2f121f310f6487ae476fe1ee30f89827b415666e9d0ae185b0cc3c60af4dd1cf50e47495da39845282094e2ce80396a1cab36507b20d710b589d43c2c1208c506628312c1496164b0bf98202c14160d4b0aed87aac3cd670dd3a10750e63e1208a50f298dfdc2d361e9b04cd85fcc10160a0b0625829ac19b615ab0ba582f6c2cca350104628274c47ee1788c01cc20043e1208a50bffa5365dbb283d91bfb85bf42d361e9b04cd8566c3b3617f304058282c3c160d0b0625829ac16b60cdb0595856ac2e961e2b0b558242c2ccab7590f5cafd6307b30bff056f857fc187e240f6a2c7b766114a0b1d766c831341ae2c359716ca1b6454164b0f10d887d842cca0bf30ff985fcc10160b8b062585eac2c3615ab0b04b95641162a1d9a33db07662fba0bdd2e87879843fe6160b10f08202c3c1616c50f2887b2c2d5635a50b5487ae4149a2590c36cc5a6c3d36159b0ecd85fcc10161e0b06858312c2b5616ab048587ae5e6b1e2d99bfb87a6c2b36080b0f05856ac2d561eb971ac7b366a92eacd985ff82b7c2bfe0c3f063f878b598b194d98aed8776c17b617f304058282c189615ab060582aac13361eb91bfb82ffc15be15ff061fb3164481e1e2d79ac835c418fdbf598562857642f12249b0538856642c12446104846dd663ca609d304318338c3d25a759840087c253082f3590690877c414e20d810bc4833043b920c8cf9acc20042c12255f05588d92bc6b30d710f718964386b308a51bc58242418960a4b0b2585fcc10160a0b0455826ac3c361e6b42ac85993cab30b1d0ade8578c17f18559858e8794c72961eb91eb5856f44b220ab10b2e98f442d2a0bdd39228274bc2b30d6705b3822ec15760aa72bb08eb1bbcb308a5058287c142ede48473d7f639664546f659cc2898f4c17b5d659c32c830fb2cb3300913b8822943e0a8940c32cc5ffc3fea55fedd2cc2294194a17ff662c82b943dca3c210bbd87dec197208bb055db3a643e760aa74e2c830fc3fea65fece2cd3964758e5ee540cc73166114a17ff4dcc832e5a8b3ce9967cc82c1550b25831477088804fc860d6705b387df52331a8598452832949cb2093b0f9d87c141a7608bb0bb78781c1b0e177b05038359c105e2201055c9bdfb9f33bb99272c85aec3d761ea72f72a1e642e7e080d216c61e662ffe17f549cc6ee66a8561f7d75cc66e67824217fef5ccc5ffd27321ef559cc923e496f9b399a72c90b648f419399845283295d33216616acc820342e7e4e590f9d822ec2cd28fc906b388804170abf60eaccc229495b24e590f9d90b641176173f0b348359db9a2ae98f4ccc3295fd3216e504f2888041ace0b6748ccc22ec15760aa760ccceb1d033348f304177fa66194a583105c2a3b833d330c01454c85c735d3322012fa273a66114a09a505d28219414ca22a33fa98576c17b61fdb0bf98282c1a16088b06258302c11969298c54cc5fec1a8e0aa72ef274a66541654d6c94ce8a65c5332ba334de68a662ffe1dc3414cc20043e12583310d8877442ba26b0b056488b04a5b1f4998600832942e3a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff50d2bd19418ee0a770f478287c18be1e59463285c4d7e8a17ff0bfaaccc4d8618c658fff9b03be8cb0c010444ba6943fa21e310698825243bae08b745d2826dc7bcef06511008359c1176fba4f832c229412a6cfa50b4287c1415ee1637251c8240d4ed208bb34628594c1ace2f0ae7d2d4e3c942e1f7d1bfb8266c1416174b1804a6e94a92e1db6fdd2c5fec1a8e0aa725fb66e9618da0b950bc6927e43d698ba58652a4e9415cac0c129c764e96194ac0c1057b877cc194a1f850b8e928e4583608bb0f938359c74a2091d048188c8c2d6a1eb516358219c3db209d9069d82df4197a60c4f4d2f4695634a0ca5349c8f79d5991b1a5f68283293a34b09370ffb833bd3e89a1a5840087c24194a1fff064082a04162217110f738345c2caeed0506529a4e4194aacc90fc2a7d042dad86a5b48285ffbf54b0ca50b9c8279419ca0ca50f2c82ae43fce76510b7b8233c3faea2a4f152c5a14a92da2a5ce528205df94982a5aa4b94d9bf94b1fff4fa28287c841d9ca5c652b0304e672d4a57642632963ffe171771a28287ba94b8ee90f6b65296114a17ff0fff87bd5fe4a1fd10f738775c1a6e08b7053b825dc3eee080d04db832e5d9920c370fa1835451842f304ff92c22942ffe8fc5065c87c24114a1e530fffa2c94148a1e45048b878dc2fee1f6f060f82035cbc209eeed92c5dec3ef6eb25845d82aec154e4886c592c2c743ffedd25042e831743eae0cd705bb823fc3bfe1e5961a27749610020b1d0fffa949415d216e90af38275c3d1e0d8f0406a97134a4b08010f84a4095924a0a81058885c4412aed7410b6b7249610020b1d0fffab8943fca08150b9b8317c2cbe1f01054e85674101a1e9f4d44822935c4b08a50bff87ffdf44a16770bbf827fdac82080d0579ab4143c7dfa25845285ffc3ffed425049b831dc19ee080d05799d9442cd216851ef3a30947842177b0fbd822ec15760aa71d6397b9491e617d6c612c5ffca85608fd7d60750963ffe9f45057fa9096100208a50b349a6f46fee169b04cd8766c2fe60a0b068582a2c2e96090b2ed964096114a17ff0fff8344413ce0c970f2b82d5c3dae080d0579b3f1781820d96c7e2c300411120ca50b89aef1419220a910fc292aab0f8b0ca5055c8205b778b08a50bff87ffdc78a0845068b824dc3fee0cef050f832e5c689e3c58652a87143be6080d0fc2bc7142e725583040082c758b8a0ae90b748579c13ae0d8f0427a9717e1520d0ee2e2c329491e2e9c50b9b82d7dc1521e9ef4e2dc0f4194a584d3b28a7d13e38b30b148e28347dadf191c5d664ac7247841a1c58452832942ffe1fff0bbf823fc2cae0c770f478307c18be308f065cab3142f5215e50fb287b95e98ab9c90bff87ffcb78208bb05038341cd8621f4306a8b994417b221b105f985fcc2b9e0a8b052d8274410461e9165106b316e67269bd0fbebc313e98b08a504d282e9410ca22a33fa98576c17b61fdb0bf98282c1a16088b06258302c11968298f862f8564edb2095321b290314f2de165305298598c9541bf458fff9dbdc2c7d9f45e9a28577d968a8b4574bc82c9c3e4e0d3b045d824ec114e0d47065297b953d321eb50672986d414aa5a90e5a2f8c15168b080d051fbb3255909d345fea287bbdc68b1e596382858bb868b08a50b42bd513fa8b08a5674ca81143deab54546a282a1559098d458f2cbd5178e0ac1f8daa2c3295488ad645472285b9413ca1df31100a11e412ce0d67069d822ec3bf61f3b055395c6c3efab6451bfb821bc2d36099b3c0185fcc14161661054585d2c60127a3ac722c3294170afc84db22c7df5c2f1d645865285ea42bca0ae50f728f08416f6177b047d95c6c1a7608bb0f5d87df43bf61f3b055385d9d588a847970bc8dfdc10de169b3c0185fcc2cc2d1a0d622e3b24b782e45126948277c2cc21edf7222df115e651a445845283294160a1fa50668bc1143dca17690b4287c1586a28478f822ff214114a0ca50ef985a1508f1a045f64287964114abc850b8985a15818216df0452832942cd2d1850af2835943eca0ae50f728f085e2f20b7b047d822ec1a761ebb0f9d85fec150e0aa7059387d9c2ecec9852f33830042e3a1f7d2a4b8dfddc2f21edf0b4d8766c10de17f3068582a2c1896090b34fb8277cf85641f704ee9ae9418b20b41058c83363930b5e670fbeb85e4f006086ee8c2d799c11120ca50bff87df4a92e37f770bc87b7c2d36099b0ecd821bc18da17f305058342c130a088b05458312c2e96090b34fb886c413befc8511008f0442ece1ded0f5d877d411f61dd10ae88232419926b0afe42cce6d5991bc858652a11e43f0a9704f642c7965590bc7056afc732161802171d0fff828542c2a0aef042f8297c2d3ece99045287965abf2166967828267c101a9f05056f92c5c2d0a54970fbe8767c3e6a0c6d06a39de8c1176f178cf82c32943be664ab3bdc73c16114a16697b82c5ffc2fea6073599865c16194aba595382c77cd1dd1c705c202bec130e0b9d0506527ec16114a17ff0668859a5460a167f598285fd5e60ba62159986cc16147e080d33bbb8c16f62ee978d182c3295340a91057a82ab4143c7e9d0584069545bda0b0ae56a826b4162ffe17f54f7c8a7cbea0b17ff7310a9413aa0b0ca50f729ad35e2f1a5058652a11e43be61f8556b487bd4101ab331065285b3c1572e6514854859856391910586528247d2c420c9f0fc2832942ffe0c9f0ef9b38142feab330e702c2294e11e15ef0bf0828449cb2bb290406824ec3e0a0d3b05d78791c843d9a058452832942ffe1f7305798269410cabc05048f8327c3f0abb29384785fd4b065bc05865282c743ca6ce990f818320c13fe1f85477487bd4101a1e3f06a89474c1a718405845283294163a1e530bff82b4c2e3e097f064e8267416a63de75ffc859a43dca4af9069f85fd53751bff9845285ffc2cd297f90fb982bcd59921dff1e10bb725639197f98452832942ffebdf91e10ab32495f21df31100834fc3bfe0d6705b385fd42d0a40ff045d82aec3efa) (ReplayFast.packedGroup 6 0x29632bb4604d6194a1e4f0ef9822b5b9ca08a50542a0f239c6b1fe5040a9669bec6b171322d36d8d6114a0ca50432ba253cc6b1f2d670a939643e76a1c967246e8d6194a082f055c9ad3bd46b0ca5055c87b149f3d8a35865285c743be608ad611a82b75406a6aa4e11aebf5531298235bd5587965b869bc35846fbbf53b86b08010f84832943ffe41670fe8820c4186215d7049b87cdc3f6e0c770f3b85ddc156e0cf70fc2822b50e0aca650f5b87bd5e529b0358fc2877cc115a0853501ae3c54b62e0866c01ac22942cca750f053582ac4ce45efd5856fabf56115acc84e7eac7ffc14fe989505bf6df561a96174b0bf98282c18960c0b2e8761f567736b954fdeac2295d7aa0aa50f12b3d53d7ab1f090452b4f542cc98bd58452835c4104aaa54e9eacebdd54a993d58f28be953c7ab0ca50fffab75414be0a7f057f832fc3f0a1f2d644a6b756481ecdd5e642a7d131bab1fff0eef85a7c2fbe15df0b5b820fd43a9c5d58452b9a542ffdf9d58baba4e5373ab22016ceac359dd64a0b66f4eac22942ffefed50b4f85f7c2bbe090f0b4b9a2c543abd345576a87bd4ae35fed5845285ffc19721ff527519ba8b5dab08010f84822942ffe1ecd4c6a8245c3c6e161f0b4485bbd1a82089f065c87fd4125a172d339685fbc3bde1db51d6d8d76c2cd209e112a9823ac19d60aeb0b7585fcc10160a0b0f0582fcc3c36089b062d87a2c3c96733b7da8821942ca20d810558b615331ab08a50bff832e560aa0ab705ef85a5c114a17ff0b34abd547bae33f70f6f85cb5acb20af30b4298f9b5eab8e592f3373d563ca60c4b052585fcc10160d4b04558576c3d5645591c3b7ed56111208a50652b715554aa1ec5762a821bc3e0a4b0f0b32bb955f4aa09290f28ae5542fe60c4b28708d82c2c121ff30b3082cc4101628a70f658f084119216a922ee825b411da2e0adcaac794c17e60a2b0455826ac2bb63d6b662a9c2c4436215d90f5c89644156209d313cc829342e66169528987b956114a1e53045882b142c120c4b0bf9822ac135615db0f5c97d744b21fa558f8485e2470020d4b1fb49743b54ab08a50f29832142d626d0f0b3285824198a08c5062585fcc2bb6cc5504e9771561ae2086f762adda2c64f29794e62ac7c241a9616cb3e576d15618021f3b055393194168228c1042c9ea2bf0ab28c135628f083b0ab0801058e85ffc14461dd10f608c47cd21db0558bffa350580aa09570ffa900f380ab08010f8483345df2a8b950b88a85a3df2b08015d0887c239f2b0b1d0f2985e642cba3e017dca65e56ed1608bb05038341c17b2bb94fdcac2e8c13a5bb95865287b15b3021e1935afa95c46cf98b95eb2c82ab4114a16694bd464e5618020889045285ffc3ffe16410f2083444169209e7058b8795c16ae0cd7056bbda543d9af19546a087b5c125a172d065c87fd410ae179713ed827844546588cf8cac22942ffe1e970456878b4165a1ed7042b85e5c15e616852a52920ac13b60d0b474ac252cba1df695845285ffc19722ba3534a79a5615e67e66d34ac22942ffed89506cbad2a43d2e080d75d4a48543dae0af33bc17ca56114a8f150b30b725410ca0a6511518576c2fe60c4b060477256114acc95067b85a150b41cc958652877cc114a0ca54c54859a5242a1f85272c9b394ed861f05051b762579d32740ecc4ac22b53e89e895c78a87e157651c895dd94a3c53112b0ca50ef982ffc4401d095cfa2a3c54107de0958fff87dfc19fe0a7f670a8777b7e2b0ca55212857fc179e1f85055c9a0bb1e2b08a5065285c7412a617ff0fffb38542c4617230f91830cc11ae0ad70bbb823dc189e0b1f0baf85bfc19fe0cb9674cab4543dea080d059fb030417fe1f850b349d9cb5a2b0ca50bffb54542f520ae5570a75456114a0ca5628a87e153c29c5158452832942ffe0bff606082cfd622a16e504f2859a43bea7f32d88ac3295bc2a0b0504c282dbd6c8a5bf704df831b4ab45de158452a78562ffe1669570ac77d4ece5ce158fffa5295302a0845048b82c5c3c6e0d370bfb87dbc183e161f068f8c2c4114a17ff58d2a8855242a089f0579a2303242b0ca50fc2b2993442b08a50652b0054113e1df3535482a14b8724a390bf7822ed03921def0ee697df45416a4158b4d8766c2fe60d0b06258242cba1d9815858e87ffd7fca085d062e87d5c19ae0b770fbb823fc61628404e00ac22942ffe0af353a06ff96114a0b1d0f2985ffc3ffeb1e50bce87e742e061f0304418255c16ae167704bb8247c2efefb410f1f832e4114a17ff71f282bcd27caa74161a264f962f52ad04f1f2c329413fe1df35ef29fddc1949bde58bff827d4f0e24a39160d970e4117617bf0f938e9450392091d0ad682afc11da1dcd2fbe87df42d6a1eb504aa8245410ea23010fba6c796114a17ff0fffac5943ee60af304d282e9410ca0c65053288a8cfea615db05ed87f6c2fe60a0b06858222c18961fcb06058266c11968ae5068b85c5c166ed1a5050f62b9610020b1d62b2b0d95e6ca9ce5067482ba43c9edce50f7082d63b9cb84e5065267396194ad7657c72b539549ca0cdf0fc2bd593a9cb0ca50688ac3942dada4e58652ba39509cb1f8547747e39741ca2a0b6872b2395d1cb1ed7067ba11e391cb0ca52a6b8279d61cb17855664743961a224ea37da0a1a9341cb0801058e85ffc2fca1fe5040a87c5c192e17377da087a7c13ea1ee13cf475d96194a0ae565b2bed94192e9829066f7ed972aca4a39045dbc5e41a2209e7694c72d9794ca1ed76a827cd962ffe1fd10f738775c116e1df5414c70d96194a0ce50f2cbd5955aca1dd747748793b5acbd5650fe887b9d2531f565845ba3ba419bdd565c774a5596574616d7067ba0a638acb1fff0b2b8795c18ee0a770f478317c15febf450bff85fd50531b165fd528c2c4180208890fffbc99414820d11064885a44169209e705f38325c3cae3de76b326d9963beaa424eb32c796594ca1ed7045285a159f8afba5045d85b1cdace17970b3496d7b94cb0ca50b89a9c13e4cb)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x300963c66a3363cb208010f84a953416221711068b8225c11ae16970452832942ffe16696ba085fd4132e87050f169b99c3f2e08fd1bfb85a6c3d36159b0bf98202c3c160a8b05e5856ac2d5616d10b308f79c3b72a8b5493a87ae43fce0ab90f6287865b64a3ac7045d8281c1a0e178737bf877942c2e1fc5716c87b8da2f1a54d845285c7412a6fe4d056e85c8c1146083f0b34b03059c9a0b3f684a9396412760d3b0ee39bb65054a09beff26f3755f49a099b050585d2c6012ce4de2eabe934a92e169b0ecd8f75c2fe60d0b4bc68cfdb0c9bc58d0f177e9366feec5d4dd26c22943ffe8f150f66bf134108a0d17049b833bc143e8cf5059685a158baa549705f77f1363ffe9c4d545a831db389b1fff6626aa2d4183dcc4d845287ffd516a1657062fbee35709a166f0f829059c3efac78cdc26c22942ffe1fff047c92a1c1176177b2932b01342d0a0aff0657a81363bea8350e026c7ffd3f1a0aff20b38240d8f199f8de2ea9525c6fee7f230b4d8766c2fe60d0b4bc6c2a2c1896090b34fb71e363ffef98d06577ee36114a17ff0579821944546f65971ea72e36114a0b1d0bff87ffc2f3a0d0304ab859dc2cfe177f478a87b34115a09ff0579ab636114a17ff0b34877d453e60a5b109498ef3cb1b1fff7a3a832bb8b1bf98d0f2f9525bf31b0801045283294163a17ff0fffbd23415e6962105f287f94102a0c15064b822dc19de1f9f062f85d7d791a082d414682e7cb34e1661046782ae58d1a17af04c2bd5d38d1b08a50412835c4fe56091b068d85c6c2fe6080b06858312c14d60cab05d5858242cca6e3171ac60a362ffe1e2d4e466f2362ffe3ff74e46e1c151e2a1e9f0b3085fd4ab31f48d8fffb123417ca0a97065baf0d414bdc48d845282c743ffec60d067f8795c14ee0a1f062f829fc15fea60d71ea8c23d912a1ecd069682efd92e24b0f5beabdc142c7ebd0d0fb0886c417e61ff3048585fcc10160d0b05c58312c2f56161b0ad58766d461a082506b8a2f542ccae5590b04bb95583b2165cd186e0c3559eabef4c186c2c742b7aedf4de86c7c2411120ca50f298254c3ffe410506258292df7aa17f304058576c15968e0d0b378573c15721ec50f0c9da2c1176177b05038341c1ace0bd935afa95c42fb208c90f1987a44125217b30bc48274c116255dcc706c7c24114a082506b885995dcaa87d4d306f28342ffdc60d8bffac834116e08f7057ba96d42cc28a0d6506c770de9898a0ddce4bc8373dd217fed906c32942e3a09536e0685c8c3e460833056bac0d417fddc0dd6068295c3f3ecfd4d606e9035281ab40d467abefd3681b0ca5727a87b5b281b0c970677a3fd3481b08a5065282c742ffe09a50ee188a8c3d86f4c50aed8776c2fb60a9d0ace8337c2fe6080b0f05bc9d42f360b2b0495836142ffa17af064c8aa031feb0801058ebefd43fca0815066f822b51e2a16612cd37efd6163a98954fa2ab7543cb2b6450f66878b418fe51435bea92c3dc3ea15bd233d8777417baedf52cf08b7a51be9edf58f30886c47d561798c6fac7c24114a17ff2cf08312c1496164b0bf98202c14161dcb0695830ec3d161799052895a1c2ba216d104e18f644c209e1f5da7aab3d57deadeb5545aae8d37deb1f0904528794c2ffe1e6110d882fcc3fe60c0b048585fcc10160a0b06858332c10760bcb059582f6c3b3620fb04e9a73d4154a16250bc4822c42f5a55dd0568824e41a8616c367ca82acb39eb290111dda4f5359eba6c116f49678319eb0cef4c4a8327b69eb0ca5527a8337dc9eb1f85793a693d6194a98950f2cad9142edef70504c2939642e7e093b0f9d85aec105e0d3b045d87aec3bf61e07050387a9c17b2ea34efbac2004114a0ca5058e87ffc11d20ce9057485ba43dd20be70eeb87fdc141e0a8f0f4782e3c189e1d9d4a5abf5d43c9e1df30456a3c55b9ca16610542aa9d5b9120b58febac329512ea98150f168223d72ea1df704c2b15d3eaeb4a87045d85dec1ace3c211100a89d38aeba8b5493aa89d42dedb9758452b8d64104a1dab050585cace4a189758444832949cb2093b0f9d832ec1a7608bb055d8781c2e0e0d870bbd8281c1ace0b071e1082f6444020b850b7b82ae43d8a1e1937bf8d56c2fb215b9046487f24f091aa7586528793c1b0af2758bea822b59129d275b7f9906bb24eb0ca504f2ae75344eb0ca5055c87b14514e4a87045d8281c1a0e178737bf731d6195a1e11478a7d1d6114a1669475a859843dc209e10fb087985d0ea1e0f0f4b82a7d8969e875840082294194a17ff0fffb9ed4130208e905f38775c3fee0a0f054787a3c171e0c4f478a87b34115a1e4f057985a14e9ce0ae5545a79ed62e3a09530fffaced415ba16dd0fe9820cc2ebe0cff478a822b58baa0bfed9dac7ffd5d6ab73576da82f942c1e1f9f062fbd8d59c2a08ad066f7b6d61002f49906c08302c14160bdb1151ba6d42e268234d2dac300411121fff04a08352414ee08ad670a7a6d6a2ce08a50fffb86d414becc85056f85a14f2cde1b58fffa06d58baa0afec0daf1c143d9a9eb5411a77ad7316a0ca4cf5ac22942d0a68a4d75ac797c57463284c75afc2d5ad6a0b8f705a75ad6100208a5058e85ffc3ffef8b50474833a415d216e905f38775c3fee0a0f054787a3c189e90410f07a52d5026a0af30b428f30c3d9a8f153bb38343c2fea1783117d8c99c62c65768ca5ac7bd4101acc890687712d7e932239b46ea7e2d610020b1d671a9f253316b09e56ceaa2253516b0ca50f72b6c947841f0b5c99aa42d5ec6a7c94c85ae82d5c16b1e5f3e4a682d610020b1d5b9a9f2542fca1fe50bafbdcd4153e7e311a2d824d3ee6b17d5639a6dcd618020889052085d24192e9394e39ac7ffcf92a0be5045b8583c19de1f9f062f8337c115ab635689aa1c143d3d9335840082c743ffe09810474833a415d216e905f38775c3fee0a0f054787a3c171e0c4f48208783d726a81350f7a8ab8c4441b935845285ffc15e616851e6187b35a26a0d0f040690c5ba26b17ff0bfa8ab8c1446) (ReplayFast.packedGroup 6 0xca50fc2aca743deaaa9d05e6b3a7413c208a50b34b52a42e5a1ebf4c4e92e2b9d3b0ca50f728f084103ab1c905bd85dec70421661069d822ec10ce0aa714609322c14a5aa9d8fdf824b4860ef85547646ca76114a17ff066887fd413c216693ba5a52747842177b2694822ec3d7e0aa70fe68a305313ace410fdf65276194a849d0fdf824b52951849d85e6a62743d7e172d21aa66277913a1dd105c88e9cb913b0a8b0f4585fcc14160bf3048d82bad0891a09d845285ffc2faa871d0eff82bcd080a1ecd0f168a03c3f7e16850f498336c13b617f3068582fcd1d29871d8456a1013f63b08010f84832957c3a0881054085c441a2e089704abaf4b43efaa1690b4bb2475d23a1df30456a3c542cc208a5065287e15cc6a4e593b9582e5cd9ca1f971048859a42c2e1dcd0f4587c141ae28970f48ec22958f9a17fee48ec5ffc3dea1dc3488eac7342dad911d8652877cc115ab165065287e150051be1d858e8794d7fda179d0b8187c0c2cee091f04af822743d3ae61dcd0e82f7df43a08ad76427e876114a17ff43e6827fb343b0ca50beaa350413fe1df30452832942ffe1ff50b3482784611e0aaf17b18ab4c91961f7d14f982195e0820ab97c0e8f0859c824d29750885efc157e7c45580e7e077b882d7092aca824b42e5a17f30bdf82afc17e6b01d84529232c53e608652e87adf542c9636d11ed06ffb62ffe97ed049b833bc15def341045287bbd19ea16857f2665fb7d1da17d5777682004163a9bed0ff2820554d119bedde968f94c2d36099b0ecd85fcc14160d0b054585d2c1216300913b8afbb3fbdb15f5040087c250bda531158f682ac411621d9906c085e2411aa1e350f5085c345ce585ed840082fc412e22be306c082864112a1dc10f1a85934d4b1b1ed840087c24a6220ab10458836042f120b5112516fbb62ffe1ff526d19ccebdddb08010f84832942ffe1e810418830c42c621f3757d0af4b419ee1f7d1f2982ff43be6169b0f4d8266c2fe6080b050587e141896161b068d82f6d59daca650f7a8fd7dd4228ec975546b3b63ca61ecd049685cb4a6220bb70adb830d4146a0c8d05a6825342d1a087305998be03d1db08010f84a0db43d020831061887cdc156ebd2d0452832956eda0b050b4287c1419ee0a370ef9822b533924e59478a6ddb6194af36d0bf985a6c6fee0cf70ef9822b43f0a8f15272c87cececa208bb0bbda42a3e6db0c4b51b687b351e2a16616cb868db6114a16690b0460db6114a17ff46b682f942d3ec235056f82bcdd3998d6d8452832942ffe9b2d0fbead2b4153ed3450f66857c552da0b050fc2980f50959a96d8452832943cb2926d0bd4857941aca1f650f7287da478423e0d05bd85dec11f6a60d069d822ec3d768cad043382a9c2eced65939f8824b43dbe09df5536834bc104ad26d04376a9b6114ad26d043787c141ae2d46ce936e72b498c9926d8452b09b414caa60ce136c3295195ad6590ef9824b42e5a09df0f6faa6b5275a086f06b8ac1b3a8db1db90697a00d5dcaab7d52587bdc142dbe8e0d0bf98312cb3c20acf39af87bd5f6a9b06d8452859a43b721f09045282c756faa4b0f7222886c43ec21e6105f987fcc2c1617f304058782c17160c4b0bd58586c179615ab0b55858243d7208b10bc48309473d6166572aca8764475593ad847ca0eb46736d981056760eb6194a09650592834bc12a68dad4f56ae6b498c98dad8452859858b5a16693b2f92415d8aa0acee2d6c254ddf02b1ad5cd6c22ec9961d9ad8452859a4961e1664d4d6c22943f4a16a50f82beab3635b15e11ff3824ec1a761dfb04338214c180a16132eb2833633d5b171d3cb78214c180a16130ffc828143db21dfb069d8321c114e292320d27eab61a5ef20d10d8a0c343fe6080b05959c943155b0ca50b8e8254ce3169cad0592878cc2cc6085306028584c52460cd8ce56c5c74cd16b455062c9ba2b195b08a50b42a9533695bbf2d69a2a62543d9a0b2d0f16be2b3095bb1cd44567e2b6114a166935b0a9835639a15bf7856831fb115bb64528a17c2b7215a583115d1b7963215bb6455bea92c3dfe5aa30d0ad77fcb766524104df96c2004163a1fe5040a822954e5a08ad1ffb8337c2d0a08a50b34a19334e5b17ff478a859850e0a1e9f0bfa97963365b0801058eaf4b43fca0815054fa0cb419be08ad478a8598457465e58c196c22959c5a17fede96fef359a5a1fd10f738775d4f99cd2d845285ffc3ffe9e2d0af38275c3fee0a0f054787a3c171e0c4f48208783d925a08ad6896724b6114a17ff478aa44b5a25b87cd0f27644b6114a0ca50b89877cc3f0a4e59793aa672553019e2dc7168355c3ceee298e716c2bcd57998e2d8fffa58b42cae0c7772c6658b6114a17ff65168315c3f6e085f06bfba7542faaea2de7ea82bcd1799ca2d840087c24114a17ff4be6820c418620989049b87cdc2eeef82d067b82bcd1a82afa14216a80b51e2a16610b42b65c5ea8217f5260b87adb085b1ecd293e7e0b6194a17130ef9a20b43d9a08ad77ca82adb105b17ff7fe682add405a1df546d8a4853405b1ef50406bca543d6dffcd865285ffc2faa1ff56be6903343f9aa2a90adb82b948615d7cdc6d8a93932f9b7aab53e679f36193e8478d3e6f3a6482cdc7cd8b6ba1f3615e6b1ccfde6c300411120a410ba482f9df3a9abcd845285a15a7998bcd8aefa6255639acfd4e9e6c5c4dec6a171d04a987ffd1a82e9cd4ce687d741506168306bb87dfc2fbe85cd272c824edb12a5bf7069d9bfcd939985cdec4a96fdda4ea0b2d0b5f66736a2ceb1ccf4e6c32dc1abeb1cce4e6c24fc2d7e0cc71a7b6c736114a1fff0b42b9b3418ae0a8f042f829fc2cfe0d7f0aefa7d143d9a1e2d0596876fc117e5bf7520a8dfdbcd9b0b1d0f2985ffc3ffecccd0fce85c0c3e060957048f8257c2dfe177f05efb0b343bfaf5450f66ab633859b43e15e66ab4156d91bccdfaa287b3477ee64450b30b2e33999bd4cd0af38783dbeea09f6ea66c7ffd519a16570eefb17543efa37f704cd8282c2e96))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd93d057f82bcca682b1ccec9ec22942ffe1713048185ab419a20cb90b34af4b54c1a1fff0657822942ffec78d0f82a8133bc7b08a50bff87ffc195e1f393c87638f6114a17ff6f6e822942ffee6dd045285ffdb47a1f1f3dc4b2173b47b0ca557ee85f55cfba1df3049685cb4114a0ca5058e8794c2ffe1f85461e85c0c3e0616ff044e87a74155e1f39730e630f6114a17ff781eae0f537dae9d50f9c8f94c3e5eb8410b976e0f6114a17ff043f826fd70823e53065caf4b3e07b08a50b8e8254c2f4a1fa5642eaf4b42e461f230651821fc137e25f325596bf76114a17ff1858b2174107e08ad43e682ffbcfbb8d4105ff9230590b987dd8fff8340c1aae1e5f0f7facf743efdabddcb2c89dc42d4a0c857ef66cf76114a17ff065caf4b42cd29e410bef822b4165a15ff715285afbdbbbeedd5aee8797c3dfed2dcfaeec32e5e2b9b5dd845285ffd0bbae5dd8b078293c9c62f35cc2eef6774116e1f77696e767763ffef1dd047f8317da5b9c9dd8452a4b742ffdf1dd845285ffd7dbadedd60ee8588da5b9c1dd845285ffc1972c85cdf6ec335d8db9dedd8baf9d18590b9eedd845285ffc3ffe0d110f738779c2cae0d57736ec235cfa62c85ce36ec22942ffe1fff696e8325c116e160f0fcf8317c3cbe175f3a30af873a5bb3de7516e64b7611720bfd5e9668b7661620b1d0f2987ffde6bab4dd6a6e8340c2e061f0305ab825dda6b9b4dd8f3fbc573a9bb1fff426e829ddd1bacb5d057b613763ffec8dd0fbfba37596ba15fef46ec32943be68b5ce46ec329412a617ff0fffa5d7516ba1df304f985bcc19fe1e57050f8297c3c660d67045d87cede6821fff704a939643bbd975d845285ffc3ffeeb5d0f2b82bfc15e68d410b42b3333d6bbcb5d0f6bb9f3396bbb6650bff62d762e26b35cf9aec5e3de931b35d95d1bf573a6bb091f04af85bfc113a1e9d730e85dfbfabb171d04a9aa57411ba0d03054187a0c2eae0d774aaea85042fbd955d865282f3d7e2a0ab90f62878649cb21fd9049d834ec3c0da95df8ae822942cd2a15cf8aec7ffc14ae0877053f835fd90b9a15d8fffa7974152e0cb7052f8237df6399e5d8fffa597415ae08f70b7f833fd42828a35041f65977e4ba9e41058e8794c3ffe17030f8182d5c12ee091f044e87a75343a177ef92ec7ffdf0babc5d412eaf8742efec8950eef6097616aec8950f4b6f176114a1f05662ebec7416aee45ce62ec7ffc3cae0a1f704a859bc873e1ddef22efec743d2e8f1543e2ba6a3f0bb09770b5bbd3151e2a16614506830db90bbef9d062b87edc151e1f9f042f859fc12febd2d5fce89b6cb625bf9d845285ffdd45a15def7cec2004114a0ca576ce826042bce09d70ffb8283c1b1e084f48208783d473a939d0b89877cc115af275478a87c149cb26ce50efb64e76114ad12d0bff68e76114a0ca50bff82c143f0a1e4f0579b9b33db3b0ca5058e8794df63a085d0f118248c1a460ad30fab82ddc2e3e1f5f05a9a82743fbe8d410eff877cc2be2) (ReplayFast.packedGroup 4 0x1ee50bb48f0847c1a0b7b0bbd823ec9a520d3b045d87aec3bde1dfb043382a9c2ece1fcd1460b39042fde38b3047585bac2fe61e0b05f98792cba1ec47d8f82876bd155a4c64dc3ec229540fa5f7d049685cb4716608eb0b3485fcc17e64bad0432913b340fb1ecd477482f3547c1ffbd8bea8329598eafbbd6bde8227c115a1df30fc2b17851e29d7bd845285ffc2e260af349de8dfdddb79fbbd8452832942ffe17a9057287b947842177b065c822ecb6ceba4cc9dec5a6c2fe60a6b045285a14114a17ff065c859a47635edbd845285ffdcb7a1ecd257c827bc197217f52641796f6114a17ff2fbe82cb43c5a1def0bf785a141972d9acd4dec22942ffeeddd0f66a46f43bcee5dcc8dec3004111208a50bff87ffd317a0a41068885d24192e1e5705ab85d5c19ae93954a5e87a5d93ba8d410f7e833f47ca61ed70b4d87a6c13361d9b049685cb42fe6080b05058342c10ae179705858312c139608eb0b0d87c2c3d960bcb068d85d2c1216b8411804aaf73297b08a5045682cb43c5a1ed70bcb8215c2d0a8f3ccc5ec22943ffe973d0f73822dc14ee09770fbbb5cf4115a0b2d0f1682bdc3b6e17b70b42822942ffe5aa55e96a3cf66fee1d9b3db0be3e3ae7b9e410b5b65cf6114a17ff439e879fdebb9873d845285ffc3ffe8b3d052f8357c11be28a3642e62cf6114a17ff0fffa1f75067a1623047f91d9590b9833d8fffa38f42efe0cff0b2b8317c194a1fff6f1e8777c7bce6339045285ffc3ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8a50bff87ffd99fa1fd106c48279c2bae0c770f3b85ddcd0c2c85ce67ec7c24114a0ca50f2985ffc3ffea9bd042283114148a1645048b82c5c1a6e080f0fb7823bc103e0c1f0b0f8787c1a3e0b1f0b4487d4dff7a16ef46a08227c3be654610452832942ffece7d0fbe87bf417fa3e530fc285a6c3b3617f3068582a2c1896161b0f8d82d6c1216f97d06b287d943dca17690fb48f0847c1a0b7b0bbd823ec9a52ce4113b8834ec11761ebb0ef785fbc3bf60867055385d9d88fafb50fcbec2004114a17ff0ffa8ad8540fa1669399d9c2ac3ba20c850fd1a05f42e5a3ab30ef7605f6194a8a114774beaa41572884106b18e34b9cfb0ca50bff879643f0a0cd10ffa9076c114a0ca55c3e835943eca) (ReplayFast.packedGroup 0 0x45285ffc3ffeb2fd047482f9c3bae17f70f4782e3c189e2387642e6cbf63e12))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 79, 90, 169, 174, 181, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 169 ||| 2 ^ 174 ||| 2 ^ 181 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h44, h79, h90, h169, h174, h181, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b45 b84 b87 b90 b103
