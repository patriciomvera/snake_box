import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 738254851))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 22541129293829) (leaf 22541666230281))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (leaf 118482109776547054372307076))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 1204243) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 1237015)) (.fork (leaf 47830836387863) (leaf 47830433718279))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1253401)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 101715094446217) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (leaf 3959660571))) (.fork (.fork (leaf 3959676955) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 12550660251)) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1302559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 52231030431771)) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749201) (leaf 35736342732817)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 29140078338053) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 33538124898317) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 95119232770189) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027))) (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 106114751783085)) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64325524299813)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 65425170161703)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322663) (leaf 135802505322647)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 1515577) (leaf 35737953558569))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117023) (leaf 4362592317)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543137)) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127008023044231) (leaf 137221566992417901034094726))) (.fork (.fork (leaf 128107668906181) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 114912724033677)) (.fork (leaf 130306960629957) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (.fork (leaf 1695823) (leaf 100949364644899552838074382)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 131406606491851))))) (.fork (.fork (.fork (leaf 131406606491847) (leaf 101553901350691461298487368)) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 132506252353743) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 119311307530389) (leaf 117112149942421))) (.fork (.fork (leaf 134705007239381) (leaf 121510330671253)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 118211661586583) (leaf 135804116066455))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626072629275)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 105181121531399715726983244)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 69825364418639) (leaf 123710025162959)))))) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (.fork (leaf 140202833862815) (leaf 122609976598687)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (.fork (leaf 226) (leaf 7181475939)) (.fork (leaf 7181492323) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031205) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 57731273482279) (leaf 65427854876711))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 131407143526599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 1908841) (leaf 66527500754985)) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915977) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216616)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 110016824881924623630630988))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 1957999)) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 131407143362735))) (.fork (.fork (leaf 140203773255855) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 132507192074417) (leaf 149916247450677025093320880))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 139104933028069)))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (leaf 70926621139049))) (.fork (.fork (leaf 70926621122665) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (.fork (leaf 122) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833403) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 69827243728959))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 2105473) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4227353)) (.fork (leaf 4325657) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4292893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (leaf 4210995))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4292939) (.fork (leaf 4292943) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4260177) (leaf 4292945)) (.fork (leaf 4227417) (leaf 4325721))) (.fork (.fork (leaf 4227421) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227433)) (.fork (leaf 4276585) (leaf 4227437))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4292975) (leaf 4227449)))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4211067) (leaf 4243835))) (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 4473225) (leaf 4505993))) (.fork (.fork (leaf 4538761) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4424089) (leaf 4473241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4555181) (leaf 4456879)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4440509) (leaf 4424129))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4407751) (leaf 4456903)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4538829) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4473303)) (.fork (leaf 4456927) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4424165))) (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4555241) (leaf 4456943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 1204235) (leaf 1138707))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825564750)) (.fork (leaf 14362435670) (leaf 745483))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))))) (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (leaf 1597587))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362501206)))))) (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (leaf 1794195))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (leaf 1990675))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (leaf 1532067))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 14362632278))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (leaf 1335403))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 16308830248)) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 117659287601196) (leaf 11543470124))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 16308863020))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 11677687854)) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (.fork (leaf 11677818926) (leaf 131953073193006)) (.fork (leaf 16308879406) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 123157382692916) (leaf 131953475846196))) (.fork (.fork (leaf 16308928564) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (leaf 14362828886))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14362894422) (leaf 745539))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))))) (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (leaf 113263388508236))) (.fork (.fork (leaf 117661435084876) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (.fork (leaf 136353133035596) (leaf 123159127523406)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 14698594390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 15772336214)) (.fork (leaf 131955757547606) (leaf 16309207126))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (leaf 1990747))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))))) (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (.fork (leaf 136355548954736) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccd1938c22c444e31f311e38c283458e30df11a38c28243ee124718fff8e1c63f9e2871844f8c1c6133e2071862f8fec619ea2fb19c708dec6412227b196c88eec67f4209e895d8c7ffc67630bf511d8c29847b6330b116d8c357c6b630b5f12d8c3b7c73630c2f14d8c954463630a8b10d8c364c7d630bb31758c24e46d630c511358c22c4756317cb1558c7f2c65630c4b1158c252c796309bb1658c356c69630acd1258c333471630c8d1458c7f8c18c530b184e6882c655223f3186258bcc61456373184dd89cc672623b318bfe8acc610063331844688cc61aca3d318b9a8b4c6159a35318fcd894c61496095a9c98c2ac4526338311898c954442630a8b1f18c364c5c630bb31b18c24e44c630c511d18c22c454631fcb1918c252c446309eb1e18c356c586336611a18cf40448630a0d05664e0c6101a283186978c0c64122203196c8827a27fa30ddd04e64bf46111a37d1849d89f4649820acc9de8c276457a30b3d19e8cbc041df923d184008f7461d9a2dd185d68d746139225d18fe68e746120229d185768c74619da21d18708829627da30ecd1768c34746da30b1d0fe649b461d9a3ad1875f8ab4618ee32d192a888b461a3a3cd1858e8b3465e42098a9a68c28e449a30e391c68c2d2451a30c511868c37a441a308b11fa8c2eac5ea30d4b04154dd4651220efc93a8c37cc76a31ff315a8c364c66a30a5311a8c2ecc7aa30db316a8c5f64147135518590829024aa332a104914e54612960e2a94a8c3aac62a30c4b04dd4854615623e5185158b946137636519e80899461ab63a5184a58a9463f9632518f988894611623c5186e88b1461aa21f709a28c312c48a3093d1c28c28f450a309bb15d04c146139a205199b08fe461bd22f9184f48de46169627918fe48ee4617522b918ba58ce4615b60aac91c8c202c7b23095307294b646492209cc9ac8c29bc4b230bf51cc8c298453230f1518c8caa4443230e1b1f48c312c5d23094b1b48c28ac4d2309bb1d48c356c7a012a91860d8ca461cb62291861d8f246152a2c9185668d246172a0efc9248cb104712339811448c28f46123081d055648246442209cc9f88c27345e230bff1b88c5ffc4e231fff1d88c219456230e071988c2a9c46230d971e88c373c5a230e6f1a88c23bc4a230eef1c88c2fbc5223081f1888c387c42231f371f08c2d3c5c231f8f1b08c5f544c230e931d08c3764542338e11908ccd8444230eab1e08c36ac582336e11a08c312c4823094b1c08c7d6c50230e3b1808c3bf440230a3d1ff0c2ef415592fe1877e8df86127a27e1843e8318a77c30a3d15f0c5ef4155933e1863188f86155a3de185dd8b78612960cda9af0c30044bc309cd1cf0c292453c30e9718f0c275c43c30c371f70c8e845dc31fe31b70c3aac4dc30dab1d70c312c55c3094b1970c26ec45c30e3b1e70c318c59c3093d077e4d3861dfa24e1963085e5271c309cd1470c392c61c30b4b1070c84047ec3094b17b0c5d2c6ec30a3d13b0c24f44f413b6184808ad861dc217b099b0cfe8446c3286106004f58670c23fa096b0c30046ac309cd12b0c292472c30dc714b0ca6844741316184008858619623e6186b08b98616c20c909b30c2ac44cc30d051d30c2c143f492a61849e8c9861d1a2261877e8f18618aa2c619be0828ea68c30e6d0556491861a2217b09c30c312c1095286186f48c18613d220618be48e6827f430c0117d0c36846f431fa1052049e8617763ba1856d8ae86155a33a185de8318a47430c011ed0c27345b430e491ad0c205c4b430dd906744e6861b520a4094d0c2ac463430eab10d0c36ac7d430c4b1750c252c6d430a2b1350c356c73813aa1846485da255430dc905204ca861c2630c09150c384412013ca184008b2861d9a34a18fc989286146638a18bf98a286120230a18bb4882861d921fcc9f90c378c18c52f218fe68dc8610a617f29390c2c0c1c713b219da0820ca56430d65078a4cc861d1a23218b9e8f486119a2d218bca8d4866f82095a9290c333472431f311490c356c6243094b0fe54848618960e5a9f10c33345c432a2105114d8861266262184598e88617d217989510c356c6443094b065d4888619623c218fa98b0861ba624209a10c37842f6124218bd88e0861bc20c909410c3354152130218510829024043082905564ff0613d22fc18fa0833a26f830a4b054d49f0615623bc18fad8af0619b633c1862588f0612963dc1872d8b7061c5639c09ae0c214c1ba525c19f6082732738338c10fb84a706145631c18625887061cb634c09f60c7eb45d83086d06714db06180226c1863089d0275830a2b1560c38ac65830c4b1160c252c79830eab1660c392c418134c1844685d3249830d4b05ad4e306131228c184c6823326183091305514830618023f4186748bd0613d237418fa089d062f420a409da0c364c10e52b4186c18338a66830e8d063148d061d5a1fcc9ea0c2ac45a831fff1aa0c221c4a8317a70fb84e5067c822941845b8c506102e21419fc0832da7c8309cd1720c25746c831f9d1320c5e5c74830a6f05564a9061002324185ff889061bae3c41840f8240258832f011a20ce60448832081077e4e10617fe284186b48c1061cd220418fbc83c727f0309cd17c0c5e746f030a9d055649e0617fe3b818fff8ae0613b2338186ec88e0612ee3d81859b8b60616323581870c8960611921fdc9cc0c7d6c53030cdb18c0c312c4303094b1f40c396c5d030e2b1b40c2eec7a01268184008ea0619622a818bff8ca063eae228185978f2061dde2c81849f8d2062f62248184808e2061ba62881842987e4a61030a430fe648206139a3f01874e8f0025e030c3b1b80c24ec4e030c4b1d80c352c56030a2b1980c26ec46030b5b1e80c2ac45a030ccd1a80c2b344a030e8d1c80c263452030c631880c25343ee1210184e68f80610962e0185a58d806189626018ba58e80618762a01856d8c8061dfa220184f68f0063f3a0aac9600c200468030cb11200c264c70030ed31400c240460030ecf1000c7dbc2f61) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d1adcc364c4b7308531cdcc2ab453731f7718dcc2ccc43730e731f5cc374c5d731fbd1b5cc32144d7317491d5cc343c55730e25195cc3c6445731f451a104f2e63ffe089e965cc21a4497134b985fa85f3a49730c011c5cc273451730bff185cc7ffc41732c391f9cc31945e730a651b9cc32b44e7309071d9cc2f3c5673096f199cc2bbc46731fef1e9cc307c5a730d1f1a9cc32044a730a2d1c9cc376452730cf5189ccbc04427330191f1cc3bf45c730b3d1b1cc29bc4c730a611d1cc2c5454730de9191cc286c44730d291e1cc292c11552c3986008d0e61562243985ff8e0e63ffe28399e6c8c0e6170220398fb08ff6619c22fd986b88df6616e227d984438ef66148e2bd984a38cf663e8e23d986ec8f76654c22dd9867a8d766111a29d892ecc356c73b32e9906664a766139a31d98566887661cb63ed984ad8bb66189636d9852589b663eb63ad984dd8ab66153632d9863188b6640220c549e6cc300459b30ab11a6cc2ffc49b31fff1c6cceba451b32a59186cc3abc41b30abf1facc337c5eb30cf51bacce1644eb30e5b1dacc356c56b30c4b19acc252c46b3084b1eacc28ac5ab31fcb1aaccfe844ab308b11cacc7cc452b30b5118acc7d4442b31f711f2cc274414812e598fb88d96618c6265986958e9662e961fba952cc376464b33c59112ccff4450b13c598fff8b1661dbe3459867a891664d323859844682b3250b30c01182cc2ac440b31fff1fccc33d45f3326991bccc33344f330acd1dccc38345733088d19ccc30bc473330191ecccdc645b333fa11accc27a44b330de91ccccba645333094b18ccc7f2c433308b11f4ccfc643e612e99871d8da66177623e8934cc300475330e5b154cc356c65330c4b114cc252c7933084b164cc7f2c69330dab124ccfe84713308b1144cc7cc4613309e9104cc37a47e330ec1178cc348414813719842589c661c963b1990808ac661896331984a588c661cb63d1985dd8b466199a351996f882b324a330cb11c8cc3b3452330923188cc2ffc42331fff1f0cc38945c3309391b0cc9d444c330b451d0cc351454331745190cc5ec4443317e91e0cc2a8c58330cf11a0cc23c448330e631c0cc3864503309ad041e4c0661d56201986d58ffa618962fe984a58dfa6137627e986ad8efa61c762be986668cfa6159a23e996f883bf27bd336e116f4ce3844f6135e985a285ec24bd30eeb1cf4c27ac53d30c4b18f4c252c43d3084b1f74c36ac4dd12ee990488dba671c226e99fd0837a275d30c011574c2ac465d309cd1174c2ffc79d31fff1674c29244ad134e98600893a6156238e984e68a3a617fe30e98fff883a62f8a3f6984128bda61d86376984e189da667923b699a148ada650523369843488da64f523d6997548b5a6149235698bbd895a61d2e3969842b8a5a62eae316984eb885a617ae3e69861b8b9a64742366986ec899a613563a6986d58a9a66dc232699af0889a614963c6984a58b1a61d4634698409891a65ac2386985758a1a613d63069871d881a63f623fa98fd28bea61dfa37a9859e839124f530c011dd4c273457530bff19d4c7ffc47530c651ed4c29945b5309071ad4c2f3c4b53096f1cd4c2bbc53531fef18d4c307c43530d1f1f54c37646b212ea986008daa6156226a985ff8eaa63ffe2aa999648caa63ec222a986708f2a61ae22ca985b88d2a6110e24a986c38e2a6148e28a984a38c2a63e8e20a992a88fca61bb22f2985458dca61d16272984c58eca641222b2995308cca61b2623298bc98f4a610a62d2985d98d4a618e6252984d98e4a6160e292985fa8c4a614c221299a688f8a655222e2984f48d8a62fb2262986258e8a616522a2984dd8c8a61b72222986318f0a619a22c298ff18948268531ffb1214c2a5c705309cf19644a0a6779230299be4880a665923fc9847d8bf261b0e33f09be4c205c4f930b5719f84ef2619de2bc999f8822da6793080111e4c32c47b930db116e4c2ec46b930a0112e4c38047393255114e4c2a2c6393098b10e4c364c7d9308531764c354c6d930b531364c5fcc759331611564cfb44134132c9865888b2612463cc9861a8b3267fa234c99af8893266fe238c9867a8a3265a9230c98702883261d623f49859b8bd267da2374986f989d261b263b4984698ad2617663349851c88d261c723d498664839425a9326d11aa4c7ffc4a9339091ca4c276452930ed918a4c9a2442930a8b1f24c3a2c5c93098b1b24c364c4c9317931d24c214c54930bb31924c32cc44931f931e24c5fcc58933ed11a24c2adc48930db71c24c32dc509309371824c34dc4093088d1fc4c35945f1323d11bc4c2b344f1309391dc4c396c5713095b19c4c356c47130c511ec4c312c5b130a4b1ac4c252c4b130d9b1cc4c7e6c53131fcb18c4c386c43131f351f44c5cc45d130b151b44c2ad4106926898fff8ea264aa22a8986af8ca26136e2289877b8f226191e2c8984468d2261a3a2489858e8e2267da228898ba48c226159a2089874f8fc261be62f0993a88dc261ab6270986b28ec261b262b098b948cc261296230984198f42618162d09870d8d42670822509845082a52721309cd1484c7ffc621322091084cfb447c1317f31704c214c6c13098b1304c95447413080d1504c34bc6413380906af48826139a3c098fff8b0262e6e3409855b890261b6e380984468a02673023009978088026159a3ff1877e8bfc668a20e5a9bf8c2ffc4fe30aaf1df8c32fc57e3087719f8c954447e33ed11ef8cdc8413152df18bb18a2c26be31fff12f8cabc473e30dd914f8cbdc463e3247110f8c20147de3082f1778c24bc6de30daf1378c2fd475e30a6118184abc617fe32f18fff88bc619be3cf18fcf8b3c619ea34f18446893c61aca38f185308a3c6159a30f1854a883c61ab63f7184a58386a5ee30ab11bb8c37644ee324711db8c2fd456e30a6119b8caec446e30b491eb8c37a45ae30eab1ab8c36ac4ae30bab1cb8c312c52e3094b18b8c352c42e30a2b1f38c27ac5ce30d5b1b38c20ac4ce336611d38c2b3454e3) (ReplayFast.packedGroup 6 0x28b58fa28c2d62f6220b586f08fcd6196e2f3584918dcd62ffe27358fff8ecd669aa2b359b1a8ccd61546233585458f4d613162d3586c98d4d610a625358be98e4d61766293584f98c4d61366213585788f8d62fb22e35939083c326c6b0c01131ac240c746b27d5151ac2bc4646b0b0d111ac2b34786b0e5b161ac356c686b38d5121ac3594706b0c4b141ac252c606b1f51101ac212c7fab0e1b17eac29046fab0ba1054a49f562fa63bd58fe98af561b2633d5842988f561d663dd58fd98b7562fb20e389aeac38944bab0e731ceac25cc53ab0d9318eac5e4c43ab09931f6ac22cc5dab0df31b6ac2a2c4dab17b31d6ac242c55ab23d1196ac32dc45ab3b551e6ac240c59ab09391a6ac314449ab38591c6ac300451ab0e5b186ac356c41ab0c4b1faac252c5eab084b1baac7f2c4eab367904584ed561d9a2b5584918cd5617fe23558fff8f55615462d5585718d55652aa2555878c8e556135a1fdc94aac200462ab0c0110aac32c47cab0ae1172ac37846cab09e1132ac5ec474ab0901152ac7fc464ab17c1112acee5478ab0c63162ac3a3468ab093d122ac2b3470ab0e5b142ac256c60ab0c4b102ac292c7f2b084b17cac2a6c6f2b0a4113cac5d941ca93b9585588ae56137633958fdd88e5618963d958ba58b6561cb6359586958c7e24b2b098d0fb84e6561962299584918c6561a3a2195858e8fa567da22e9586f98da5617e626958bf98ea563fe62a9584058ca561b2622958bc98f25610a62c9585298d25612a6249585a98e2561066289585998c2561766209587398fc563ee62f1586058dc561c16271585c58ec5619662b1586e98cc561a66231584c58f4561b662d1587298d456722a25159fe28c052722b0801148ac248c622b0bff108ac7ffc7c2b0e87170ac348c6c2b0c8f130ac3bdc742b1fdd150ac3214642b1749110ac2464782b0e25160ac3c64682b0d99120ac2784702b3841140ac32841201301586588805612463fe585ff8bf962ffe37e58fff89f966dca3be585428af961d0a33e586e288f96190a3de585518b79619f635e5873b897962f6239e585f48a7961a2231e58bcc8879618b23ee585348bb961d7a28209b72c2ffc4dcb1fff1d72c389455cb28e51972c7f7445cb083d1e72c240c59cb17491a72c946449cb27511c72c35141df528e584008c396196220e593b28fd961ac22f658bb08dd9616320cfa93b2c32c476cb092315b2c8a1466cb0e7711b2c35147acb1f4516b2c23146acb17d912b2c5ec472cb0aa314b2c240c62cb0e6310b2c33c41c713e6586008b996139a366586328999614ca3a6584838a996179e3ba49932c7ffc44cb0cf51e32cd69458cb28651a32c2f3c48cb096f1c32cc194116d286591928e9e260cb0c011032c27347f4b2da517d2c31946f4b0a6513d2c241c774b1fef15d2c347c674b0a6f11d2c2c547b4b2191060d4b696424a3a789ad2c2ac44b4b1fff1cd2c2834534b086318d2c21c4434b09a31f52c2d7c5d4b0db71b52c2b344d4b3ed11d52c256c554b0b5b1952c5d6c454b0df31e52c292c594b0d4b1a52c5d2c494b0d931c52c2bac514b093b1852c2fac414b0e731f92c3bf45e4b0b3d1b92c39144e4b09f71d92c7e94564b0c851992c25141c4923258fff8f496424a2d258fdb8d4962e6e2525855b8e49618ee2925847d8c496102e37789092c32c47c4b09231712cfb446c4b0df31312c2fcc744b17f31512c364c644b17931112c214c784b0b331612c39cc684b0b8b1212c32cc704b0dd31412c34cc604b098b1012cdf147f8b0c0517e2c28141c4937c5855889f163ffe3bc592428af161abe33c5846f88f161dbe3dc587838b71610ae35c58617897166e8a39c5877e8a716187631c5849d8871618963ec586a58bb16145636c584dd89b161bd63ac585ad8ab16199a32c5856688b16518a3cc58fd28b3161c1234c58609893167a8238c586c68318a518b0ab11862c238c418b17f11fa2c318c5e8b094d1ea04dd162fba274586588ed16139a2b4584918cd163ffe2345865e8f516708a2d4585428d5161d0a254586e28e516190a29458bd88c5161546214585f48f91611ee2e4585718d9161a7a2645871e8e91618c62a4585dd8c91612962245866d8f116155a2c458fde8d116161e2445868883162708b09cd1422c248c608b1fff1022c38947f0b228517c2c23dc6f0b0d3d13c2c38f4770b298515c2c2a8c670b090311c2c398c7b0b0b0d16c2c2b346b0b0e5b12c2c312c730b1f5b14284a616139a31858fff8861615c63e8584628ba1618c63685858789a1617763a858fde8aa1612963285866d82ab2450b0cb11e42c5d24590b09191a42c97e41e31248597828e2167fa228859e028c2161b0e208585ab8fc161d7e37789782c27346e0b0e971382c32bc760b17af1582cd984660b0eeb1182c27ac7a0b0deb1682c2fac6a0b0c4b1282c252c720b0d4b1482c5d2c620b1f5b1082c386c7c0b093b1702c5d6c6c0b0efd1302c2b34740b0a3d1502c2e54640b0aad1102c7fb416293c0586008b0167fa23405940289016170238058fa388be2500b0cb11802ce7e4400b0d7b1ffcc30dc5ff32f011bfcc3bf44ff317dd1dfcc2cf457f30a1719fcc321447f317491efcc24645bf30f191afcc38944bf322b90bf44e7e6139a29f99d988dde263f31f7110fcc263415993ef986258bbe6129636f9842589be61c363af985208abe610c232f98bb282a5245f30c011e7cc2ac459f337791a7cc7d8449f30ce1187c4e3e61cd628f98525828ea61f3088d107cc35947ef30acd17bccd4843f293779860089de6139a3b7997808ade673023379877e88de6147a3d79849e8b5e6155a357985de895e618c6397984dd8a5e6177631798625885e612963e7995488b9e61c96367985d0899e610c20a409d3cc32c454f309cd193cc5f3c44f30e9f1e3ccf2e458f3099f1a3cc317c48f30cb71c3cc7f3c50f31797183cc341c40f3179f1fdcc2c1c5f7339811bdccbc044f733ed11ddcc3bf457730df319dcc5fcc477317dd1edcc28f45b73))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e3d84ef8d8f65cba263d986e8e8f61db22a3d981e8227a647b09bb111ec32ec787b0b5b161ec388c687b0a23121ec3334707b0acd141ec2f8c6c39303d96ee880f61cb63fdd86ad8bf76189637dd84a589f7613763bdd865d8af761c4633dd851188f767e423ddd87818c2725bbb0ccd1aeec2b344bbb31dd1ceec252c53bb0bbb1c584c776139a21dd870d8fb7619762edd87118db76144626dd86b18eb7617c62add86318cb761b7622dd85258f3763fb62cdd984e8d3762fda24dd86be8e3761ada28dd846a82c5261bb09cd106ece2747ebb094b17aec32ec6ebb0e2313aeccd7476bb0efd15aec39b46139335d855888d7614763d5d849d8b5764e3a355d8525895761a96395d85b18a57615d6315d85ad885761c8a3e5d8bf882b325cbb0ab11b2ec27644cbb389d1d2ec252c54bb0cbb192ec388c44bb2b9d1e2ec30ec58bb093b1a2ec9c7448bb0c4b1c2ec352c50bb0845182ec2d8c40bb0a2b1fcec26ec5f3b0b5b1bcec7dc44f3b0c631dcec253419992b9d877e8ce761c7a309c91cec2ffc7b3b1fff16cec22146b3b0a8512cec3a14733b0c8514cec9874633b0b5f10cec237c7d3b0cdf174ec3b7c6d3b0857134ec30bc753b09df154ec23dc653b09d9114ec9c74793b0efd164ec38f4693b309d124ec252c713b0d5b144ec97641599309d84e68827619b63f1d865d8bc76155a371d8bf68288a4e3b0c3b1d8ec38ec563b093b198ec312c463b094b1e8ec352c5a3b09bb1a8ec32ec4a3b0deb1c8ec2d6c523b0e23188ec7e94423b0ccd1f0ec2b345c3b0c131b0ec358c18c5261d85ff8e87646da2a1d98f68c8764bda221d93f68f076703a1f9e960ec292c683b0c7b120ec220c19c5381d9fe88a076403a301d97b687dda403b0e3b1ff6cbc045fdb094b1bf6c32ec435927ed85ff8efb61d5e2bed86bb8cfb613b223ed859e8f7b66cc22ded877e8d7b65cda0dea92f6cb3b473db0e9714f6c34bc6cd931ed8600887b615623eed85ff8bbb63ec236ed847089bb6128e3aed857d8abb613b232ed859e88bb61dfa3ced9c7c83a6259db0bff1a76ca3b449db0bd71c76c32fc6cd928ed9fe88c3b64eda20ed861b8fdb677a20a1697b6c27646edb0b3d077e49db66cda3b6d875f8adb61dee336d84ec8dde246db0ab11eb6c2ffc5adb0a0d1ab6c2afc4adb09f71cb6c2b3452db09d918b6c2cf442db0b5b1f36c3bf45cdb0d4b049d4d9b61562266d9d968e9b618e22a6d8ff88c9b670b2226d86588f1b612462c6d85ff8d1b61cb6246d86ad8e1b61896286d84a58c1b63eb6206d84dd8feb619762fad90d68deb6635a27ad87238eeb616fe2bad84ff8ceb62f6223ad87118f6b617a62dad84a98d6b61b1625ad85518e6b615c629ad84418318a635b3fd11b56486b6139a3ead8bfe8bab61c460dfe9b56c32c44d5b09cd1d56c248c555b37791956c2764455b080f1e56c33ec595b0e231a56c288c495b17b11c56c2f4c515b09531856c362c415b0aa31f96c2b8c5e5b0c631b96c3c0c4e5b17ed05564ecb6485a2b2d9e968ccb65e0a232d84ec835da7a5b0c011696c2ac46a5b088d1296c2b34725b0e5b1496c356c625b38d51096c312c7c5b094b1716c212c6c5b0a2b1316c7f2c745b0e1b1516c7dc4645b09511116c2904785b0ba11616c3254685b0b210f98490b617fe382d877f8a0b61d5e302d85bf880b613fe3fcd8bfb8bf36772a37cd9cc089f36439a3bcd86318af36739a33cd866688f367a023dcd85f18b736145635cd85118973618961f3a9ce6c9234156129cd85d08c73616ca0a9490e6c30047d9b0ab11766c27346d9b0e8d1366c22f4759b0acd1566c396c659b095b1166c356c799b38d51666c312c699b0a4b1266c252c719b084b1466c28ac619b0c7b1066c386c7e9b1f7117a6c338c6e9b095113a6c3c0c769b0a4115a6c2ab4669b0ba111a6c7f9419293d4d86588b5361562354d84918953617fe394d8fff8a53616f2314d9a748853659723e4d9efa8b9361dfe364d872389936128e3a4d85eb8a936155e324d875788936183e3c4d865f8b136157e344d85bf8913619be384d843b8a136163a304d9f68881363f3e3f8d86f98be362fe6378d840589e3617ea3b8d86c98ae3610a6338d84a988e3616663d8d85d98b6361ce6358d8705896361716398d86e98a6361a66318d84c5886361ca63e8d9f868ba36150a368d874289a362f623a8d85518aa363fe2328d857188a36772a3c8d86318b2361d1a348d8566892361cb6388d9c6a8a2361896308d85158823616a21f709f86c248c5e1b0bff1b86c7ffc4e1b0e251d86c2514561b37f51986c20f4461b17f71e86c88345a1b0aa31a86c2b8c4a1b08c51c86c363c521b0cd91886ce164421b0e5b1f06c5d6c5c1b0c4b1b06c5d2c4c1b09bb1d06c2fac541b0c631906c31143f49220d86008f03612062c0d928c8d0361cc6240d86648e036161a280d95208c036159a200d8be08ffd61cb62ff59f7c8356a6feb0bff13fac7ffc77eb174915fac8a1467eb251911fac240c3fb93df58fff8b7d664ca35f584ec897d61db239f59cca8a7d63f6e31f58b9b887d6156e3ef584db8bbd61b6e36f5863b89bd6116e3af5847d8abd6102e32f5859b88bd63ef63cf5849b8b3d61a6e34f58642893d619ea38f586588a3d6124630f590ba883d6596a3f7585998bdd62e66377586c989dd62f263b7585458add612e63375871288dd6196e3d7584628b5d61a8a35758fa2895d6154639758bd88a5d61bc231759a6a8d8d242eb08011f3ac3b345ceb09231b3ac2ffc4ceb0ed31d3ac274c54eb0dd3193ac2f4c44eb0d931e3ac5e4c58eb08531a3ac254c48eb0bb31c3ac39cc50eb0c0b183ac2e2c40eb0cb31fdac7e4c5f6b09b31bdac362c4f6b0e251ddac2314576b0d4519dac32dc476b0aa31edac5f645b6b09031adac38e44b6b0a391cdac3144536b0bad18dac2724436b38d51f5ac22745d6b09011b5ac2b344d6b0aed1d5ac33b4556b0e11195ac2c34456b08591e5ac30641cc52cb586588d2d66baa24b584628e2d61a8a) (ReplayFast.packedGroup 6 0x1f7310e9c32cc7da70dd31769c262c6da70e531369cc24c75a727531569c245c65a70ed91169c3bf479a7093d1669c31f469a70c631269c36ec71a73b951469c292c61a71ff11069c3b147ea70d6b17a9c88846ea70c1106ac49d4e4f260cb09da9cf0b418012b5386008cd4e15622353872d8f54e1ab62d539c6a8d54e1896255384a58e54e2ea2295386a88c54e1096215385158f94e3f962e5385208d94e3ee2265385d08e94e13a21f309529cef0c18ed3253861d8bdb244a730a31e29c37645f612c538468822c268a72a611aec4914e10fa385386318a14e137630539dca8814e18963f9387268be4e1cb60ccc9bc9c2484121127939ec98ee4e3e8a2b938bd88ce4e4442239386f08924a7b270cb116c9c248c6b270bff12c9c5ffc73271fff14c9c389463270d8510c9c26147d270aa31749c5ec46d270d111349c324475270a911549c286465270cd51149c3af418b13c93857d8b24e170a31ec9a49c324449270f1116de4e24e68420b189449c7f841d31309384008824e154228149f89c204c3f492f1386008dc4e156227138fff8ec4e3fb22b139c898cc4e2f2223138fc88f44e2f4e2d13867a8d44e2e62251391fe87f2a72271fff1489cf53462272f431089c33d47c273fd11709ccd0c6c270bff1309c7ffc742720131509c2d7c64270cdf1109c221c782708571609c30bc6827096f1209c2adc702709df1409c376460272e5d186e4804e17fe3fe39cf18bf8e120e37e385e789f8e15de3be3860f8af8e116e33e3878f88f8e403a3de386ec8b78e1dfa35e3849e8978e544622bc9cf1c300453c70ab118f1c2ffc43c72ce31f71c2e045dc70d711b71c2dc44dc708fb1d71c251c55c70cc71971cfcf445c70dd91e71cbdb461b92ce385ff8d38e594624e396b18e38e1d4628e384d18c38e1b4620e387468fd8e159a2f6386ad8dd8e12962763865d8ed8e7ac62b6384ff8cd8e14ee236386ec8f7a27ac73ddd07114b58e1802356384e68958e17fe39639a518a58e1d5e3163855f8858e10ee3e6384ff8b98e7302366391118998e105a3a6392d18a98e1896326384258898e14563c6385558b18e137634639fd08918e7a02386386318a18e1ab63063934c8818e12963fa3856c8be8e3f9637a386d589e8e19763ba38f988ae8e144633a3871188e8e2e863da385b68b68e1dd235a3869087ea24b470ab11cd1c5f2c53470e5b18d1c7cec43470ccd1f51c288c5d470be31b51c318c4d470bbb1d51cee545547094b1951c282445470e4b1e51cfe843e612ca39d748205a694727c31251cc28c714727231451cef0c2e6d30a385588828e141a3f2386db8bc8e159a372386ec89a624e4709cd1d91cb974564739811991cc37446470ed91e91c888c5a47082d1a91ca88c4a470c631c91c26ec52470dbb1891cee5442470c4b1f11c292c5c470e5b1b11c7f6c4c470ccd1d11c39341af92a238ff18c88e1bc63e209111c273478470aad1611cd2f468470c4b1211c28ac704709bb1411cf40460470c631011c356c7f870d4317e1c252c6f870cbb051149f0e14ee3bc386ec8916257870c0119e1c273447870e8d1ee1c24f45b870efd1ae1c30ec4b870a3b1ce1c312c53870a4b18e1c7d6c43870bcb1f61c2a6c5d870c7b1b61cf30c4d870aad1d61c5ea455870a411961c2b0445870dc1072a4f30e139a2cc384488d30e105224c385b68e30e2eda28c385e48c30e19c620c3872a8fd0e148a081097a1c35e46e870cf513a1c7ffc76873fd115a1c8d0c66872bfd076f48d0e18023d4384e68b50e3ffe354397218950e18ca394385328a50e120e314385e78850e12de3e4385778ce925c873d3d1b21cf10c4c8708051d21c7fec54870a971921c24bc44873e030fd74f10e473a2c439f418d10e6a06244384038e10e1d2e28438bd78c10e10de204393c187f3a7f07094b17c1c352c6f07093b1e8149e0e70b23b8384e68ae0e1cb6338386ad88e0e71aa3d8386258b60e129635838fad8960e1c363983865d8a60e1c46318385118860e15062b029f41c2ac45d0709cd1b41c28344d070e0d1d41c2e1c550717571941c36fc450717bf1e41c2b3459073e211a41c396c49070d5b1c41c312c5107094b1841c7d6c41070e1b1f81c32ec5e070e231b81c267c4e070a831d81ce35456070aad1981c307446070b35058a4f40e1dfa2d03851e8c2726a070bff1281caff472072dfd1481c251c62070bd71081c27fc7c07398111014b80e199a360385668980e1c9a3a0385268a80e1d1a32039dca8318a440709cd1e01c223458070acd1a01c396c48070d5b1c01c312c5007094b1801c26ec40070cbb1ffec388c5ffb0a231bfec2a0c4ffb0aad1dfec350c53592bfd90d68cff6197623fd84a58f7f61ab6385896fecfcf46bfb2f6d12fecfef473fb08c714fec331c63fb0e3710fec2efc7dfb080f177ece6046dfb1749137ecf5f475fb088d197e4abf62fd20918997ec2b3445fb0e5b1e7ec256c59fb0c4b1a7ec292c49fb0b1b1c7ec26ec51fb0a9b187ec318c41fb0a5f1fbecdde45efb1f7d1bbec27344efb087d1dbec2ef456fb099519bec2ab446fb0b650bca4f5f614c62d7d87468d5f6127a257d85668e5f61dfa297d84ad8c5f63e4a217d85258f9f618f62e7d86718d9f614be267d85018e9f671aa2a7d86288c9f61272227d85d98f1f63f662c7d86c98d1f610a6247d84c98e1f61da6287d85458c1f63e66207d86858ed527f7b21bd17dec3a346f7b093d13dec2b34777b0efd15dec256c677b1f25160e48ef619aa3dbd868882a425b7b0bff1adec5ffc4b7b1fff1cdec2d4c537b1f7318dec33541d2121bd925e8faf6757a2ebd84a58daf61c5626bd86ad8da02757b0cbb155ec288c657b0de3115ec318c797b09bb165ec312c697b0e5b1c2c492f6180238bd85588a2f63ec230bd8670882f661f20b069f9ec30ec5e7b0e3b1b9ec24ec4e7b2f011d9ec312c567b094b199ec352c467b323d06634f4f617fe2d3d8fff8d4f616be253d846f8e4f619be293d876f8c4f6110e213d842b8f8f6185e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b5b84158cd6e199a235b85668f56e1db22d5b84ec8d56e161e255b847b8e56e607a295b84ef8c56e7ed6215b84508f96e11622e5b8f988d96e1be2265b85048f50274b71fff152dcd66c64b7094b112dce27478b70ed9162dc276468b70b0f122dc23dc70b72d9b142dcc0f413bd305b86008816e3e763f9b875d8be6e1896379b8ba589e6e10963b9b86158ae6e76a6339b852088e6e10c23d9b8ba8822c25b37369b1fb54d66e1802259b87258e66e3f96299b9da98c66e1482219b84308fa6e152a2e9b84e0822c26d370c01134dc228475370c95154dc2a5465371fe5114dc7d9479370a41164dc212c69370c4b124dc5f2c71370e5b144dc22c461370d3505664826e10863f1b84628bc6e2f1a371b875e8278a4e373e1b1d8dc201c56370e97198dc2f3c463723fd10d54f46e18022d1b8fad8d46e15b6251b86258e46e2e96291b8be58c46e1836211b85a589aaa7c370c01170dc2ac46c3734f917d54986e79263a1b857d8a86e13b2321b97b68886e167a3c1b99f58b06e1476341b84948906e1496381b873582a6250370ecd180dc5da440370b691ff5c23245fd708a90fe64dfae139a27eb876c8efae67d62beb8fde82ab267d70a3d11f5c2d947bd70efd16f5cb18410a935eb8400897ae3f2639eb85198a7ae2fe631eb9935887ae7da23eeb8bb48bbae16d236eb8fa4883aa4dd708011d75c3b4c55d70dd31975c91ac45d724cb1e75c364c59d708531a75c347449d71f491c75c20cc51d71f931875c2da441d70aa904804fdae76d62f6b84298ddae1ba6276b9e658b5aa76d70a3315b5c5fcc66d7326b11b5cfb447ad708a905b44b5ae3ea6356b86e9895ae19e6396b90f98a5ae1a22316b8fa9885ae15663e6b86b98b9ae19e6366b84c5899ae44423a6b92a88a9ae3e8a3d929935c3b3444d70a331e35c5fcc58d73ed11a35cea843f99246b87668e1ae1ba6286b92658c1ae10a6206b84648feae2fe61fcc97d5c30046f5709cd13d5cf6ac77570c6515d5c299467570aef11d5c7fbc47493dab9fe88b6ae156235ab9d55896ae435639ab84a58a6ae1ab631ab92188daf243570c011f55c392c5d571fcb1b55c386c4d573b531d7c4eaae18022aab84e68caae17fe22ab85c48f2ae14922cab87248d2ae129224ab86a48e2ae1af628ab87638c2ae152e20ab86cb8fcae16ae2f2b8bab8dcae1dae272b85eb8ecae106e2b2b87408ccae2e5a232b97808f4ae5eda2d2b850b8d4ae3eb2252b9b5e8e4ae1296292b8fe58c4ae1b56212b86758f8ae10362e2b870d8d8ae1976262b91d08e8ae10d22a2b9da58c8ae1c6e222b8fbc8f0ae4f962c2b868b8d0ae50e6242b91598e0ae7996282b86e98c0ae10a6202b8fc98ff2e2fe62fcb98498df2e7da228b293e5c32147797174915e5cdd2c679724cb11e5cf32c7b972f1316e5c5da46b9728b312e5c20cc73970a3314e5c3b6463970d9310e5c214c7d9709171765c2a2c6d971f531365c35cc75970cf31565c9544659721f31165c7d141c493ccb86588b32e161234cb878485ec249970ed31c65c374c51970d931865c214c419708331fa5c5fcc5e973ed10bb44dd2e1142274b86b282a527697267315a5c288c66970e2311a5c34947a971f2516a5c3b646a97178312a5c280c7297091714a5cd12c629708a110a5cc24c7c9708b11725c264c6c970c511325c364c74970bb31525cb12c64970c851125c35e478971749049c4b12e61e60d169a25c32c44897268b1c25c2c2450970f091825c2f1440971fc51fc5c30945f1717b11bc5c3b4c4f170dd31dc5c364c5717085319c5c20cc47170bb31ec5c26cc5b17218b1ac5c345c4b170c831cc5cb3cc53170f1718c5c5ca445e5218b8ba48fa2e14722e8b87348da2e2e5217d89345cc42c75172f131545c321465170d791145c5d24791717691645c20cc69170c331245c28cc71170d931445c5e4c611708531045c3b4c7e170eb31785c21cc6e1717b31385c7d4c76170cf31585c24e466170a391185c87cc7a170c511685c5f646a171f451285c5cc4721717291485c33441b71310b868b8842e15623e0b8fe58b82e3ed6360b86758982e10363a0b870d8a82e1976320b8f9c8882e2e723c0b85118b02e1906340b86a88902e2f06380b98798a02e59e6300b878b8802e1cf23ff386a28bfce2e5237f3917989fce10a63bf38fa98afce1ba633f3867988fce43e63df38ff88b7ce3ee235f39dca897ce145639f386318a7ce189631f385f18be4a43e70cb11f79c2ffc5de717ff1b79c7ffc4de722211d79c5ec455e70f111979c3784637922f384d98f3ce14e628f29679c5d0c69e708791279c318c71e70dd11dca4a3ce17b20ab89879c228441e730931fb9c32545ee71f311bb9c2e4c4ee70c531db9c334456e70eb519b9c5e4c46e70a531eb9c38545ae70c731ab9c36cc4ae72e031cb9c2f6452e70e5b18b9c312c42e721511f39c3c5c5ce70d451b39c5ca4177126739c4e8e9ce1dfa2a7384a58c9ce127a227395118f1ce10362c73870d8d1ce18c6247396198e1ce424209ba9439c2ac460e70e371039c7de47f6737d317d9c8acc6f67389d13d9c3bf4776728b315d9c252c6767093d11d9c22847b671fcb16d9c206c6b670e1b12d9c22c473670c9514d9c7cc463672a9110d9c35447d670c4b1759c28ac6d6709bb1359c7dc475670c631559c2f446567087d070a48ace3e4a3cb39c2c8b2ce12b634b38525892ce2ed638b3846885ce25167389d1859c3bf44167094b1f99c24f45e670cbd1b99c33ac4e67081b1d99c386c56672c331999c396c46670c4b1e99c26ec5a670c631a99c378c4a67087d1c99c31f4526708131899c31e442670a571f19c245c5c670f171b19c3c444c670d451d19c5ca454670a591919c2da4446708b31e19c364c10652c3386668d0ce159a243397018e0ce3fc6283385ca8c0ce18c62033858a8ff4e772a2fd38626838526fa73ed113e9cdf2477a70df315e9c2fcc67a717f311e9c202c7ba70d9316e9c5e4c6ba7085312e9c254c73a70b5314e9c39cc63a7) (ReplayFast.packedGroup 6 0xce912cbc39ac732f0a4b04d54a65e1376319785dd8865e18963e9784a58ba5e1c9634969b4bcfe844d2f0bbb1d4bc252c1c952a978fad8ca5e15b6229786258f25e2e962c9785a58d25e7f423d66924bc2a0c1c4538978f9d8a25e15763097875d8825e18963f1786a58bc5e2e963717842589c5e17563b1786158ac5e7f4233178f9888c5e41ce08b09e8bc288c5a2f08c3129d4d45e139a251784258e45e1c96291785a58c45e1896211784a58f85e2e962e1787758d85e3e76261785dd8e85e15b62a178fd28c85e1c46221785118f05e2fc62f2c960bc2734682f3fa1120bcf59c702f0c4b140bc7d6c602f173b100bc879c7fcf1fcb17f3c20ac6fcf0c2b13f3c252c77cf0d4b15f3c5d2c67cf09eb11f3c2eac7bcf0ebb16f3c7e946bcf09e912f3c288c73cf17b914f3c5f8c63cf0a1d06614879e139a3ee78f988bb9e116236e79fb389b9e105a3ae790738ab9e1b5632e785d588b9e12963ce786a58b39e13d634e7855d8939e3f4a38e785118a39e3f7230e78bf18330a41cf309906004fd9e18022f6784e68dd9e734e276785568ed9e1bd22b6784f48cd9e1d8223678bd4829027acf0c0116b3c5f2c6acf0eab1c4c4959e1376396785dd8a59e1896316784a58859e1d563e67872589ba25ccf0c011b33c27344ccf082d1d33c7d0c54cf39a71933c288c44cf1f3b1e33c3aec58cf0c4b1a33c5d2c48cf084b1c33c30ac50cf3fa11833c22c440cf0de91fd3c7cc45f4f0ec11ed34de9e170608b493d3c207413d13ba784588ae9e3e6233a785a888e9e17a23d409ed3c7f4414812da787888cbea6b4f0d4306314969e130a17b09cd3c2734534f0eab18d3c2eac434f0c4b1f53c352c5d4f1f5b1b53c2aec5e3926a792a88ea9e1c4a2aa7865c8370a654f08011153c3b34794f0cc91653c2b24694f09011253c2aa43f9938a784008a29e1d9a30a784548829e3e523f278fe68bc9e1d9209009b93c7ffc4e4f2b271d93c7f54113d2b27867a8bd1a664f0c7d063148c9e17ea089e9e93c3b345a4f09231a93c20cc4a4f0e331c93c364c524f0a531893c37cc424f0a8b1f13c322c5c4f1fcd1b13c95444c4f0aa31d13c380c3f852a27914283892644f0b850fd24889e1b4a3c27855289aea584f09cd1a13c2e74484f0c9d05564e09e4102282786ec8c09e3eb62027866d8ff1e18962fc784a58df1e1dd627c7872d8ef1e1c562bc785dd8cf1e6c8e23c786668f71e159a2dc794628d71e5c8e1fa492e3c312c145539c785668a71e19c631c784ad8871e14960c7a9f63c29ac5d8f0c6b12634db1e3fc626c7863e8eb1e199a2ac7872d8cb1e12b622c786258f31e14962cc78fd58d31e1cd624c78ff483262718f09cd1463c2d74618f0aad1063c376c7e8f0c4b0fad4bd1e3ffe3747844f89d1e748e3b479fc08ad1e3eb63347866d88d1e18963d4784a58b51e1cb6354787158951e177639479b238a51e199a314785668851e191a3e47905d8318a5c8f2cc505584d91e1512264784c48f502748f22471523c29e4648f0d89135d4891e420e3c4784e68b11e3ffe344785448911e1312384787528a11e1b4a30479ea08811e14563f8787158be1e1a563787862589e1e12963b878ba58ae1e1d563387860d88e1e18763d878f9d8b61e1c963587866d8961e3f763987877e8a61e6d0e31878fac8861e5bf63e87847b8ba1e1c7a0aac9b43c27344d0f1fff1d43c9c1c550f0aad1943c25b4450f0e3d1e43c30f4590f0e6d1a43c2a54490f08f71c43c318c510f0e231843cdb04410f0c7d1f83c277c5e0f0ab71b83cfdac161d270784e68ec1e3ffe2b0784168cc1e3f7a23079ffd8f41e177a2d07984e8d41e161e2507855b8e41e18c6290784ef8c41e5e7629ba9083c9aec7c0f0aa51703ce2746c0f094b1303c392c740f0e1b1503c336c640f2c071a7d4881e18963c07872d82b32580f09cd1a03c7fb4480f0c011c03c2c54500f0c951803c2304400f0ba105204ffee18022ffb84e68dfee6d8227fb854a8efee192a2bfb870e8cfee3fca23fb85748f7ee1b820a4096fdc30046bf71fff12fdc5d6473f708d914fdc2c3c63f70ab710fdc26a47df736c1177dc2a546df70ae9137dc325475f70dc1157dc7f94148132fb86c988bee11660a589e7dc312c59f709bb19d04d3ee139a24fb85568e3ee41f628fb861e8c3ee43760efc907dc27347ef71fff17bdcaaec6ef723bb13bdc3bf476f708f715bdc5f7466f7096d11bdc7d647af72fbb18bd4b5ee6bd6357b9fb5895ee10a6397b86998a5ee3e662afc98bdc7ffc42f70bf91f3dc2adc5cf71ff91b3dc27e44cf709df1d3dc313c54f726eb193dcd7ac44f73ccb1e3dc214c58f70d331a3dc7ccc48f70ab31c3dc35cc50f7098b183dc5e2c40f7255113a24feee4aa20e2497ddc7ffc6f7708a113ddc2a54113d3bbb87108385257771fff19ddc3a84637523bb84e68f6ee13b22dbb9c4e8d6ee1dfa25bb84a58e6ee1c7a328494ddcfdac11ed31bb971d8227a4377093b1f5dc352c5d770b5b1b5dc3234159926bb86188eaee5c763cb8955dc30ec6577093b115dc312c79770d4b165dc28ac697709bb125dc2d6c71770c63145dc333461770acd105dc25347e770a8d1ea04bcee13b2373b869e83bf24e770c011d9dc37645677389d199dcc064467737191e9dc252c5a773fa11a9dc7f2c7131253b84e68e4ee1446293b87118c4ee2e86213b86418f8ee1d0633e0971dc2ffc6c771fff131dc9c6c74770d5f151dc2d7c64771f5f111dc237c78770cdf161dc2b7c68770f07121dc221c70770ba7141dc7e5c60770857101dc20bc7fb70c2f17edc39bc6fb7096f13edc8b6c77b7094b15edc38ac67b70d5b11edc20ec7bb70bbb16edce2746bb70ccd12edc2b3473b70dd914edc3b6463b70ab710edceb6c7db728b1176dc3a8c6db70d8d136dce88c7a813adb8fff8ab6e79b632db8fbc8a16a45b70e1b1acd4f36e15622cdb8fff8d36e11b224db9d2d8e36e183628db870d8c36e123620db86258fd6e12962f5b86a58dd6e1456275b86ad8ed6e713a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1767188fc7d7c423f17d51f0fc2ef45c3f1fed1b0fcc95c4c3f389d1d0fcbc04543f0c63190fc252c443f0efd1e0fc26ec583f0e1b1a0fc312c483f0e5b1c0fc2b34503f0b95180fc2c54173d201f8fff8ffbe779e0d5e97f7c30046fdf0ab113f7c7ffc77df3b6f15f7c360467df096111f7c7d847bdf08e116f7c33846bdf0e7b12f7c2dec73df1ffb14f7c381c63df088710f7c5d1c7ddf0b011777c5f546ddf26771377ce27475df0cc71577c252c65df0cab1177c336c79df276f1677c21a469df08d91277c7de471df2f6f1477c2c1c61df261b1077cdfac7edf3f6b04fd4bdbe1d42376f938d82c1a4edf39b7047d4edbe525e2b6f96b78cdbe138e236f8f938f5be13ce212e96b7ccf3c6adf080112b7c3b3472df1fff14b7ce4bc62df08d910b7cfebc7cdf17891737c7e246cdf08491337c7e5c74df17d51537c99dc64df17bd1137c32f478df1fbd1637c28dc68df0c571237c385c70df1f791437c3c4460df08591037c88cc1cd13faf84e68bebe3ffe37af955789ebe425e3baf856f8aebe2faa33af992b88ebe713a3daf97808b6be177a35af8ff6896be129639af877e8a6be18c631af870d886be13763eaf86258babe1cb636af856689abe172a3aaf858a8217a555f0cb11957c248c455f1fff1e57c2814595f09051a57c20bc495f09af1c57c5f54515f26771857c5ef4415f2f011f97c32f45e5f1fbd1b97c7ebc4e5f0a2f1d97cbdb4565f0c0f1997c7de4465f09771e97c3c445a5f3b6b1a97c31644a5f085305594e4be779e27ce9497c7ffc625f3bcf0737484be18023e2f85588b8be3ffe362f99e7898be405e3a2f8bc88a8be3f22322f945b85e9a445f0c3b1e17c24ec585f0c4b1a17c352c485f09bb1c17c2d6c505f0c631817c29341999202f8fff8ff3e779e2fcf87838df3e174e372693e7c7ffc799d3bcf8bea8af3e64ae333699e7c2284479f32b71ee7c2ef45b9f25cf1ae7c7ffc48ad25cf8bea8e73e6d7a29cf992b8c73e129621cf86318fb3e3f962ecf84dd8db3e3f7626cf86258eb3e2e962acf872d8cb3e1a5622cf9dc783332799f3737055b4b33e2ffe34cf8fff8933e3f7e38cf853f8a33e2f0e30cf8fc38833e12ce3f4f86b38bd3e3eae374f859789d3e1dde3b4f849f8ad3e2ebe334f964788d3e626e3d4f8bff8b53e176e354f846c8953e7d1e394f861d8a53e1c76314f86258853e12963e4f84258b93e1376364f870d8993e19763a4f97c78a93e12fe324f8fbc8893e689e3c4f84508b13e65ee0d9e9a27c5ffc489f0bbd1c27c7ef4509f0c631827c3a3c409f0c451fc7cfdac1bed2f8f87118de3e1446278f85b18d69a771f0ab115c7c22c4671f1f3111c7c27c468e13d8f8bff8b63e1192358f85648963e1bee398f85c28293a531f0df718c7c3a3c431f1f791fb54fa3e2ffe2e8f86cf8da3e17aa268f916d8ea3e1dfa2a8f84a58ca3e3ec6228f85de8f23e17760c629647c5ffc691f0b491247cc3dc711f0bb71447c2364611f3ff71047cc24c7e1f0d9f1787c264c6e1f1f931387c394c761f0bd51587c8b6c661f0d931187c214c7a1f09531687c99dc6a1f094b1287c20cc721f0b331487c39cc621f0dd31087c262c7c1f080b1707c25fc6c1f0e3b1307cf32c741f25511507cfb44641f1f791107c3bf4781f2f6d1607c7ef4681f0e251207c25a4701f17dd1407c37dc601f0e8f1007c366412313ff78bff8bfde73ee37f79bcb8efda4fef0a4b045d4efde2ffe2bf7933b8cfde1dfa23f797b68f7de12fe2df78bee8d7de1bee25f78fbc8b5ea73ef0c0114fbc28ec63ef0e3b10fbc292c7def094b177bc22ac6def1fcb137bc8bdc75ef1f41157bc3b04116132f785ea8b3da45ef09291e7bc2e141c512cf786008d3de152a24f7864a8e3de2eca2afa947bcdb044f4d30f794cb883de56ee3f7786258bdde109637779b3b89dde7f423b77903b827a256ef0c0119bbc273446ef1f2b1ebbc3aac5aef33a11abbc31144aef1f851cbbc34a452ef081d18bbc7d0413d121778bff8f9de2eb22e778fde83a3a6cef081d04e6499de139a3a779b8e8a9de3e763277865d889de18963c7784a58b1de13763477871d891de1dfa38778fb18ce8250ef36c1183bcb4dc4181207786008fede15622fb787558dede175627b786258eede1a962bb784258cede145623b784158f6de11622db78f988d6de13e225b7876088562736f0c0114dbc2ac4636f1fff10dbccadc7d6f3737175bc7d846d6f0ce1135bc221c756f1f471cab4aade3f7a09fa995bc3004456f0ab11e5bc7ffc596f17911a5bc7e44496f17a71c5bc379c516f17d5185bce274416f094b13cb4fcde1aca2f37844687cd26e6f1fff139bcacdc766f0edf122b4acde2faa2458999bc2ef4457923378bac8f4de3eb20e76969bc30046a6f0c95129bc2a54726f0f21149bc5d94148131378bff884de3ffe3e379eeb8b8de3e8e363786f3898de1cfe3a37876f8a8de2faa32379e1b888de597a36d69e1bc2ac4586f0de91a1bc3aac486f0dab1c1bc2eac506f0c4b181bc252c406f0d4b1febc28ac5faf0d5b1bebc20ac4faf0ccd1debc2b3457af17f119ebc7dc447af0a090f984f75e2ffe2dd78fff8d75e52ae285692ebc2f5473af38e11aab4a75e139a31d785dd8875e12963ed7866d8c2425daf299706314db5e10963fa0936bce25c75af2997156bcfc84144532d786f18288a45af0c011e6bc840459af20911a6bc3bf449af0ce91c6bc37a451af0c3b186bc28ec41af0a211fabc312c5eaf0a4b1babc29044eaf0b1b1dabc2a6c56af0b4119abc230446af0995042a4f55e17aa2d5790808d55e412225579b60837a272af17d51a294a55e139a3157962b8855e2faa3e57980c8b95e713a365786748995e12963a57866d8a95e5fa23750992bc3a3444af093d1e2bc85b415992c578fff8d15e2f4e24579d9389aea70af0a830fb64a15e3f0e305786b38815e2ebe3f978bff8be5e5dd2379785ea8367a4f2f1fcb0b984ee5e17922bea95cbc97a4672f1fa511cbc39647b2f095916cbc32646b2f) (ReplayFast.packedGroup 6 0x73c1ab6094f063e5a63c1845690f061dbe7dc1b100977062faa6dc1846c93706be8275c184509570618be65c195489170645b679c1862596706129669c18515927061ab671c1871d94706159a61c18666907061dfa7ec185ca97b06771e6ec1854a93b06105676c186a58246aad830c013360c27348d8378c13d60c9aecb58362c13560d6a0495830c653960c2994a5831fef3f4058b06180242c184e69f30614925cc184eb9b30660324cc191d09d30611b254c1afa0993061d4244c1971d85e5af18317d51ae7563063ffe68c1846e92306188e70c18bb3943061dae60c18bf7903062efe7f41aac087d7abe830c0137a0c27349e831fff3ba0d7904ae830c4133a0c29248e830e493da0c2524b6830d4935a0c5dec96830dc739a0c2a5ca683085731a0c2d5c868309d73ea0c20dcba830c3736a0c3a049a8317d53aa0cc064aa832f0132a0c8e848a830ce93ca0cbdb4b2830a1734a0c5e5c9283267338a0c38dca2831f7930a0c9bac828328b33f20cf32c6fa55e4186009b90615624e418fff9d906d48256418bc8999063f2246418bd39e9063ece38b6ad20c2d9416296a418600929061562724184e6949063ffe6241bfc0909062f027c418fb09710619c26c41844393106148e74418fa3951062faa64419c4e9110612967841866d96106155a6841851e921061dfa7041851d9410614966041854d9010611ca0854bfc0c7ffcbf037d8137c0d2e049f037b813bc0dae04af0317d533c0c357c8f030adf25005ee0613fa5b81875f99602d7035381135d52e0619de7381848f99602a7034c0131c0c5cfc87031f7f3b405f6063ffe5d8184e79b606105e4d818f979d6061b5e55818bea93002cb030c0122c0c2734f3031fff2cc0dda04d3030c6524c0c2994e303096f28c0c7fbcc3030d1f20c0c5f54fd03389d2f40c252cdd030e1b2740c2c5414dd76818fff95a068d0266818bea8ec9a8d036a813d40c9aecb5033fd126005aa06139a4a818fff9ca063ffa528185d198a061dbe4281862f9f206c4025c81a5809b20618024c8185589d2061bfe548190d699206403a44819f109e2063e765881865d9a20615764881ab009c2061dfa50818625982061296408186a59fc0614565f018bf59bc061ab64f01848d9dc06159a57018bf899c06172a47018fb89ec06162a5b01854a9ac06189a3bbaa580c32c4e6030ab12980c7de4c6032fd12180c3bf4fa032f6d2e80c5f74da031ff72680c9bacea0335eb2a80c863cca032d7b2280c214cf20317492c80c34ccd2031f332480c253ce20317e92880c5e14c2030b192080c3784fc0317b12f00c7fc4dc031f712700c38acec03094b10d5558063e766601865d9180618967a0184a59680614566a0186ad9080294031fff3900c237ca4030edf1b93588066e6e0c76a100c2ac4f8030acd2e00c3334d80317f1198f53006139a7401978095006730235feb200c2ac4880309cd3c00c5ffcb0031fff3400c283490030e0d3800c5d5ca0030aef3000c34fc800308bf1fffc36fc5fff0b5f1bffc5f544fff08cd1dffc396c57ff0b5b19ffc312c47ff0d4b1effc7d6c5bff093b1affc2ab44bff0a3d077e4e7fe156229ff84e68c7fe2ffe21ff8fff8fbfe125a2eff86968dbfe165a26ff8b968ebfe11da2aff84168cbfe4b7e22ff84068f3fe141a2cff87068d3fe130e24ff85c38e3fe18ce28ff87338c3fe1aae20ff84978fdfe11de2f7f869f8ddfe3e7e277f84df8edfe16be2b7f8bea8cdfe119a237f872d8f5fe1ab62d7f85ad8d5fe1896257f84a58e5fe1a96297f84258c5fe1b56217f870d8f9fe12762e7f8fde8d9fe5eda267f840e8e9fe151e2a7f919b8c9fe13ee227f9fdf8f1fe7a062c7f8bdf8d1fe60fe247f84cf8e1fe431e287f943b836da60ff08a1103fccbdc133d3fbf8fda8befe577e37bf845089efe61be3bbf84f4836da577f35bf19dfc5efc477f099f1edfc863c5b7f20c1154f4d6fe1bea099e92dfc5ffc737f1fff14dfc8c7c637f1fb510dfc33d47d7f1fbf175fc29fc6d7f1787135fc7e1c757f0967155fc359c657f1f57115fc2cbc797f0eef165fc24fc697f175f125fc85dc717f17ff145fcef7c617f263f105fcbcfc7e7f0af506cf4bcfe2ffe373f84bf89cfe2ffe3b3f86cf8acfe17aa333f904888cfe49be3d3f914f8b4fe176e353f8fbc894fe2ffe393f8fde8a4fe689e313f8747884fe13763e3f90c78b8fe1896363f9929837da4c7f17ff1d1fc24f4547f1f85191fc293c447f0d9f1e1fc2f54587f20911a1fc3bf4487f0c3b1c1fc312c507f084b181fc26ec407f229f1fefc2edc5fbf0d791befc2bd44fbf344f04bf4ef7e2ffe2bdf9bcb8cf7e2ffe23df90488f77e1b3e2ddf8bff8d77e3fea25df84bf8e77e63be29df976f82eda63bf1f7910efc2a847dbf0ca11eaf4bb7e71c2229e9b6fc20044dbf0df31d6fc202c55bf0d93196fc254c45bf0cd31e6fc394c59bf0a311a6fc3b44120124df87258e37e1296228e946fc2fd418dd30df85508837e19423f5f9a5c8bd7e5f3e375f8fbc89d7e64be3b5f91af8ad7e7abe335f85fa82e5a46bf0bf506834f57e10022d5f84808d57e1326255f8fc98e57e1ca6295f86c98c57e10a6215f84a98f97e1ce62e5f87858d97e1ba6265f84c58e97e10162a5f9e658897a64bf0bf5042f4897e1d9a3c5f84918b17e7da2345f92a88917e3f9a385f8fe18a17e2f86305f87128817e1c063f9f877182a8a5f3f0bf51bcfc5fd414bd279f8bd685da2773f17f505f34ae7e2fea0a3699cfc7ca4473f09e11ecfc24045b3f2c011acfc394c4b3f0d931ccfc254c533f083318cfc202c433f3ed1140d4fa7e13c22e9f8f94824026d3f174916bd49a7e1a1e3a9f90c787dda553f1f75065b4ca7e189a1f70914fca3dc13993c9f871d8b27e7ee208949a4fc2734493f081d1dd84e27e17ea0b9e944fc2004613f0cb1104fc3c447e3f0859178fc32446e3f0c59138fc7ca4763f1f451db04ac7e119a331f872687dc2463f09cd1e8fc7ffc5a3f2ccf1a8fc807c4a3f2fef1c8fc311c523f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52d1865598b461c3642d1866d9f346b1a25cd197809b3463fda4cd185de9d3461dfa54d1858a9934618c644d185ca9e346440e09baac68c3004d1a30ab12468c7d84e1a308e12868c3384c1a31ffb2068c381cfea30d872fa8c5d1cdea30b0127a8c23eceea30cc72ba8cdfaccea3261b23a8c2364f6a31f791fb756d46114a6b51b43092d463ff67351870394d461b0e63518ba390d4611f67d5186639754663da6d51846c935463ef275519fb58aadaaaa30c0132a8c2ac48aa317913ca8c2144a521595185de9a54618c6495184dd9c546189651518775985461cb6415185839f9461b4e5e5185589b9461b124e519dca9d946199a56518704999463f4a4651900f8edbaf4a309cd2d28d7e44d4a3094b2528c336ce4a30aad2928c28f4c4a30efd2128c30ecf8a3093b2e28c312cd8a30d4b2628c26ece8a30deb2a28c2d6cc8a30c632228c3624f0a30ccd2c28c304cd0a31fa52428c2214e0a358212828c381cc0a30aa7178050146df227f9184a597e461b12389cb7c8c30049f2309cd3bc8c206caf230e1b33c8c336c8f230aad3dc8c28f4b7230b6535c8d690497230efd39c8c2a54a7230e2131c8c30ec8723093b3ec8c312cbb230d4b36c8c26ec9b230b5b3ac8c318cab230d892748596461802459185589e64610d25991b4489a6462f2249918fc89c6461b12519185fc8c2dac3231f5b20c8c336cfd230c4b2f48c252cdd2373a11e4753a4699227691866695a46109a0e14b348c2ef48d230c633d48c26ecb5230bbb3548c312c9523094b3948c30ec7a05529199d098a46a42209baa148c2734f9230d6d2e48d6904d9235f210bca53246139a74919c4e9524612966491866d91246155a7891851e96246445e0efcb448c2fe491230c013848c2734a1235b113048d544481230c653f88c2994be2309073788d3a049e230c1b3b88c386cae230c4b3388c252c8e230a2b3d88dbc8471395b1186009ac46139a4b1185249cc462ef65311aef088e82c6230c632188c26ecfa230c4b2e88c306cea216d1184a5934461c36751186b282c52aa230d893288c30048a230ab13c88cc95cb22322533488c7d8492230ce11aec5c44611425111b3089844610ca411187039f846154e5e1186cb9b846d0c24e11867a9d846e0c20c6eab08d2a841399661186009184615627a11b608968462f226a118fc89284619ea721186c490842a4230c4b3108c5e6c7e6d42119c4e9f04612965c118fe582cc2d8230c012608c2ac4e8230cf52a08d8784c8230a792208da044f0230b812c08c5e04d3c16811aef092046b4c2701186c494046713a601197809004612967fe1a3f097f861d426fe18fbc93f86cfc277e1b83095f867a060a5eb3f0cf6ac2f2d47e1adf09ef86cb420816adf0c2734d7c34c0125f0dc184e7c3081d29f0c27a4196d63e1a2f09bb8287c332573ef0cccdc98015de187559b786a3423018a6f0c32c4ebc309232af0c7ffccbc30c0d074a51786180279e1855896786170269e18fb09278619c271e19530947861b1235d8b0f0c300483c30ab13f70d6984bdc35ba13770dbd849dc30a973b70c2d5cadc308373370c5e5c8dc354613d70c2364b5c30ea13570cc24c95c309933970c7e4ca5c30d893170cf6ac85c30d933e70c214cb9c32f013670c7fe499c309f93a70c2ccca9c30e733270c374c89c30d333c70c262cb1c30efd3470cbdb491c30e373870c345ca1c33ccb3070c5f7481c30a173fb0c9544bec30c8515135bd8619624f6187669dd86df425761b43099d8664ae476197809ed8698025b61b8309ad863f7a4b61877e9cd865eda5361847698d86177a43618be79f58610be5d61874f9b586196e4d618fbb9d5862fba5561919b9958618c6456198499e586772a596184c99a5863f26496187299c5863fe2516186c99858610a6416184a99f98616665e6186e99b98610164e618bd89d9863f9a566184c2999861bc24661846483c62f4c369a10be75698618026a6184e69298618ca726184839498614de6261854a9098618367c61870d9718618966c6184a59318614567461b7908daf2a8c36fa13230c23ec88c308173c30c32dcb0c370613430c229490c30ea53d505c18664ae50619c4e981869802406184a59fe8649be5fa1870d8b3dadf430c3127d0c3624ef430bf92bd0cc064cf433e1b23d0d9684f7430b07139d56e863ec26ba1867092e86a7420b06b9d0c7cec65ad53a1844698e861aca43a1854a9f6863f2a5da19be08286adb4309cd26d0c7caceb430c4b2ad0c7d6c612165a1860091686139a79a18524966861c920ae8b4d0c36246ef149a184a59c6863f962c52a8d0c312cc3430a2b3790506863ec27ea186708a982bd430c013750c27349d430a493b50c8e84ad4309173350c31f46dc146a187548aa82f5436f212d50d0c84ae416aa185fa83a7a954351213950c8a7ca54329d73150c2ab485435e213e50c318cb9431f5b3650c236c994309253a50c312ca9430a4b3250c306c89430e5b3c50c30ecb143172b3450c7fac91430efd3850c7f8ca143087d3050c9f04814308cd3f90c2e54f4415f2185aa82652de430ab12790c2a24ee4309890fb855c86139a6721851591c861a567b21862596c862e966b21861d92c863f767321877e94c86147a6321849e8ae8286431f5b3e90c336cba430c4b3690c252c9a430eeb3a90c30ecaa430bbb3290c3bf48a43093d3c90c318cb24308133490c7f8c92431fa53890c2a244f815121851e98486a442412185b29f886793e0efcaf10c2734dc4329d72710c2ab4ec430c632b10c7d6ccc430c4b2310c3bac7e257a218600968861aea6a21844a928861c2a722185908de4aa4430c013110c830484433d573e10c20a4b8430f2105205b086139a4c218be59d0863f965421862599086129644218fad9e0861c7635feac10c3004d0430ab12410c7ffce04358c12810d5904c0430c012010c7ffcff836bc12fe0c2e04df83178127e0c221cef830a472be0c7d1ccf83276f23e0c5f54f78308d92de0cbdbcbe816bc184e692f063ffe) (ReplayFast.packedGroup 6 0x43498ffb9f526431e2bfcaea4c2ac4da93414926a4c8b6cea93094b2aa4c38acca9309eb22a4c356cf2930ccd2ca4c2b34d293098d24a4c7dc4e2930e0928a4c7e94c29308853fc05052614f27e4985fc979263ff26e4984fc9392618ee764986ff95926129e6649bd24919265fa20efcbd24c5f74b4930b3d3524d1e243fed4a4985ff9c9263ffe5249aac498926100a424984039f126114e5c49874b9b126179e4c4986179d1261a5e54498757991263f9e444986c49e12617ea5849971d9a12613f24849853c9c126154a504985fc981263ff240498bc79fe262e6e5f8984379be26f7124f8997b69de261dfa578986bb99e262fba478986428da7af7130c012dc4c2734d7130c3b25c4c38ece7130c4b29c4c252cc713084b21c4c7d6cfb130e1b2ec4cb01cdb132af926c4c2ab4eb1329cd05205562617fe65898fff91626d51279898ffd966263e4e6989854b92626139e7189841794626125e61898557906262f9e7e899a5c97a26f4c26e8986c49d9c29d130da534305da26132a1794ab44c288ccd130e232344cf774f51327232d44c3a0c4e596a89860092a261562728985ff94a263ffe628986c490a26c3e27c89b984972262f226c898fc89322612e274898bd39522619ce648986d39122617ea7889ba5896226154a688986ec922262e6270898be3942262f9660898fe59022618567f09a8f897c2618966f0984a593c262e9677098bf395c261376670986ad91c261d767b09851196c26199a6b09856692c2617c63340b984c2ffca6131fff3184d542486130b5f3e84c337cba1308873684c215c9a13096f3a84c8c9c5e8d550985589942617fe4509ac849e42616e250f0ac84db824d2130aef2484c267ce2130bf52884cf6acc2130bf92084c7fe4fc130db72f04d47c42f7d6e0985ff9382684127609b50495826183e66098fcf9182610ee7a0985fa9682617f23daab504c33d4941374b13904c2a94a4130dd93104cf86c196d420985ff9f026a3e25c0997cf9b0266d7a4c099cc09d0265e02540984a59902619764409b8049e026183e580984ff9a0263f3e48098ffc8f6aae01309cd2804dd2c4c0132f6d2004c2a94ffe30ed92ff8cf86cdfe30a6f27f8c5e5cefe30a5f2bf8c343ccfe31f7723f8c288cf7e30e232df8c5e0cd7e33ddd25f8c9c8ce7e31fd929f8cf45cc7e30e8321f8c5d3cfbe30aad2ef8c39e4dbe30d4526f8c5ca4ebe30d432af8c8bcccbe30c6322f8c214cf3e33b952cf8c7d4cd3e30dd324f8c33cce3e31ff110f9547c63ef25af0b0f8c2ffc83e31fff3f78c2034bde30d873778c299c9de30cef3b78c32fcade30d5f3378c3a7c8de362713d78c2fd481e15af185589abc617fe4af18fff9cbc689e252f184b898bc62f4e42f186739f3c61b4e5cf185fa9b3c6e9624cf1876c9d3c613b254f18513993c67ed60826a278c2ac4f1e30bff2c78c7ffcd1e37f712478c2dc4e1e308872878c251cc1e36e710583503c6154a74b0bfb8c2ffcbee3427137b8d4dc49ee30aef3bb8c2afcaee3099f33b8d89c48ee30bf53db8c2a94b6e3236d35b8d900496e3218f39b8c7ef4151d5371860098dc6139a437185ff9f5c6bce25d7185eb9b5c6183e4d718fcf9d5c617ea55719cc0995c66d7a457184a59e5c61c965971870d9a5c6480e4971957c9c5c61482517185d0985c63fca4171854a9f9c616ca0aacaf38d59c4dce30bf52738dd2c4ece30aa5171d559c619ea6a70b338c3b648ce309d93d38c343cb4e33f6b0fbb5a9c65e024a71ba589c9c65eda5271876c89a7ac4e30bf516d5509c617fe7c718fff971c616be6c71866f931c610ae747184b78dc9aa8e309e1068c591c62ffe4471871d9e1c61776587197b69a1c618c6487186fb9c1c6127a507190c7981c61dfa4071876c83a3aff6337792fd8c2a945f556fb1ba5893ec67f0277b1866d95ec6730267b184a591ec61c566f20bdd8c33d4e9615bb187669aec61b5a279ea5d8c33e4644d73b1855894ec619f263b185c290ec63f4a7db1874c976c6158a5eb0b6d8c334c9b630ad33ad8c364cab630a5332d8c264c8b630df33cd8c38ccb3633ed133585a6c64aa249b186c982a2ae3630b6928d8c5da4c3631f2920d8c7d2412017eb1844685e52bd631fe10fb85bac6155a4eb18446932c2ed630b692b58cca9c2ed166b18bb491ac6714e0b68bd58c5d64b56308d92f505aac61ba64ab19e6588882e56309cd2958c26ecc5630bbb2158c312cf963094b2e58c30ecd9630cdb1aff532c611ca1794ba58d9644a96358b13258c362464ad44b186009e2c683420ab0ac58dcf44d1630ea52458ce274e163094b2858c2b2cc1631fcb2058c206cfe630e1b2f98c216cde6340312798dd0c4ee6365312b98c2364ce636d312398dccc4f66340512d98c365cd6630b572598c20dcdc617331be9894cc68262633186c390cc62e8e6930be98c381cba630aa73f185b4c63ff64d318f939d4c6152e5531bf189f602ca6317c72298c23ecf26308172c98df8c4980169318600924c615627131846c944c6dc6261319a7c904c690627e319780978c6f0620efcb718c30049c6340513b18c5decac630dc73318c3a048c632f013d18c3bf4b4632f6d3518cb0cc94630a173918c396ca4630c4b3118c26ec84630c633e18c31f4b86309173618c863c98631ff9071b5d0c61802543184e6990c618ca4431853282c52f06309cd2c18c7fb4d0630bbd2a68520c6180270318558940c62f22603184288fcda80630c013fe8c2ac4bfa3089137e8c2c1c9fa36bd13be8c5e44afa31f9133e8c3c048fa30a813de8c398416615bd197e88bdb2d7a30a6f25e8c5e5cfbc173d1860094f46139a63d1a6e890f4618ca7dd1853297746120e6dd187539bc429ba30c013ae8c2734aba356d132e8c39248ba309493ce8c3524b3a3177b34e8c371c93a30a9738e8c365ca3a30b5730e8c20dc83a30e813f68c5cb4bda308173768c23649da30d893b68cbc04f28156d184e699b46f4a246d1b3489eb46b2a25ad1aaa89ab46b6a24ad19c4e9cb461296))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c5987889b1661b3e4c5986009d1662ffe5459b4cc9916615ea445984bf9e1667ed6585986fb9a16613b24859859e9c166c93250598652981661e26405986319fe6613765f9985dd9be662f764f9986259de661296579986a599e6614d6479987259ee6618d65b998ff49ae6619324b99874c9ce6616925399857098e662fc2439992659f66614825d999e659b6662f824d9986489d66616a655998fa9996661b26459984299e6661be659999f688f282d333429924ccc324ce333769928ccc2a94c3331f7d20cccc274fd33094b2f4cc3c6cdd330e9b274cc2eecee317699b34c95a66ca327510b34cc24f48d330efd3d4cc30ecb5330a3b354cc312c95330a4b394cc2c6ca5330a9b314cc2654ce3142998bff9f2669932097eae4cc392cd9330e1b120353266a9327499878998c42a9336d113238592662ffe4499857a9e26612fe58999fb59a2661bee4899859e9c2665eda5099861d982661476409986259fc6614965f19858d9bc6613764f19854d9dc66132a5719863199c661aca4418a38cc248cf63325512d8cc2a8cd6330c4306e152c6615627319874494c6619121f70b18cc2214863317253e8cc229473fd5d19859e8a24ada3317ff268cc2284ea330d9f2a8cc3bd459ed65199e7d8306a8a331f753c8cd3c44fc615919adf4821bad233098307115246611427119a9f494466139a611984f59046612967e1986d589e9abc330cf511295b866b7d217bea70cc937cec3320911a4f558667f820c00b30cc971c3ee14619b9589e062f43336c1289056866171a0ce2b50cc29f41d1d4a1984999c8661166521985f487e62c43317ff210cc7de4f83309792e0cc2de4d8330bb7260cc233ce8330a4f2a0cce384c8330a6111b051066171a1794bc0cc2734b0330813340cc318c9033093d380cc2e34a0330efd300cc30ec80330a3b3ff4c312cbfd30a4b37f4c7d6c9fd30c7b3bf4cad04155957e9adf499fa6100a47e984979efa63e5e7bb0adf4d13a4d7d30baf25f4c26fce7d31f7f3dd854fa61b123660b1f4c273487d30eeb3ef4ccffc1bd55de984e69b7a62eb24de98fac9d7a611b255e98507997a61aee45e98b9b9e7a6167a59e997b69a7a6187649e9851d9c7a6189651e98525987a63eb641e987359fba6772e0c98af74c2734ddd30b3d2774cbdb4edd30c3b2b74c28eccdd3093b2374c312cf5d30a4b2d74c352cd5d31fab2574c7d6ce5d30e6b2974c2a6cc5d30b5b2174c5e54f9d308cd2e74c2294d9d30a7d2674c7fa4e9d30c992a74c5ef4c9d3176d0556513a691d278e984cf963a62f3e68e98fe79eec291d340e93874c2034a1d30d2f3074c5cfc835140e9aeb49fda63eb25f69846c9bda67fa24f69b3b49dda6179e57698577906a2ced36b6923b4c3a5cf6d30d772db4d8da42e6d6b69beb492da68352736986db94da613ee636997b690da63eea7068beb4c5d5cf5615d69b2b49b5a6a2d24d69874b9d5a62eae556984eb906a2cad30c2522b4c7de4f2d308f92cb4c25e4d2d30b7924b4cff44e2d33f113264545a6bcd2616985e7905a615de7e698ff7906a2bcd353a93734d81a49cd30caf3b34c7dd4acd309cd3334dc1a48cd30efd3d34c28f4b4d30d653534d51a494d30aad3934c2074a4d31fed3134c2c5484d30c1b3e34c346cb8d30c4b3634c5d2c98d3084b3a34c5eac418154698fad991a615b6446986259e1a62e96586987559a1a61836486985a58a1dae0d30c3b2834d5b241c7560698558901a67fa27fa9abd497ea6141a6fa9870693ea63eea77a9a76485d32af53686133d4dd2c48f5320913dd4c975cb75338e135d4c830497532bc339d4c7da4ac2153a9bf5498ea6e35243a9a4d49f6a6db525da99fe8906a2db530ab126d4c2834eb530e0d2ad4c36dccb53640122d4c2334f3530b5b2cd4c352cd353093b2654526a63eea2f04b8d4c373ca35308ef30d4c2fbc83531f753a585faa63eea5ea99fe89baa6a4524ea9a5149daa6156256a984e699aa6895246a985069eaa61c1a5aa986869aaa62e9a4aa9a1149caa61cb652a985ad98aa6189642a986a59f2a63eb65ca9849d9b2a6155a4ca997b69d2a63f7a54a984fb992a67ed60a8ea254dd2c4f1530c012c54c2234d1530d652454df4a4e1530c3b2854c28ecc1530e3b2054c24ecfe530c4b2f94c292cde53094b2794c352cee53084b2b94c2c6cce530a9b2394c386cf6530b5b2d94c2a54d6530b152594c5d34e6530e212994c2904c6530b412194d7c843f297d298600974a6139a6d2997b6934a61dfa752986bb954a6147a65299fb5914a6141e79298fde964a614fa69298556924a63eb67129866d944a615b661298625904a612967e298ba5978a618366e29864d938a61e36762985a5958a6152a6629858a918a6132a7a298710968a63f2a6a2985a08290294530dcf3914c23bcd0c152298b9b988a61b6e6860a114c28f4f8530b651a70570a6139a6c2985ff930a63e5a74298456950a62ffa64298ffe910a6100678298601960a62f4668298fd1920a63e8e702986f3940a61b5e6029875f900a6185a7fc9877f97f2618be6fc9b56493f26939277c9845295f261d4a67c9b79091f2614567bc9862596f263e566bc985b592f26187673c98f9d94f265eda63c9877e90f2610467dc986ff9772611f26dc9bae4937263eea71c8bae4c3004ab930c7732e4de9248b93094f3ce4c22e4b3931f3934e4c3b041c5149c98fba8ccc2e3930a2b28e4c38acc3930c4b20e4c252cfd930eab2f64c306cdd930e4b143b53b261cb676c986ad95b26189666c984a591b2610967ac986d596b261c362876b564c369495930aa53964c3764a5930ed93164c276485930c773e64c2e3cb9931ff73664c863c99930dff3a64c37d4a99333fd041159326139a44c985ff9e3263ffe58c9a5249a3263e5a48c984569c3262f4650c98fd1983263e8e40c986f39fd261b5e5f49875f9bd261a5a4f49877f9dd261dbe5749862f99d261b12474985fa9ed26ba925b4985529ad261bb24b49876c9cd2613b25349863b98d26171e) (ReplayFast.packedGroup 6 0x4b052fc2c5f74df0b0b3d27c2c28f4ef0b093d2bc2c37dccf0b0aad23c2c7d6cf70b0cdb2dc2c312cd70b094b25c2c7cece70b0bbb29c2d9964c70b0c6321c2c2b8cfb0b0b7d2ec2c32f4db0b0c7d26c2c21f4eb0b0de32ac2c3a3ccb0b0ddf22c2c863cf30b0f112cc2c25fcd30b618524c2c3424e30b1ff528c2c7fe47a35618587669061612467e85a94297a1619226e8585a993a162ea6768586c995a162f26668586f991a1615167a858b9996a163f9a6a85855192a161192728586c283c62a50b08013142c32c4850b09e13e42c3784b90b68853642c364c990b09933a42c3b4ca90b08b33242c2404890b17b13c42c7ca4b10b1f45052c5a21617fe48858bff9c21610665085860598216ce0a4085878e9fc1611925f0587349bc162e524f0584679dc161df25705857a8288ace0b08012382ca06cf60b0b692d82c202cd60b1f293d2c52c162ffe7305bc7c94c161bee6305aafc90c161d1e7d05853e9741618fa6d0586ef93416aa0a7505a73c94012aa0b08013282c2ac48a0b0ecd3c82c2734b20b17ff3482c2244920b0c933882d9964a20b097f3082c26ec820b0bbb3f02c5eecbc0b246b3702cd7ac9c0b0c4b3b02c252cac0b0d4b3302cf32c8c0b08533d02c372cb40b0c9b3502c336c940b089b3902c7d4ca40b0aad3102c2654840b0ead3e02c2d94b80b08553602c5e54980b1fcd3a02c2b84a80b0bf13202c202c880b0c913c02c2044b00b09533402c2444900b0e413802c394c120150058600980161562400584e69ffe611225ff9b9589bfe61dfa4ff986319dfe6187657f9851d99fe6189647f985259efe616365bf98fad9afe617964bf984ed9cfe6132a53f9855698fe667d643f9a1149f7e616ca5df985f89b7e61ac64df984089d7e615821f6caafcc2004cbf30ecd22fcc2734f3f30bff2cfcc5ffcd3f3218f24fcc25fce3f30c9328fcc2974c3f30efd20fcc30ecfdf30c4b2f7cc7d6cddf30aad277cc3ab4edf31fcd2b7cc37cccdf317f3237cc202cf5f30d932d7cc214cd5f30953257cc2d4ce5f30833297cc302cc5f30dd3217cc394cf9f30f1d2e7ccf32cd9f30b69267cc5da4e9f334932a7cc7ca4c9f30d410480513e6124a4618bc7cc2064b1f30801347cc3b3491f317ff387cc32f4a1f34279307cc2d2481f341793fbcc3a3cbef351d937bcdc5e49ef30b853bbccf63caef30a4f33bcc7f348ef30cc93dbcc37ccb6f30bf335bcc5fcc96f3080b39bcc364ca6f3179331bcc214c86f309533ebcc2d4cbaf3083336bcc32cc9af30dd33abcc34ccaaf30e5332bccf32c8af30be93cbcc2404b2f34dd934bcc7ca492f3091d05b45c5e695b25179ab6c985e67f020efca0bcc29f4fcf30c7d2f3cda9e4dcf34fd9273ccfe04ecf31f5b2b3cc336cccf30c4b233cc252cf4f30c9b2d3cc3c6c9d316a798600929e6139a72798652949e611fa6279a51c9996284f30ecd3e3cc2734b8f34f39363cc2ab498f33f813a3cc3ab4a8f30b65323cc7f3488f30df33c3cc2fccb0f317f3343cc202c90f30d93383cc5e4ca0f30853303cc254c80f30b533fdcc20ccbf731f7337dcc32cc9f730dd33bdcc34ccaf730e5333dcc39a48f733ccb3ddcc2fa4b7730b2935dcd74e497730a2939dcdeae4a7730b2531dcc3294877366593edcc26ecbb730dbb36dcc5eec9b730c4b3adcc292cab730d4b32dcc29ac8b730c9b3cdcc35acb3730c6b34dcc226c93736eb938dcc29f4a373099530dcc215483730ae13f5cc2264bd73375306485bae62ffe4eb987479dae63fd256b9944f99ae61d3246b985708b6f2f57308012d5cc3004d5730cb1255cc2ffce57317ff295cc7ffcc57372b1215ccbdb4f9730c3b2e5cc28ecd9730c4b265cc292ce973084b2a5cc2c6cc9730a9b225cc2904f17317c12c5cc2404d1735f39245cc3a3ce173289f285cc3354c1732dbd205cc2a44fe730ee1123057ce614fa6f39863e9dc629e7317ff3b9cc7d6cae730cdb339cc312c8e73094b3d9cc30ecb673087b359cc2eec96736659399ccbdb4a673091d319cc2974867317693e9cd736412fd5d3986009b4e6139a4d3986f99d4e617e655398bf9994e61016453986c99e4e62f26593984299a4e612a6493985a99c4e6106651398659984e61ba6413986999f8e61ca65e398bb49b8e617d24e39848e9d8e69bb25639853e998e618fa4639a7ec9e8e6194a5a3987899a8e618c64a3984dd9c8e6177652398bdd988e61896423984a59f0e61a965c3985359b0e618364c39864d9d0e61db654398725990e619b64439844d9e0e61332583985569a0e6132a48398bf09c0e616ca50398bca980e6148240398fb69ff66126a5fd9858a9bf661c420a94a7ecc2734efb372b12beccbdb4cfb30c6323ecc30ecf7b30a3b2decc312cd7b30a4b25ecc2c6ce7b31f5b29ecc276cc7b3099521ecc2ab4fbb342292eecc2d94dbb30d630fb6537662ffe75d9874795766a3b265d9944f91766e56279d997b6967661bbe69d9a56c9276610fa71d986228318aa3b30ca530ecc3c4c83b30d133f6cc318cbdb309bb376cc5eec9db30c4b3b6cc352c7d8d56d98fad99b6619b646d986259eb6612965ad985359ab6610d624c6a56cc30ece5b322c7051d54b66139a62d9847690b66105a7cd984f696962b9b30e33366ccf49c99b30a533a6cc2b8ca9b30e13326cc322c89b30c633c6cc7f0cb1b30c45346cc280cb43148d984009c3661d9a50d98769983661ba640d986c99fd6610a65f5985a99bd6610664f5985999dd663f2657598bf999d662ed2475987349ed663f9a5b5984d69ad663e524b5984809cd6613c25359aa3898d6617320c90a1acc3b34fab317ff2eacc2c24dab30f0926acc7f14eab33ccb2aacc3b4ccab30dd322acc364cf2b308532cacc20ccd2b30b3324acc5fcce2b31fcd28acc2324c2b3176920acc39a4fcb309ad2f2cc7ef4dcb30f19272cc3a3cecb309e12b2cc7ca44d0166598789919661a260c62bd2ccf64412015a5984e69a9662ffe4a5985de9c9662f7a52598fde989663fda425986ef9f1661d1e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65958625916562e967995875596656169669959fd0926561bd27195a350827a2a32b0c45064c586561e060c62a0cac27d4fd2b09cd2f4ad8a54dd2b5a15274ad2c64ed2b0a2b2b4ac38accd2b0c4b234ac252cf52b0eab2d4ac7cecd52b0e4b254ac388ce52b3fa1294ac2db41bd162959cd390a56c12a7c95b18c97256e92a6c95a58c932565cce4514ba4ac2734a92b0a2b324ac38ac892b0c4b3c4ac252cb12b1f3b344ac392c912b0a23384acfe84a12b0a1d04f458256139a4095ad0a9fc56155a5f15a58c9bc5672a20cdaa78ad9c14ee2b1f490bb455c563eb66715b0c891c5618967b15849e96c5618760efcb58ac3b34962b17ff398ac3424a62b0a25318acf32c862b0dd33e8ac7fe4ba2b0853368ac5fcc9a2b7a153a8ac7f34aa2b0ead328ade4541b3d45159a8b8b05af22b09cd2c8ac5ffcd22b0bd5248ac7fd4e22b6415288ac86acc22b0aad208ac252cfc2b0e3b2f0acbdb4dc2b0df7270ad0d64ec2b0bb72b0ac3764cc2b38e1230ac8244453d7a1584769f052b42b09cd350ac3764942b5415390ace25ca42b0aad310ac388c842b0f03136b5f056139a5c158bff9b056882a4c1585569d056c82a0d9eaa0ac3764552d641585ea94112882b17ff3c0ac28f4b02b0d9f340ac2f54902b1ff5380ac86aca02b094b300ac38ec802b2f6d3ff2c3bf4bfcb0df737f2c37649fcb732505db5df9614a217b0abf2c20242f6167e5860091f96139a7be58bff96f96acca6be586fb92f9613b273e5859e94f9681ca63e5b1f490f961dfa7de5861d9779614766de5871d93796189675e5852595796129665e5842591796145679e58fad9679613b669e5870d92796155a71e585b294796adca61e584bf90796edca7ee5852097b9615ea6ee5860093b96dfb25a40bb72c28a470ad56e5876699b962ffe46e5868e9eb96b9ca5ae585b49ab962ed24ae586549cb96115252e5877698b96119e42e587479f396198a4ce4ae72c20ccd9cb69b12ab2533962ffe74e585a4953963eda64e5850191396178678e58785963961b2668e584c9923961be670e5995394396149e60e5a58c92ec281cb09cd3fb2c5ffcbecb0a1337b2c324c9ecb66593bb2c25fcaecb09bb33b2c2eec8ecb0d1d3db2c312cb6cb094b35b2c3b6c96cb0cdb39b2c2ab4a6cb0b6531b2d559486cb0b693eb2c5da4bacb08a936b2c2d249acb0e8f3ab2c29f4d4f155658491995962ffe456584199e5961c66596586c99a59614a6496585459c596191651658be1985963f8641658fc19f99614065e6585519b9963eda4e6584819d99618520a4eab32c3004cccb0ab12332c2734f4cb17ff2d32c2244d4cb08192532dcc94e4cb6da52932c3a3cc4cb0ed92132d4e94f8cb66592e32c26ecd8cb0dbb2632c2eece8cb17bb2a32c312cc8cb0a4b2232c252cf0cb0d4b2c32c372cd0cb0c1b2432c326ce0cb1feb2832c336cc0cb089b2032c2ab4ff4b0a3d2fd2c2d94df4b0a7d27d2c2654ef4b08552bd2c5e54cf4b0bf123d2c2044f74b0d012dd2c2d04d74b089525d2c2a54e74b0975070a54e96e56263a5aed290e9618fa7da5853e94012bb4b093d19935b696139a4da58bff9d696431e55a584549969612fe45a586499e696ed4a59a587349a6962e9249a5aa529c696149e51a5851e986961bf241a585569fa963eb65ea586259ba963e764ea5857a9a462ed4b0bff2b52c5ffccd4b1fff2352c20ccf54b0a332d52c364cd54b08532552c3b4ce54b08b32952c7d4cc54b0cf32152c87ccf94b0d112e52c7d14d94b0a912652c2964e94b0abd066a552962ffe64a585a4912962e9278a58527962961bf268a5857a92296139a70a5a39294296155a60a58fad9029619b67f25862597c9612966f258f9d93c9617767725871195c961446672586418fc828e4b0b653d92c3a0cb64b1f6d3592c388c964b27f704ed5cc961002532584e698c962ffe432586849f496178a5d259e659b4961da64d2584e99d4961ba655259375994961b2645258bc99e49610a6592584bf9a4961066492586599c4963f2651258649984963fea41258ffc9f89643565e259e8d9b89612964e2585569d8961c765625851e998961dfa4625876c9e896197a5a2587479a89611524a2587349c89614b252258fa488a82c44b0ecd2112c2734f84b17ff2e12c367cd84b60452612c3694e84b0ba52a12c2a94c84b0ed92212c2764f04b0e8f2c12c37dcd04b218f2412c25fce04b0a5d2812ddf14c04b3ccb2012c374cff8b50452fe2c214cdf8b0aad27e2c5fcc468177c5876695f16139a67c58bff91f16e38a7bc585a996f163ea66bc586c992f1610a673c584c994f161be663c5851990f163f9a7dc5940d977161d5a6dc5846493716135a75c58556957161cd265c5ba22917163eb679c58b9496716190a69c5862592716ae8a08ceb8e2c2004a38b0ecd30e2c2734838b0bff3f62c5ffcbd8b61453762c7ca49d8b17293b62c233cad8b7b453362c364c8d8b08333d62c2eccb58b0e733562c7dcc958b0c0b3962cd24ca58b09e13162d9c14858b09013e62c3c74b98b0dad3662c31a4998b0b933a62c7e4ca98b0c533262c3ab4898b48d93c62c5e4cb18b08533462c294c918b0aad3862c32cca18b098b3062c36cc818b1f5b3fa2c9d4cbe8b17d937a2c312c9e8b08253ba2c28e4ae8b1f3b33a2c2bd48e8b253b05275ed1610025b4586589ad1617fe4b458bff9cd163ffe534584c998d161da6434586f99f51612025d459c539b51613c24d4586489d5161d2255458788995161732454586889e51619aa59458bd89a51611e6494584c29c5162f2651458b9983862c28b0ecd20a2d8914fc8b0d932f22c3b4cdc8b08b32722c37ccec8b1fcd2b22c2324cc8b0e692322c28ccf48b08532d22c33ccd48b21f32522c3444e48b1f452922c32f414b1624585ff9091610667c458605971161cd26c4585b49311611920f1cba22c2004a88b17533222c7d4c888b17933c22c214cb08b17333422c28cc908b0f193822cfa7c1cd150458ffa8f46ac08b09cd2022c5ffcff0b) (ReplayFast.packedGroup 6 0x7a18b946da234a51b748d3146c5ffc851b0d9f3e46c2f54b91b0efd3646c2ef4991b17bd284c5d236139a548d8bff99236155a448d8fad9e2361896588d861d93fd2d11b09cd2446c5ffce11b0b3d2846c24f4c11b0df72046c5df4fe1b20912f86c367cde1b62192786d4434ee1b3f6b2b86c2edcce1b38e12386c975cf61b20c12d86c8a7cd61b36c12586db684e61b29d72986c2ab4c61b63e92186db084fa1b44f92e86c7d6cda1b08db2686c336cea1b54692a86c312cca1b0a4b2286c252cf21b0c1b2c86c30ecd21b1feb2486c38ace21b2fe1230654436fc1a610d926f90436ca326d18bf06c2734bc1b0aad3706c336c9c1b094b3b06c38acac1b4b193306c3bd47a35460d86009e83696325a0d8bba9a8363f4a4a0db6069c836112a520d86e0988361482420d86949f0361a425c0d859c834c2d81b0c012606c3c841c29740d84e6950362ffe640db8fa91036176e780d8fbc96036efea680d8425920361696700d8625940362e96600d861d9003615b67ff595f597fd62ffe6ff5851e93fd66f2e0efcbbfac2734afeb17ff33fac367c8feb0bd53dfad97d4b7eb082d35fac28f497eb0b6539fac3bf4a7eb0e3b31fac252c87eb0e1b3efadd7d4bbeb605536fac22849beb0ef5054a5d7d6180255f58fda99952cbeb09cd22fada7d4f3eb0efd2cfad5dd4187569f58fde927d6e5625da4b8fadfbd4a3eb3fa130fac5ffc83eb37971c705fbd6139a5ef584489bbd6beea4ef584259dbd61c9656f585a599bd6189646f584a59ebd62e965af586e59abd61d564af587759cbd6193652f5861d98bd61c5642f5878d9f3d617765cf5856d9b3d613d24cf586f49d3d6135254f58556993d6963244f5851e9e3d6105258f58bb69a3d6179248f5b8ba9c3d618fa50f584ac983d6102240f586319fdd6148a1fa4afbac2734deeb767527bad1dd4eeeb0eab2bbac312cceeb1f5b15f551dd618027b7584e696dd613d26b7586f492dd613527375875494dd6155a6375852090dd63eb67d75866d975d61b826d758560935d61896757584a5955d61dd66575864d915d6187679758715965d61e36697585dd925d6bb4a7175877e945d61daa6175863e905d612b27e7584ca979d618c66e75852a939d611c67074bb3ac2734aceb082d333ac28f48ceb17ff3d3ac31f4b4eb0a7d353ad49d494eb0d9f393ac2f54a009527585e4989d61bd2427587559f1d613565c7586d59b1d618964c7585259d1d6129654758515991d61376447587359e1d613d6587586319a1d6188a4875b75a9c1d696321fa4a83ac2734c0eb17ff203ac5d64ff6b1f592fdac2364df6b0e8f27dac37dcef6b0bb72bdac2cf4cf6b6cb523dac7ef4f76b61b52ddad16d4d76b0aad25dac2f24e76b0de929dac3aacc76b09ab21dac312cfb6b0a4b2edac26ecdb6b0e6b26dac276ceb6b0c7d2adac318ccb6b0c45215a516d6180279b58fad966d615b669b58625926d62e9671b58755946d616964994b0dac2734836b0c7d3f5ad9ad4bd6b4d9505565bad615624eb587629dad61cb256b5ae8c87dc2cd6b0bc9235acfe84f56b0e4b2d5ac252cd56b0e2b255ac2eece56b4b19295ac318cc56b0c4515cb50ad613327cb586ca972d61b061f6cb65ac3bf4996b0c3b3a5ac312ca96b1f5b325ac7ef4896b09cd3c5ac2ab4b16b0bc9345ac29f445ad48b586499c2d6fc6a50b58450982d62ffe40b586cf9fcd6139a5f3585ea9bcd614ba4f358ffc9dcd63fea5735aa9a99cd61b4a4735b20a9ecd643565b3584a59acd617764b35ba9a9ccd6155a53359b8e98cd63e764335855d9f4d618965d3586a59b4d610964d35848d8b3daea6b0b6524aa554d6139a6535ab8a914d6ae427935a58c964d64356693584a5924d61c767135877e944d6147a6135849e904d6cd220aacbf1ac5ffcbc6b7235371ac29741b3d4e3584009d8d6196256358bff998d61522463587489e8d614fa5a3587479a8d61a224a3587088ed82e46b47d5291ac29e4c46b7435211ac3764f86b6c352e1ac27d4c5296c3584e6930d6105a4194ba1ac5ffca86b0bb7321ac39e4886b0d793c1ac233cb06b0a4f341ac5ffc906b3797381ac5ffca06b0d9f301ac7fd4806b3d173feac7cecbfab0abb37eac312c9fab0d4b3beac28acafab091b33ead2c6460b547d586009ef56139a5bd58bff9af56d62a4bd586cf9cf5617aa53d5a5aa98f56154a43d5877c9f7561bf25dd58bfc9b756119e4dd585279d756176e55d5846c99756a9aa45d5877e9e756187659d5851d9a7561c7649d586259c756149651d584a598756109641d5858d9fb563eb65ed584dd9bb5615364ed584ed9db561c3656d5a66a99b56105a46d585b29eb56c0aa5ad58fda9ab56ddca4ad5854a9cb56148252d58fa098b56168242d58fb69f35610aa5cd587819b3564fc20994a66ac2734e9ab52d90556553562ffe64d5859e91356147a78d586fb963562e9268d5a96c92356139a70d58bff94356e56260d5855690356bb4a7f558fad97d561d1e6f55862593d561a8a77558b9495d5618766755873491d565fc27b55841996d56197a6b5596d38377a96ab17ff39aad2e54a6ab0bb731aac236486ab7c553eaac3694baab52d936aad81549aab1fb53aaac2734aaab465532aac2ab48aab0b653caac8b6cb2ab094b34aac2eec92ab415538aac288ca2ab0e2330aac378cc329415586009f9563e765e55855d9b95618964e5586a59d95610965655848d99956ddca3af8a32ac7d6cf4ab0cdb2d2ac312cd4ab094b252ac7cece4ab0bbb292ac288cc4ab0e23212ac378c53597c55a96c97156139a6c55b9589315680aa7455877e9515618766455871d911561896785584a5961563eb66855865d92156155a7055b02a941563f6a2496b02ad9f94c449405584e69fe562ffe5f95859e9be56147a4f95849e9de56bb4a579586fb99e56155a4795b0c89ee561d1e5b958fda9ae56db4a6224a5cac2734e72b0dd929cace384c72b209121cade864fb2b229f2ecac2ab4db2b0af52a3453656180275958fad9565615b6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c9338ec33948e3b0be105e05ec76a19a5b1d98289ac7652a26658a58ec5ffce63b611d298ed54b4c63b76ed218ec5d64fa3b1f592e8ec2364da3b0e8f268ec37dcea3b0bb72a8ec2fe4ca3b50cd228ed16d4f23b66592c8ec26ecd23b0c4b248ec3aace23b09e9288ed33341bd1611d8bff90476123a7e1db3469787697da6e1dbdd6938761d9a761d8491958762ffe661d846c9187661267a1d84c9968763f266a1d8729928761b26721d84299487612a6621d857c9087613f27c1d8419970761ce66c1d8785930761ba6741d84c5950761016641d846791076149e781d9e65960764aa2681da7f6920761a06701d8481940763f9a601d85519007619527fed8ba297fb612d26fed861c838929fdb0ecd3bf6c370cafdb471933f6c390c8fdb0e853df6c7f34b7db26a735f6c2b2412d14bed8bff9cfb61b3e53ed9fc098fb63eb643ed866d9f7b615b65ded86259b7b612964ded8ba59d7b61dea55ed8be5997b6183645ed87159e7b6169659eda58c9a7b63e6249edbf76822c2e3db1fd128f6c2f44c3db0a4120f6c25443ee17eed860097bb656426eed8fa88d5429ddb095d06cf5dbb6aa5a56eda7b699bb6114246edb3469ebb62ffe5aed86cf9abb6b9da4aeda8669cbb62f4a52edb32c98bb6177642ed84a59f3b61dea22daae76c2694d9db642d2676c3bd44e9574ed855c953b610720e24b276d433489db66593c76c26ecb1db0bbb3476c312c91db094b3876c3aaca1db0e4b3076c336cbed940ed9f689fdb647223092afb6c3004dedb472d04e653db62ffe776db63695db61a12676d9e6591db61da67b6d86e996db61b266b6d842992db61066736d8fc994db62fe6636db34690db6c2da7d6d9f68975b6176e6d6d85fc935b6a19a756db32c955b61376656d85dd915b6532e796d8625965b61296696d8fda925b61d56716d8725945b619b65f2cb0b6c5ffc82db4a6d3f36d4334bcdb66593736c26ec9cdb0bbb3b36c312cacdb094b3336c306c8cdb0e4b3d36c336cb4db0d9f3536c3bd4cd594a6d8bff9c9b617f2526d84fc989b6176e426d85279f1b649965c6d995382da2d8db4cad2636c2694e8db17252a36d9a34c8db17ff2236d90b4f0db5bad2c36c367cd0db73ad2436c5ffce0db1fb52836d7eb4c0db0e8f2036d30b4ff5b452d05db57eb6a75a6fad861d93eb61c7677ad862595eb6129667ad842591eb63eb666acbdd6c2fe4176d5bad8bff9aeb61b3e4badb1d69ceb617f2532ca9d6da7d41df963ad8bff90eb63f6a7dada6d6976b6176e6dad9c709d0b29b5b3ed13ad6c37ccab5b0d9332d6c2d4c8b5b7ead3cd6c7d6cb35b0cdb34d6c312c935b094b38d6c29aca35b086b30d6d91c4835b0c7d2d565fab6e55a5ead861d9bab61c764ead86259dab6129656ad842599ab6180246ad84e69eab692e25c98ad56c5ffcd55b0e8f2556c7fa4a99972ad84e694ab62ffe62ad97b690ab6bfea7cad86fb972b6155a6cad90c78b9da995b50cd3a56c5e94a95b66593256c26ec895b0bbb3c56c312cb15b094b3456c3aac915b0c1b3856c392ca15b0cdb3056c5ffc815b5d2d3f96cde5cbe5b0c013796c27349e5b17ff3b96c367cae5b532d3396cdb048e5b5fcd3d96c8304b65b0ea93596c37a4965b09a93996c80841481532d8bff98cb6176e432da96c9f4b6cfca6044ae96c5ffcda5b1fb52696d9a34ea5b359b06cf554b6174a652d8552943328a5b612d3c96d4334b25b17a53496d9964925b0bbb3896c252ca25b668d3466584b61962412d8bff9f8b615f25e2d84fc9b8b6119e4e2d85279d8b61a8a562d8b94998b616d2462d84199e8b614665a2d86c99a8b610a64a2d87699c8b61516522d86b9988b64aa2422d87129f0b6190a5c2d85429b0b648c23620a616c3764bb99742d9b60950b63f6a274ab216c2734885b0c1b3c16c386cb05b0c4b3416c252c905b1f5b3816c38eca05b0efd3016c28f4805b093d3fe6d946415595fcda8669bf36ef9a4fcd934b99962ef9b50cd2be6c344ccf9b665923e6c26ecf79b0dbb2de6c2eecd79b0c4b25e6c292ce79b094b29e6c3aacc79b0c1b21e6c7f6cfb9b0cdb2366577362ffe6dcd9bcb937368b9a75cd85fc9b632ab9b0d7332e6c262c7f7545cd8bff9e736134a59cd86899a736ccb249cd84dd9c7361b7651cd85dd98736189641cd85259fb3612965ecd87559bb3618364ecd8fed9db361c9656cd866d99b361b3e46cd9b609eb3641825acd86f49ab3618024acd84e69cb36103a52cd855698b361afa42cd85b29f33610525ccd844a9b3361bca0a40a666c2734e99b0bc91848553367ed664cd9a49913361bee78cd857096336167a0e98b466c5ffc919b0d9f3866c3bd4435550cd8bff98336db1a40cd85ac9fd361b4a5f4d86ec9bd361db24f4d84ec9dd36176e574d874799d361bee474d8fbc9ed36431e5b4d8bff9ad3611424b4d98499cd361b3e534d84c998d361726434d8fc99f5361ca65d4d85ea9b5361b264d4d8bc99d53610a6554d84a9995361066454d8fc59e5361316594d84059a5364aa2494d9f689c5361dea514d90d5985367a36414d84a59f9361c565e4d85dd9b936cc9a4e4d84259d9361896564d860d89d2acc9b09cd2326d6934f49b704d05565693618026a4d8558929361d9a724d8bff949361d5a624d85b2909363f9a7c4d854a9713611526c4d848d9313612d2744d86a5951362e92644d841591136149e784d8458961363e62684d8ba8921361aa22158b826c3b34a09b09233026c5ffc809b08ed3fc6c2ef4bf1b32f737c6c5ef49f1b1fcd3bc6c318caf1b091b33c6c377c8f1b08c93dc6c298cb71b0d4b35c6c25a4971b0aa339c6c20aca71b172931c6c826c871b1f313ec6c233cbb1b0831041f5b636139a4d8d8bff9d636a0ea558dba06996361d1e458db9469e636105a598da3469a636176e498d8fbc9c636bfea518d861d986361c76418d86259fa3612965e8d84259ba361c364e8db3469da361b3e568d85b29f7d2cd1b17ff1bcb51a362ffe7a8db0fa96a361b3e6a8d85ea92a364122) (ReplayFast.packedGroup 6 0xc633081c311419c54103870182a8afc070ab12f01c3764dc0720812701c2574ec071f5b2b01c236ccc070cdb2301c2b6cf4070c4b2d01c292cd407094b2501c5d2ce40717cb2901c3aacc4070eeb2101c23acf8070a5b2e01c38acd8070bbb2601c2d2ce8076f212a01d97f4c8070a792201c25e4f0070b792c01c5d3cd007084f2401c2dd4e0073fa12801db274c0070dd12001c9f04fffb1f712ffec2d34dffb178527fec304c3f4977fd954f95ff61bb27bb0b3feddec4d7f947fdb7908e162f7fb1f7d2dfec2df4e9616bfdb1fe92ff6e96273fd86d294ff618626a08b1fec273487fb5dfd3efec5cb472815dfd9fc0926f2dbfb1f8d04da537f61de20810bafec30ecabfb51a11780597f6111a45fdb93e9e7f6a3fa59fd867a9a7f6e96249fdbbd89c7f6df6249bca8fec2364c3fb0cf520fedd2c4fdfb77b12f7edbec4ddfb4bbd277ec327cedfb5afd2b7ec2cf4cdfb58fd237ec7ddcf5fb26eb1e6556bf6139a6afdae7e92bf6de4272fd849594bf61a9662fd844d90bf6132a7cfd84f69bac2b9fb09cd367ec2b3499fb0e5b3a7ec27b4a9fb0c4b327ec2ab489fb0b1b3c7ec26549d6158fd84009a3f6196248fd87669c3f6139a50fd8491983f617fe40fd8bee9fdf6167a5f7d851e9bdf6127a4f7d8fbb9ddf6155a577d863199df6431e477d9af59edf64dd65b7d84769adf615c64b7d84299cdf61a66537d8f9998df61ae6437d85b99f5f62ee65d7d85859b5f613164d7d8bf49d5f69bc2557d86de995f64aa2457d85519e5f61b0a597d87129a5f65af6497d858c9c5f63e92517d8464985f61bc2417d8fe69f9f62f625e7d86f99b9f610164e7d85889d9f61812567d86c9999f612a6467d86aa9e9f610665a7d87299a9f616d24a7d8fe082402e4fb0c01293ec2734c4fb0923213ec3194f8fb0e652e3ec2cb4d8fb0a6f263ec7dd4e8fb74b12a3eddec4c8fb3941223ec2364f0fb4bbd2c3ec5e54d0fb1f95243ec5f74e0fb0b3d283ec24f4c0fb0ae1203ec5ddcff7b0c632fdec863cdf7b35eb27dec2b8cef7b08532bdec34cccf7b1f3323dec262cf77b17e92ddec2a8cd77b0d85058c52ef6193673bd854d94ef6189663bd852590ef614567dbd84ad976f6de423d00b6decb48415994dbd84009d6f6714e55bd8f94996f61be645bd84809e6f61b2659bd86a09a6f616a63492a4dec8204196d71bd841082422a37b17ff30dec7efc837b0a7f3f5ec5e1cbd7b0967375ec7d5c9d7b0b2f3b5ec3bbcad7b09ef335ec24fc8d7b48b53d5ec25fcb57b699d355eda574957b513d395eda4f4a57b76ed315ec2474857b615d3e5ec2edcb97b668d365ed4b64997b62253a5ec5ffca97b0d9f325ecfe04897b1f5b3c5ec236cb17b0cdb345ec312c917b0a4b385ec252ca17b0c9b305ec7f6c817b0f1b3f9ec2ffcbe7b17ff379ec7ffc9e7b0cbd3b9ec2df4ae7b5f39339ec3a3c8e7b3f6b3d9ec22a4b67b0b69359ec20cc967b0a33399ec364ca67b0853319ec264c867b0ed33e9ec24ccba7b08b3369ec7d4c9a7b0cf33a9ecf32caa7b0be9329ed4d748a7b289f3c9ec35f4b27b0cd5271a5a4f62ffe493d846c9c4f6c2ba0bb6a89ec5ffcc27b1fb5209ed9774fc7b0ea52f1ec5c94dc7b763d271ec2364f759763d8bff958f6edda663d848e918f6f75a7a3d8bff968f610d26a3d86cf928f617aa723d9fc0948f62f3a623d8fad908f619b67c3d8625970f612966c3d8f95930f614d6743d8775950f61936643d8715910f610d6783d878d960f6afba683d8747920f63fd2703d9fb5940f69aba603d86fb900f6119e7fdd859e97f76e7626fdd874c93f76193277dd8bf0824a2afbb0b7d2f9c59f76196247dd9af59ef764dd65bdd8ba49af76190a4bdd84299cf76799653dd869998f763e6643dd86b99f77613165ddd8bf49b7764aa24ddd870c9d7761c4a55dd86f08d7a2cbbb17ff22eed4334f3bb091d2ceed9974d3bb0bb724eec2364e3bb0cfd28eec3004c3bb0ab120eec5ffcfdbb0d9f2f6ecfe04ddbb179d276ec7d6cedbb0cdb2b6ec2b6ccdbb0c4b236ec252cf5bb174b2d6ec5f2cd5bb1f2b256ec29ace5bb0c9b296ec38acc5bb086b216ec3c6cf9bb0b4b2e6ed2c64d9bb5b5d266ed9374e9bb17512a6ec35445ca564dd8bff91376149e78ddb5ae96376a1ba68dd8bee92376167a70dda3c4837daa1bb5f39306ec300481bb17ff3faec3a3cbebb1fe937aecfdac9ebb4d5d3baec37dcaebb08cf33aec2a648ebb5a5d3daec5f84400d5b5d93aa83002d6bb0c0125aec24a4e6bb0861157b54d762ffe635d9fb590d7617d27d5d865e9757610fa6d5d944f8377a9abb3f6b3aaec5ca4aabb0d4532aec2da48abb08333caec364cb2bb0cbd250c5a5762ffe495d853c9c5763ef2515db32e82edac2bb0bf9332e5057619627e5d9b6f9797615a277e4b72ec30549cbb0d4d3b2ec2ed4acbb0a350bda599762ffe465dbbce9e9769dda425cad2ec3004d4bb0ab1252ec7cc4e4bb08b1292ec5f44c4bb0dd130f650976139a7c5d8bff97176edda6c5da866931762eb2745d8fac95176ccb2645d8747911761bee785d84dd961761776685d92b3921769b2a705d8625941761296605d85e4901761d567f9d872597e76155a6f9d9fd093e76135209e8bbcec5ffcaf3b097933cec2de48f3b08cf3dcec293cb73b539d35ced4334973b7b1d39cecda5cccb1539d904098e763eb6439d866d9f67615b65d9d86259b67612964d9d8ba59d6763e96559d8be5996761c56459d85a59e6769632599d9fd094272d33b17ff24cec2284e33b4b1d28cec29e4c33b1f7920cec25e4fd3b0b792f4ec2edcdd3b08cf274ec293ced3b0dd92b4edec74cd3b2081234ec7d6cf53b0cdb2d4ec2b6cd53b0c4b254ec252ce53b174b294ec7d2cc53b17cb214ec38acf93b0b4b2e4ed2c64a1396c9d8600932761562749d8698952762ea2649d86a8912761482789d8fb8962761b52689d85629227611d2709d869c821e2a13b0c01304ec2ac4813b08d13f8ec34c4be3b17d1378ec37449e3b0a413b8ec7dc4ae3b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x681384469204e1aca7013bbd19404e159a6013872d9004e1ab67fe3862597f8e12966fe3842593f8e3f9677e3870d95f8e116267e38f9891f8e56427be3854a96f8e3ea26be3859092f8e14ca73e3852e94f8e17ae0a40b1f1c3b3487c709233ef1c2ffcbbc71fff36f1d138c9bc709fd3af1c37f4abc70bfd32f1c5d1c8bc709e73cf1c2ebcb3c7091f34f1c26fc93c71f7f38f1c2bfca3c70adf30f1c217c83c70bc33f71c3a4cbdc717d53771c36249dc7091d32715db8e17fe56e38fff99b8e19fe46e384ff9eb8e1e3e5ae38bf39ab8e13be4ae386ff9cb8e2f7e52e3843798b8e198e42e3871b9f38e14be5ce387499b38e2faa4ce386c49d38e730254e39fc09938ea30661e0a271d03b4f1c725512c71c5f0cd1c71fc32471c5e0ce1c70a032871d260cfec560e3870d9038e1b4a2ebcbfb1c3004bec70ab137b1c2ffc9ec71fff3bb1c3624aec7422333b1c25548ec740a33db1d1e0cb6c752c335b1d350c96c741c339b1c2ac4a6c70bff31b1c7ffc86c772633eb1c2d7cbac708df36b1c337c9ac708873ab1c215caac70c2f32b1c25bc8ac70e933cb1d058cb2c70acd34b1c333492c70c8d38b1c2a34a2c70c4d30b1c21345cb14163872d9f98e1ab65e6386259b98e12964e6385159d98e3eb656638fe59998e1c3646639fc09e98e774e5a63ae4c9a98e444e4a6385f28d3eae4c70ab12931c2ffcc4c7088d2131c3594f8c777a32e31d518cd8c74ba32631c2434e8c75943055f5518e17fe6463874b9118e179e786386579618e1d5e686387499218e159a7063872d9418e1ab6606386259018e12967fa3842597e8e3eb66fa3870d93e8e7f0266acbbd1c3004af470ab133d1c2ffc8f471f613dd1c3384b747094735d1c3a4c61f14ba385ff9ce8ee34653a384d298e8e1d2643a384499f68e16265da385eb9b68e183e4da385bf9d68e18c655a384dd9968e177645a386259e68e129659a38be59a68e183649a387259a7b2e3470c0128d1c32c4c3470ab120d1c2734fd470acd2f51cccc4dd470e5b2751c256ced470d5b2b51c2594cd470c4b2351c292cf547094b2d51c212cd5470a2b2551c7e6ce5471fcb2951c386cc54708b52151c3c54f9471f512e51c2d44d94708d12651c2ad4e94717e52a51c7dc4c9471f312251c2904f1471ff12c51c2be4d1470d172451c5ec4e1470f172851c2a14c1470e4318ef5028e17fe7f238fff97c8e18be6f238fcf93c8e153e772386d395c8e2f3e67238fe791c8e14de7b23844f96c8e160e6b2384cf92c8e2f2e7323874994c8e2faa6323bbd890c8e6d7a7d2384469748e159a6d2384a59348e1cb6752384ad9548e1c9665238fe59148e10b67923862d9648e1896692385259248e1636712385e59448e1536612384ca9048eac467e23845a9788e3f2a6e238bca9388e3ea27623859e9820aac470c013311c27348c470ce53d11c2394b4470a413511c2ab494471fd13911c2854a4470b313111c38d41b69422386009f08e17fe5c238fff9b08e8b864c23862f9d08e3f3e5423854f9908e1b4e44238bcf9e08e3f9e582385379a08e113e482385839c08e133e50238bcb9808e193e402387499ff0e2faa5fc397019bf0e6d7a4fc384469df0e1cb657c384a599f0e189647c387259ef0e3f965bc3842d9af0e18b64bc385159cf0efb8653c3845a98f0e166243c386728f69afb870c012ee1c2ac4db871f5126e1c2d44eb870a412ae1c7dc4cb8709d1372e5170e180279c385589670e17fe69c38fff9270e8f0671c3a9619470e9a8661c3b7619070e10a27ec38bd397b0eb2860ce6b761c2ffc9d876ac33b61c2234ad870d653361d030c8d870e933d61c3abcb5870abf38615ab0e3ffe4ac385af9cb0e185e5cc2a961c2ffcc5871fff2161c7f54f9870dd5066f5730e18026cc385589330e3ffe74c3a6a19530ee18664c387499130e918678c38fb09630e19c268c3987c8221a91873fd134a15c30e17fe50c384a39830e16fe6942a061c3004fe8709cd2fa1cccc4de870acd27a1c2594ee870e5b2ba1c256cce870d5b23a1c312cf6870a4b2da1c252cd687084b25a1c7e6ce6870e1b29a1c22d4c6870f1521a1c7d44fa870ee52ea1c5f94da870c8733c15350e139a754385ff9550e3ffe654384019150e1dfe7943876f9650e1d263330b4a1c2ffc92871fff38a1d290ca2870cdf30a1c215c8287096f3f21c397cbc870e933721c3b949c871f8d3b21c3334ac870e5b3321c356c8c870c4b3d21c252cb4871f5b3521cfe04b9314a4385ff9c90e111a524386b29890ef086424387499f10e11265c4385899b10e17be4c4386319d10e1dca544384dd9910e1e2a444386258306af0870c012c21c2734d08736bd2421cccc4e087094b2821c2594c0870e4b2021c386cff07085b2fc1c3c54df0708b527c1c3b94ef0717e52bc1c7d44cf070a57052051e0e17fe7b838fff96e0e3f4e6b83851f92e0e12be7383861f94e0e1c7e63838bb790e0e150e7d83872b9760e1c5e6d838fef9360e1d2675838bea9560e1aca65839cc09160e6d7a79839fc09660e12966983870d82a5293070ecd38c1d3c0c610151838552989c2c3071fbb06315060e89067e83b64197a0e10a65c82b741c28c49d07415d07185da0e10025683865899a0e1326468387699ea0eefca0900ad41c2ac4d50709bb2541c7eece5070c4b2941c5d2cc5070e5b2141c34ac563d7c83870885e62b907548306585b20e89064c838fa29d20e1a22352eaa41c374cc90725a734415120e100278838fc99620e146671b0b441c32c491070dd33841c7ccc71255083bf8187eeac1070ab12041c22449bf97f038ba597c0e1a566f20b781c2f4441194f0384919dc0e2f8657038fe199c0e10864102a381dc444f7617b03860096c0ea60609ccb581c273496070e2d3981c5cb416b95303852498c0e1c92430385fc823a2fa070d7b2e81c3b1cda0708692681c33d4cff975038bca9540e1d1a27e0b281c2df42f29450386c482332f2070a7d05475640e1802690385589240e3ec27103867083152a207) (ReplayFast.packedGroup 6 0x727331f9c362487e70bff3ef9c7ffcbbe76ef336f9c26949be70e933af9c224cabe70b1332f9c3bfc8be709473cf9c339cb3e70bd734f9c3abc93e70c1f38f9c2afca3e70b7f30f9c337c83e71f9f3f79c318cbde70dd52ad15bbce17fe4ef38fff9dbce94e656f3862f99bce3f3e46f3842f9ebce1d3e5af386d39abce2f3e4af38fe79cbce14de52f3844f98bce160e42f384cf9f3ce2f2e5cf38bea9b3ceaca64cf39e659d3ceef6254f39b5e993ce129644f387259e3ce3f9658f385cd9a3ce10b648f3865d9c3cecee650f3852f983ce3ff240f396139fdcee5265f7387119bdce7bba4f73873c9ddce4e4657739e8b85d3acee70ecd23b9c2734f6e717ff2db9c2b0cd6e71f7925b9c9544e6e740ed29b9df9ccc6e70aa521b9c2be4fae709f92eb9d8f84dae7174f26b9c213ceae75ed32ab9d3fb4cae70a7522b9c280cf2e70d032cb9c32d4d2e7088d24b9c7f34e2e7083528b9c23b4c2e7173520b9c31b4718d7e738600979ce15626e738458939ce3e6276738446959ce3ea2667385a8919ce159a7a738520969ce1cb66a7384e89986294e752c331395c9ce3f6a5273b5509594ac4e70bff2139c7ffcf8e74db32e39c2bfcd8e70eff2639c251ce8e70ce72a39c2f5cc8e70eaf2239c307cf0e70cbf2c39c2afcd0e70b7f2439c337ce0e756532839cf32cc0e777b12039cdaf4ff67094b2fd9c392cdf671fcb27d9c386cef670b9b2bd9d9ab4cf67091d23d9d76ccf7671f792dd9c9544d76769ed25d9c2ffce76717ff29d9c2be4c76709f921d9c333cfb6768d30727576ce17fe6db3ae89827fa9b671fff3ad9d84ccab670d5f32d9c2d7c8b6708df3cd9c2b7cb3670edf34d9c221c936717a738d9c215ca3670c2f30d9c25bc836756533f59cf32cbd674eb33759d744c13bd4eb385589dace2ffe56b38fbc99ace4aa246b3a0769eace8e665ab3853a9aacef1664ab3971d9cace7f0252b38fad98ace19b642b386259f2ce12965cb38be59b2ce1cb64cb387159d2ce116254b38f98992ce199a44b385a88d1c2f1670ecd2c59c248cd1671fff2459c2be4e16709f92859c7d3cc1670c4f2059c250cfe674fed2f99c240cde670d032799c2a8cee671fcd2b99c5d14ce670ca93a7651cce3ffe7b33843a96cce12be6b33a19992cce15f2733384fc94cce3e9e6333af698313a86670ab13e99cb8ecba673f813699c7d6c9a670cdb3a99c312caa67094b3299c5f2c8a670e5b3c99c38acb26708b13499c7cc492670acd3899c2f44a2670df11ea0584ce1802413385589f8ceb8665e338bc89b8ce3f224e3387389d8ce12e256338fb3998ce1bce463385989e8ce2f965a338fe59a8ce18964a3384a59c8ce1376523386ad988ce159a423386669f0ce1d1a28b0ae19c2734d86774332619c5ff49a857433bc19950cec06664338403910ce111a5462bc19c2ac4b0670a0d3419c2e1c906717573819c2bbca06708bf2431580ce139a4033bfa99ff4e3ef25fd3b9e99bf4e13ba4fd385ee9df4e111a57d386b29b6f2cfa70ab123e9c38acf7a70d5b2de9c2b34d7a70ccd25e9c2634653d73d3860094f4e139a63d3bbd190f4eef627dd39b5e9774e12966dd38fe59374e1c3675d385cd9574e96a665d3bea99174e123a79d39fc09674e16ae69d3841b9274eaca671d39e659474e4aa261d3aa699074e11627ed3b76987cc2bda70b0327f65bb4e15624ed38bff9db4e186a56d3844699b4e16a246d384689eb4e14ea5ad385669ab4e1a2e4ad3865a9cb4e1cb652d3841a98b4e189642d399989f34e14565cd385019b34e3ee24cd3a7f69d34e1ba20f16aa69c5ffcc9a70af92269c27e4f1a70f172c69c345cd1a74fed2469c280ce1a70b032869c29d4c1a70cb52069c20d466617f53a7a997d4eeea66f53ae898331a9ea75d13067f5dd4e1802575384e699d4eef6247539b5e9ed4e12965b53870d9ad4ea6a64b5386329cd4e14ca0f14a9a9df54cc6a70a5d21a9c38dc7f017d53b1389754e154a6c10b6a9c2ffc9aa71fff3aa9c2584aaa70a7b32a9c35ec8aa717fb3ca9c281cb2a70f0734a9c261c92a7084738a9c391ca2a70b4730a9c8d7c82a70d073f29c3754bca70e933729c36249ca739813b29cfe04ff61565385ff9994e3ffe465398499e94e13265a5385c99a94e3f264a5386299c94e1ca6525386c99894e2f26425384299f14e14a65c5384a99b14e1e164c5386399d14e1ba6545384c59914e1b66445384059e14e8d265853853c9a14e3ef24853873c9c14e1af2505397cf9814e1b124053aac99fe4eeb265f93862f9be4e3f3e4f93852f9de4e1b4e57938bcf99e4e3f9e479385379ee4e113e5b9385839ae4e133e4b938bcb9ce4e2e9e5393842798e4e2faa43939cc09f64e6d7a5d9396139b64e12964d93865d8f45aeb2752c33cc95564e17fe659385499164e1d2609febcc9c2ffcb3271fff34c9d744c93270cff38c9c27fca3270f1f30c9c5f9c832709df3f49c37fcbd2717bf3749c21bc9d270cc73b49c38dcad2739813349cfe045b554693867a9ea4ec7c65a93bb719aa4e15264a9386c49ca4e17fe52938fff98a4eba264293862f9f24e3f3e5c93842f9b24e1b4e4c938bcf9d24e3f9e549385379924e113e449385839e24e133e58938bcb9a24e2faa48938ffc9c24e730250939b5e9824e584e409384a59fc4ee2225f138fe59bc4e19764f13876c9dc4e3e625713851199c4e1c46471386879ec4e19a25b138bc19ac4e7bba4b1393919cc4e3fb253139e8b98c4e17b243138ba79f44e2e5209b8ae89d4b0cea256d13854a9344e59ee7e70ba89c2ffcaa271fff3289c7fe48a2771133c89d104cb2270cdf3489c3b7c92270a5d15dd5c44e1802511385589844e17fe41138bc89f84e3f225e1387389b84e12e24e138fb39d84e19ce561386f39984e1162461392909e84e14ba5a138be59a84e3f964a1386159c84e1896521384a59884e2e96421384dd9f04e1ab65c13875d9b04e159a4c1385119d04e507a0e22aa09c2674c827085d05565104e1802781384e69604e17fe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5aeba48c98fa2d5d70bff2575c7ffce5d764eb2975c35ecc5d708572175c275cf9d70bd72e75c30dcd9d708172675c5f54e9d70e932a75c3764d82164eb85ff913ae3ffe78eba075963ae11be68eb866f923ae156e70eb8749943ae1bb260eb85fc8e6da81d70bff3fb5dd5acbed75b6b37b5c2e949ed70e933bb5c224caed70b1333b5c3bfc8ed70b7f3db5cbb5c10ed5b6b85ff9adae3f3e4b6b8bea9cdae54a6536b9de198dae3f6e436b9b5e9f5aea2d65d6b84a59b5ae1c964d6b8fe59f1aaead70bff2ab5c2a94cad709a522b5c2fe4f2d70c772cb5c7edcd2d71f7b24b5c21dce2d717d53608545ae1456616b8715905ae18967e6b84a5979ae1cb66e6b8725939ae8cd6766bb335959ae2faa3858b335c2ffc3f3d466b85ff9e9ae134a5a6b85d29a9ae1d264a6b9eb3821dae4d70cb72935c2ffcc4d7646b0fcf509ae19ea7c6b8600971ae4ab20ab0b635c2ac498d71f313a35dbc0c1161546b992882ac2c8d71fff2235c3a4cf0d70e9d2c35c7e74d0d70e5d2435c3764e0d7606b2835c5f54113d606b8600901ae139a7fab8fff97eae83566fab863293eae1cca77ab84b295eae120e67ab85e791eae12de7bab857796eae3fde6bab868f92eae1b1273ab85fc94eaefb566daab1d5c24f487570e8d0bca5f6ae19ea5daba4d08daf2db57088d26d5c33d4eb570acd2ad5cdaf4cb57095b22d5c252cf3570a4b2cd5c216cd3570b3b24d5c2a6ce357173528d5c5e54c357096305c1506ae7fa27eab862f93aaabd570c013755da13415614eab86009daae139a56ab8fff99aae855646ab85c09eaae110e5aab85569aaae3eb64aab86259caae1b1252ab872d98aae19ea3858a155c7ffcf95764ab2e55c2d7cd95708572655c30bce9570bf92a55c33d4704d64abb055912ae1d2e78ab8bab962aef60668ab86c4922ae1b5670ab84a5942ae19ea36bcb055c273481570aad3f95c7d6cbe570c4b3795c3bac9e570e5b3b95d1cacae570bf9359559cae17f23660a395c2ac4f6570a0d2d95c38348a056b2ba9f492cae19ea77b0b995d260c2f85532b860098cae1562432b85ff9f4ae3ffe5d2b8fc09b4ae10824d2b8bc89d4ae3f22552b8738994ae12e2452b853d9e4ae2f4e592b8fb39a4ae19ce492b86f39c4ae2f8e512b8749984ae2faa412b86ec9f8aee2225e2b86c49b8ae17f24e2b90409d8ae1a62562b8fad998ae189617caa315d4b0cf4571f753515568ae1bb26610b515c273494570bff3915c7ffca457578b3115def2c845709a53e15c2e94b8570e933615c224c98570b133a15c3bfca85709473215c339c88570bd73c15c3abcb0570c1f3415c2afc90570b7f3815c337ca05708773015c318c805709bb3fe5c2eecbf970c4b37e5c252c9f970eab3be5c306caf970e4b33e5c336c8f977e0b143b5ef2e139a5bcb85ff9af2e3ffe4bcbbc259cf2ea39653cb877f98f2e128e43cb85eb9f72e1d5e5dcb860f9b72e157e4dcb85bf9d72e19be55cb843b9972eef6245cb9b5e9e72e129659cb87259a72e1c3649cbbf059c72eda2609cca8e5c7ffcc397774b20e5d532cfd970d5f2f65c237cdd970adf2765c3b7ced970f072b65c221ccd9708572365c30bcf597096f2d65c2adcd5970dd92565c2574e5974f112965d7784c59726bb2165cdc64f997389d2e65cffecd9970a792665c252ce9970cdb1a7d5532efa9664cb84039132e1d2e78cb85e79632e195e68cb8bd79232e2e6e70cb86ec9432e12ba60cb95489032e18967f4b842597d2e3eb66f4bb22593d2e47fa0e1abba5c2ac4ae9709cd33a5c28348e970db73da5c2b34b6970dd935a5c257496970d5b39a5d9004a697094b31a5c7fb486970e1b064a5f52e139a5d4ba3259b52ef2964d4b8ff79d52e1a3e554b85969952eb4c2454bbbd88e502f29709cd2ca5cff44d2974c3324a5c2734e2976a4b28a5ddec4c29736bd20a5c2a94fc97094b2f25c392cdc970e1b2725d912cec970d7b2b25c5cb4cc97394133085192e12c27a4b847d9692e1bb27a0ab525c3004949709cd3925ddec4a49736bd3125c252c84970e4b3e25c36acb8970e1b3625d912c98970a493a25c5cb4a897394111d05912e139a444b9fc09b44af0970c012c25c2ac4d0970bff2425c5e44e0971f912825c39c4c09709712025c7d9cff170ce72fc5c379cdf1717c727c5c3764ef17095d210855e2e1562678b85ff91e2e3ffe7b8b8bd296e2e1d4a6b8b86d292e2eab16738b873894e2e12e2638b853d90e2e2f4e7d8b8fb39762e19ce6d8b86f39362e2f8e758b84ae99842ab1709cd32c5c2ffc8b171fff3cc5d4a2cb3170b5f34c5c237c93170cdf38c5c3b7ca317088730c5c215c83170c2f3f45c25bcbd170ab73745cd91c9d1738273b45c38acad173ac13345d3c448d175de13d45c252cb51736773545c2a5495170de93945c336cc9d1528b85ff98a2ec916428b85e79f22e15de5c8b8ff79b22e183e4c8b868f9d22e116e548b84ae96982c9170bff2245d6c2cf117488b2c45c391cd1170abf2a855222e1562708ba0459422e12c2608b85b89e82a81170ab13f85d1c2cbe170a0d3785c38349e1717573b85c36dcae17174d3385c25749d91470bb7059ec2e1af6720aad85c2734d6170bff2585c201ce6170e972985c32bcc6170eaf2185c5ebcfa1717372e85c2574da1770692685d51a4ea1749191aff5542e139a650b85ff9142edc16790b877f9642e128e690b85eb9242e16fe710b843b9442ede42610bbbd89042ee3927e0b862e9782e1b3a0aacb705de82c9c17720b3b05c275cac170c373305c205c8c17095d2d885e82e148e5a0b8fa39a82e11f64a0b84ae9b042e4176f212905c38acc417094b2105c336cf8173fd12e05dd02cd8170c772605c2574e391740b9fc09a182a81708693205c236488170ea13c05db54cb01730933405c264c90170b933805c7e4ca0170c533005c394c80170d933ff9c5e4cbfe7085337f9c294c9fe709533bf9c20ccafe70e7333f9c2bcc8fe70f0b3df9c31ccb7e70dd335f9c262c97e70db339f9c202ca7e7) (ReplayFast.packedGroup 6 0x677b84b091dee14f67b7b86bd96dee2ff66b7b850392dee168e737bbbd894dee7f020d06b1bdc300486f771bb3ebdd55ecbaf70b8136bdc5e049af71f473abdda5ec198d557bb8bd995ee1d2e457b85e79e5ee2f5e597b84379a5ee584e497b965e87d6ae2f70ab128bdc2734c2f76c7b20bdc5ff4fcf71ffd2f3dc379cdcf70dff273dc7fe4ecf70c232b3dc7cecccf70cbb233dc3aecf4f70c4b2d3dc252cd4f7174b253dc28ace4f70d5b293dc30acc4f70ccd213dc2b34f8f71f312e3dc28244b296c7b8600931ee1562747bb83d951ee3f02647b8420911ee2f22787b8fc8961ee2fce687b8598921eeac562c26b83dddec4a0f736bd303dc252c80f71fcb3fddd5eecbf770a5d37ddc5e749f770a9d3bddc38dcb17557bb860099eee139a47bbb2dd9eeee18ca5bbb87329aeee19024bbb878f9ceee3ff253bb845898eee111a43bb85669f6ee12b65dbb85259b6ee17964dbb854d9d6ee3f2a55bbbb1185e52cb77179722ddcb09c14bd79bb8600966ee156269bb8458926eee3da1f30b8ddc2b0ca3774cdb30ddc7de483775d3b3f5dc361cbd770a67375dc2d5c9d770d2f3b5dc33bcad770ebf335dddec48d773f81074f5eaee77c209ccad5dd350c18bd6abb856692aee1cb672bb84ad94aee189662bb852590aee16367cbb854d9da22b9770ee536fe5b2ee14d64cbb87359d2ee189654bb8525992ee145644bb84dd9e2ee12b63d00ac5dc3004d17709cd245dddec4e17736bd285dc2ab4c177094b205dc3194fe770a652f9dc386c1e296f3b850b93cee431e0916bb9dc2734ae771fa5339dc27e48e770af93d9dc5e3cb6770d4f359dde16c96770d77399dc2cf4a6770e99319dc3264867717e13e9dc29b412515d3bb49d9b4ee100e4d3b84539d4ee2f5e553b8446994eea8c61fcea29dc2764f2770ed92c9dd016c1aed693b8600924ee1562713ba31d944ee3f02613b8420904ee2f227e3b8fc8978ee1bce6e3b8598938ee2f96763b8625958ee3eb6663b9fc08369a8c77088d3d1dc2b34b4770e5b351dc256c94770d5b391dc312ca4770a4b311dc252c8477084b3e1dc28acb87717eb361dc2c6c98770d9b3a1dc7d6ca87709bb321dc2f2c88770a9b3c1dc7e6cb0770d3b341dc31ec90771fcb381dc386ca0770bdb301dd1b6c80775fdb3feddeff4b2055fdb86009bf6e139a4fdba8ed9df6e2f3a57db854e99f6e564247db86b29ef6e14ca5bdb9fc09af6e11024bdb87409cf6eebb653db877298f6e106a43db8b9a9f76e7e6e5ddb84689b76e17064ddb8baa98eaaebb709952aedc3854cbb730f922edd8eacf3b717952ceddb1acd3b70b3d24edc27e4e3b760831bd35476ed60661db84e69076e14de7edbbf3997b6e154a6edb8b9293b6ecbfa76db84f695b6e48a666db92e082d728db709cd3d6dc5ff4b5b70c2d356dc34b495b74d4305ae5cb6ef6a20afaa96dc3004c5b709cd216dc3194f9b70e652e6dc241cd9b7549b05b75336e2f8e74db863b9536e116e64db8b9b9136e11f667fcbc6dc2734b1b7495b346dc7cb491b708ad386dc27f4a1b71fa3306dc2d1c81b71f473fadc379cbeb70ebf37adc5dfc9eb70d2d3badc31dcaeb708d933adc33d48eb76d5b3dadd2d6cb6b70dff35adc7de4e6b54b5b85618aff2e6b70c5f29add9324c6b75d4921adcf32cfab709d92eadc9bac3fed6d5b853c9356e3ff2755b84fc9556e15f2655b86ff9156e129e795b85679656ef0b6695bade887fda92b77f9b38adc5feca2b7080730adc229c82b70e973f2dc2f3cbcb70d2f372dc22bc9cb70baf3b2dc5cdcacb708d9332dc33d48cb71fcf3d2dd2924b4b72e3b352dc309494b71ff9392dc27e4a4b70af9312ddee2484b7086f3e2dc5e3cb8b70d4f362dcbdb498b7785b06bb5d16e2f1e545b86a79916ef0b6445bade8835daf0b726eb2c2dcd7acd0b767dd242dc3214e0b73ccb282dc214cc0b70d452ae65016e431e0a0ebfcdc3004bf370ab137cdd1e6c9f3717913bcdc7e44af370cf533cdc944c1661479bb84d9ee6ed1365b9b85ac9ae6e154a4b9b84ec9ce6e1db2539b853798e6e173e439b85839f66e8b365d9b86bd9b66e19ea4d9b9b5e9d66e1296559b87259966e3f967e72a2cdc32dcf3371f772ccdc343cd337085f24cdc3a7ce337179728cdc863cc3370a5f20cdcbe7cfd3777b12f4dcdaf4dd37094b274dc392ced371fcb2b4dc32eccd371f31234ddaa6c11617a9b878796a6e431e0cf6b54dc273495370a23394dc388ca5373ddd314dc9c8c85370e833e4dd7aacb9370aad364dc34ac99370d433a4dc5d2cc305549b97019926e12b6449b85259e26e1536589bb1d58914ad1370b9f244dc341cf761709b85fa9426e5c76609bad309026e154a7f1bbb8d97c6ee9626f1b84b093c6e1af63778bb8dc311cae370ed71bbc59c6e17fe471b8fff9ec6e11425b1ba08d9ac6e11ba4b1b86239cc6e2ece531b876b98c6e115e431b8bf79f46e3e7e5d1b86bf9b46e2efe4d1b8faf9d46e1d26551b8bea9946e1b12451b9c4f9e46eef62591b9b5e9a46e173e491b9fc09c46e1296511b90d59846e154a69a0a08dd502cfc37462b2f0dd4cacdc37726b2b0d5386e1bb2761b8bea99842ac370bff330dc7ffc8c370d893d0dd506cb4370863350dc2e1c94371757390dc2bbca43708bf310dc2afc84370dbf3e0dc2d7cb8370db7360dc3a4c983717d53a0dc2fe4bc31541b85ff9906efbd6441bac0d9e06e1d267beaac0dc7ffcd037701b240dc221c87d5701b85ff9406eefd6601b874b9006e195e7feb875797fae2f5e6feb8b9b93fae2faa66eabbf5d9facafd708fb21f559fae17fe47ebadf59efae128e43eaadf5c3764d7d717d525f5d0face7d7096129f5c291cc7d71f47360850fae19ea49eabef5c2ffcbbd71fff36f5c281c9bd70bcf3af5c25bcabd71fef32f5c307c8bd70d1f3cf5c22dcb3d717d534f5c3a4cb45549eb85ff9c7ae3ffe51ebb575987ae1d2e41eb86179fbae195e5eeb87579bbae2f5e4eeb8b9b9dbae2faa56eb874999bae1bb246eb85fc9ebaece56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8532733c254ceccf0f0b2b33c262ccccf080b2333c9544e6557a6787199699e7a4e6a6785299299e14867267864585f0aa4cf453b0b9b5899e1b1267a6a133c3624f8cf778710405719e41026c6786c4925ea98cf0a313a33c38c4a8cf0ad13233c3b44ed05446784e69e19e115a58678bd19a19e1b124867867a9c19e111a506785669819e1cb6406786ad9fe9e18965fa784a59be9e10964fa785159de9e3f9657a79fd09f1aacf4f1fff23d3d769cf74f0d5f2dd3c7d7cd74f0adf25d3c3b7ce74f0f0729d3c221cc74f17a721d3c215cfb4f0c2f3a385769e10026da786589369e2faa75a7b17d9569ecbf665a7a1939169e12c279a785b09669e2ec269a7853d9269e1af671a78bfd9469e140e61a786a39069e168e7ea78fbd97a9e11b26ea7867a93a9eebfa76a7bbd895a9e6d7a66a7b65d91a9e12967aa7872596a9e1c366aa7865d92a9e9f4672a7bf9394a9e118e62a78ffc90a9e584e7ca787119729e14466ca79e819329e7bba74a78bc19529e1db264a793919129e1df678a78fec9629e7a2e68a786fd9229e1cf270a786a29429e2e5260a791799029e4a5e1798bf93c2b0cbe4f1f793793d081c9e4f689b3b93cbdb4ae4f0ed93393c33ec8e4f0efb3d93cedacb64f08533593c7d4c964f0ab33993cc584a64f0bc53193c32f418b14327ae939f49e11b250c6ae93dd49cda4f0cf52693dde8c160d752786009549e139a6527b4e39149e18ca792787329649e195a692787539249e179e712786779449e123e6127868f9049e19027e2784c09789e145a6e2785969389e116e7627a9139589e19ea662784489189e6d7a7a27ba589689e12966a2785529289e15967227971d83982a44f08913113c2474844f55c73e13d526cb84f36bd3613c252c984f0acb3a13c3984a84f0a5d3213c3c7c884f1f793c13dff1cb04f17773413c2764904f0b3d3813d97f4a04f09bb3013c312c804f0c9b3f585ff1e15625fc784489bf1e10324fc79fb59df1e6bd657c7848799f1e10a647c7876c9ef1e1a665bc7b2fe9af1e2fd24bc784dd9cf1e772a53c7862598f1e3fe243c78fd89f71e1b965dc7864d9b71eb9064dc784089d71e2fba0854aae3c2244cb8f0bf522e3c5fd4f38f0e612ce3d0fec16b969c785589271ee18e71c786829471e160a61c787829071e114e7ec7874b97b1e1a5e6ec785d793b1e2f5e76c78b9b95b1e19ea66c7a66391b1ed2f67ac7843796b1e3ef26ac7857e92b1e70b272c784ad94b1e2eb662c7852590b1e2e967cc784559731e1cd66cc785f59dcea998f58c73a63c7de4a98f78c73263c27e4898f0af93a2d5e31e8a7657e8ac63c21bcd18f1ff92463cb8ec3f9d70c7b0639431e19ea4cdab063d6d1c818f0a673fa3c2d5cbe8f0ebf37a3c33d49e8f77b13ba3cdaf4ae8f094b33a3c392c8e8f0e1b3da3d3e8c1d3d5b4786009ad1e15624b4784489cd1ee30e53478fc098d1e2f2243478fc89f51e13ce5d4786f39b51e1e024d4785409d51e19ea5547abc39951edf0e45478bf39e51e3ef25947b4239a51e2e62494785529c51e2e4a514784fc9851e15f2414787139f91e1a4e5e47bc2d9b91e104e4e47859e9d91ec48e564787309991e7f0246478fad9e91e19b65a4786259a91e12964a478f959c91e1cb6524785dd9111ac48f08cb2123c332cf88f0acb2e23c312cd88f0a4b2623c252ce88f09bb2a23c22acc88f0d5b2223dc81cf08f0acd2c23cdb1c6681684784489211e2f96704784159411e1896604786a59011e3eb67f87876597e1e7f020e60b7c3c7fe49f0f2c273bc3d58ac2e615787ba5899e1e154a478784ec9ee1e1db25b878b989ae1e104e4b8785139ce1e2f9653878fe598e1e1856438786259f61e12965d878ba59b61e13764d8786ad9d61e1d76558786669961e159a458787469e61e18c6598790c79a61e17c64987851185f9ae30f09cd28c3d4a1cc30f17fd20c3c33d4b5757e87855897a1e1bb66e87b34382f6a9d0f0ab13b43c7cecad0f0cbb3343c312c8d0f094b3d43c28acb50f0d5b3543c3334950f0acd3943c39344b295287860098a1e139a4287867a9f21eebfa5c87bbd89b21e6d7a4c87b65d9d21e1296548787259921e15964487870d9e21e19765887b7039a21e9f46488785249c21e1c92508784a49821e106e4087ba839fc1ede0e5f07af039d2c2de0f0d152783c2974ee0f0e372b83c7de4ce0f7b072383d2c1cde757b07876c96c1ee60e6b07850b92c1e167a4bfab983cd7aca60f26eb3183c214c860f3ccb3e83c934cba0f0b7d3683c31f49a0f3341355d5d41e5c065507872d9941e1896450784dd9e41efc0e5907852e9a41e1c6e4907a8839c41e14fa6f3aa883c2764c20f0b3d2083d465448a57e0797f09781e154a67e0b703d4fec9c0f4a073b03d226cac0f0aa53d035981e1c4646079eee8914af40f4dfb2d03c217cd40f6a71052f5281e584e4206b903c3004a40f09cd3103c7d04fa754207bd7d9f01e5c065c07872d9b01e12b64c0786259d01e149654078fd59901e17964407854d9e01e18f65807853e9a01e139a48078ff49c01ec00e500784ec93beac00f0c012003c2734fff708912ffddeaecdff709ed27fdc914ceff738c72bfdc3a34cff725c123fdc31b4f7f70a452dfdc3954d7f70b41040852fee111a6abab9fdc29f4f5f553fb860098fee11225dfaa1fdc5f6cfbf7174b04e5577ee11026dfb8740839829bf70e233afdcf774abf709831391597ee188e45fb8bb39e7ee1dae59fb84579a7ee2fde49fb8bbf9c7ee19ea51fbbbd8987ee6d7a41fb84a59fbee1c965efb870d9bbee9f460b9ea77dc2cf4edf709ed2b7dc914ccdf738c7237dc29b4a3297afb844696bee159a6afb84ad92bee149672fb854d94bee16fa5afcb17dde36c85f7091d3e7dd23ecb9f70c47367dc5d9c99f70ed73a7dc22bca9f717ef327dc5dfc89f70cf53c7dddec4b1f73f8105cf5a3ee1d1a25c0a47dc33d4e1f7577b287dc27f4c1f71747207dc279cfef708372fbdc2ebcdef7091f27bdddec4eef73f81042f55deec6f6) (ReplayFast.packedGroup 6 0x7bb7b7ab96ede4d3e0bb6b5dbc5ffc976f3f8106cf5cedeedda53b78bac98ede11b244d6a1dbc2ffcfb6f77b12edbdd8dcdb6f0a3f26dbdfadceb6f08d92adbd66dc10ed65b7baab916de129679b787159d182b36f0d8934dbc2fe4cacd49b786009c6de71aa51b7bf39986de3ea22006a0dbdf82c13997eb7be5b97ade1b126eb79b5e93ade129676b7872595ade1c3666b785cd91ade10b67ab7841a96adeccd66ab7860092adee39672b79f9b94ade1aca62b78ba090aded99a0b14be5bc2734b96f0bff365bc2474996f61673a5bd99aca96f0d89325bcb80c896f0e5b3c5bc256cb16f0c4b345bc292c916f09bb385bc31eca16f40b7305bdf82c10ed40b785ff9fcdeda6e5f378bfb9bcdec66e4f3786c79dcde866e5737863199cde15c64737b8b39ecde2ed25b3785b49acde9b7a4b379c539ccde799653379ae085fcac66f7617219bc2734fa6f0c452e9bda3ecabcd6d378400934de1962753785ff954de2ffe65378fff914de6bd679379375964de10a669379e65924de3ea671378679944de19aa61378548904de1d227e3784f0978de1bc26e378480938de142217b0bb1bd9ff4ac6f08d9331bd30dc8c6f74b13d1bdbec4b46f4a37351bc21f4a86d4a3784e69c8de14fa52379701988de1cb6423786259f0de4d3e5c37b8f39b0de14da2be0a61bc3694e86f1f252a73550de139a64378452910dede4278378515960de1a5668378625920de2e967037843d940de3f7660378631900ded1f62be0bfebc2ac4bfaf0c3b37ebc24ec9faf4bd73bebc312cafaf0d4b33ebc39348faf0a2b3debc2d6cb7af1f7135ebdbc8443f14bd7861d9cf5e127653d7862598f5e1a9643d785159f75e16b65dd7b79083332dbaf68d726ebc2d64ebaf17592aebc7d64cbaf08d922ebcff44f3af0bff2cebc5ffcd3af44d724ebc31fce3af087728ebc363cc3af17f720ebc7e34fdaf60172f6bc2734ddaf6d57276bd979cedaf77b12b6bc252ccdaf0e7d236bc392cf5af0dab2d6bc316cd5af0aad256bc7cf4e5af42d7296bc21b4c5af097d2f7350b5e111a7cd78ba69735e1cb66cd786259335e145674d784dd9535ede4264d7a08b9585a89af17ff3c6bd4d5cd43158d7b32c946f2d1af0bff246bc5ffce1af6757286bc7e34c1af087f206bc31fcfeaf76ed2fabc367cdeaf17ff27abc2574eeaf3f812babdaa5c176d67579fe891d5e2ffe7b57a2ab96d5e10d26b57b1ab92d5ea6ae7357a7769dbb2a6af0e9333fe58d5e17fe43578bff9f55e18fe5d57b00b9a05adaaf0e2b26abdbc84cfa5755787259555e1c3665579b609c72a8aaf0bff3cabc5ffcb2af4e9734abc31fc92af585738abd99aca2af0ee530abd795c82af0b133f2bc224cc6215e57a72b9b95eda2236bca72bdbc84ecaf7d1105155595e1962665785ff9195e2ffe7a578fff9695e1be66a578bf99295e1b26725784299495e16a6625786699095e3ee67c5786e99715e19aa6c579e659315e1522745787489515e9492645787189115e14627857847895f92b0af09cd342bd065c90af082d382bc7eb4a0af086d302bc31b480af60173fcbd979cbf2f751737cbc5d749f2f0ee53bcbdba5caf2f0c0133cbc2ac48f2f2e033dcbcdaf4b72f0e5b35cbc256c972f094b39cbc312ca72f0a4b31cbc392c872f0e1b3ecbc216cbb2f0a2b36cbc2cac9b2f0bcb3acbc3c54ab2f088d32cbd145c8b2f0e553ccbd7b9cb32f17e134cbc7f84932f0a4138cbc7dc4a32f0c2130cbc2084ca2d4197b00b9fa5e139a5e97bbd89579add2f29c1379053a5e139a76978bff95a5ed92e6697a14b91a5e176e7a97a96c96a5e155a6a97866d92a5e1296729785dd94a5eccb26297b3f3946f2852f09cd3e4bc3a4cb92f77b115f05b25e139a4c9784169d25e147a5497bf8b9925e1d264497b3fe9e25e14fa5897a44b9a25ed5ce74b0a44bc5e74e12f0d0f284bc863cc12f1f77204bc21f4b3cd7f178bff97c5eedda6f178bce8367a9e2f0bff3b8bc5ffcae2f1fff338bc22848e2f411b3d8bc21fcb62f0c7f358bc39fc962f1f87398bc359ca62f08d7318bc5cbc862f09ef3e8bc34fcba2f699d0baf5b45e2eba4d17841687d72ea2f0ddb2a8bd4684fd0d651784e2824228a2f0c013c8bc2734b22f08e5348bc7eb4922f086d388bc3954a22f08b5308bc3304c10541178b929f85e12fa5e1786319b85e2e7a4e1786c18e71aec2f097d06315585e1802661784e69185ef82e7a1785569685e11ca6a178f9e9285e17927217872a9485e19d2621786f49085e16823020be0bc2734b82f0815360bc2074982f0c013a0bc2734a82f09e9320bd5864882f17ed3c0bc2904b02f0c2105da5a05e1b12481785fc9c05e5c065017bdf38daf2c02f17a5200bc2c4cffcf08932ff3c318cdfcf09bb27f3c312cefcf0e5b2bf3c22343e9967e784ec91f9e1db2298ebdf3c396cb7cf094b35f3c312c97cf0e4b39f3c7f2ca7cf0a2b31f3cfe84f37543e7853e82e3afbcf0c4b0bcd5779e13b26de7876c9379e104e75e790c78289aabcf09ed05565979e193645e798a892ef2f3cf0c3131335679e139a69e79c639279e10da5ee6b8f3c28aca3cf1fab30f3dbc8483cf1fe93f73db2eca20d5ee784469bb9e1cea4ee78ba69db9e1cb656e784ad99b9e189646e785259eb9e13765ae7863d9440ad5cf0da52573c7c94e5cf09d92973c3b64c5cf5d672173db39cf9cf4ce72e73dcb6c11f56ce7b79d8205a99cf0cf53a73ce604a9cf2e033273c256c89cf0a4b3c73c31ecb1cf088d38735a39e111e48e790c782bdae1cf09cd2873c7df4c1cf17bd2073ddfa448a57f67876697d9e13266f678fc993d9e1ca6776786c995d9e10a6676784a991d9e10667b67878596d9e13166b67840592d9e16d2736792a894d9e2f8663678fe190d9e1dda7d67add887f32bacf7a9b075b5b59e17f24266a6b3c3764c2b975678fdb9559e1b6e6266b2b3c33d48acf36bd3cb3c252cb2cf0e4b34b3c7f2c92cf3fa13f395c59e10665167b4d89e99ac2cf099320b3c7e4cfccf0e532f33c364cdccf)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61af8bd1906be3f467eaf8fa397abe1bce6eaf862f93abe111a76af8fba95abe666266af86b291abede427aaf8b9a96abefbce0a2ab557c2734955f091d3957dbcbca55f1f2d3157c22b4855f0ba33e57c5e8cb95f1fa33657c7d1c995f0de73a57c34b4a95f58af3257d899c895f0c773c57c2364b85158af86ec9a2be18be48afa07b9c2be3eea50af8fac982be3fee40af97b69fcbee0d25f2f87528bf42de5f612f2797c21a4ee5f0dd92b97cff44ce5f712f2397d74bcf65f7d2f2d97c201cd65f08a72597c3a5ce65f0bcf2997d6464c65f0ea52197c7dd48bed7d2fbbfe99642ba5f0ab13697c28349a5f0e0d3a97c2e1caa5f0e673297c5d5c8a5f0aef3c97db864b25f0ea53497c2334925f1f753cfb5c4be3f9e512f84cf9eec2c25f7a2f2097c267cfc5f179f2f17d431cdc5f08d92717c2c1cec5f0da72b17c7f3ccc5f7bb12317c3694ace17a2f9fe8968be15626a2fb017928be141a722f8706948be121a622f86db908be11b27c2f9f68970be1be66c2f8bf9930be1b26742f8429950be19a6642f86e9910be7996782fb264960be1c62682f8628920be3eea702f9f9b940be6a62174cb017ddf3c805f0ea73fe7c2f3cbf9f1f7537e7cf9949f9f0da53a585df3ee79e57cf840399f3e114e47cf874b9ef3e2e6e5bcf846c9af3e8a764bcf8fba9e2a2e79f5dcf29e7d173cc79f1f7521e7dd2c4fb9f0da53bd15773e102e6dcf846c9373e3eea75cfba589573e13b265cf876c9b39a8b9f50c73ce7c2734b39f08d934e7cfb44939f0df338e7c5fcca39f0d9330e7c214c839f0cd33f67c374cbd9f3ccb3767d93249d9f0e313b67dba0cad9f0c513367c7dd48d9f74b13d67c3694b59f09d93567c3b64959f5de73967cdaf4a59f39813167da39c859f094b3e67c2234b99f0d653667c386c999f085b3a67c2c54a99f6abb3267c22d4899f0be51a305e33e180258cf85589a33e17fe48cf8bff9c33e3ffe50cf84aa9833e8c9e40cf85c09fd3e2f025f4f8fb09bd3e11c24f4f86709dd3e1ae2574f85b899d3e110e474f8fc39ed3e148e5b4f84a39ad3e3e8e4b4fa4bb9cd3e1d26534fbf2798d3e11f6434f846c9f53e9fee5d4fbfb39b53e111a4d4f85839d53e3eea554fbbd19953e1aca454fb69b9e53e114a594f86d29a53e3f2a494f857d9c53e1336514f859e9853e1d32414f8ba5825aafc9f0dd92f27c21f4dc9f764f2727c2574160d764fa2589593e18c6664f8bde9cac28c9f0bff3d27c5ffcb49f1fff3527d913c949f0b5f3927c5d7ca49f08df3127c337c849f0edf3e27c5e9cb89f08573627c30bc989f096f3a27c2754a89f0e9315935913e1802444f85589e13e17fe584f8bff9a13e92ee484faec79c13e3f02504f84209813e2f22404f84289fe3e1ce25f8f84b89be3e1ace4f8f8fb39de3e19ce578f86f399e3e1d26478f86d39ee3ee51e5b8f8be39ae3e11b24b8faef39ce3e3eea538f9f9b98e3ee962438f8bcd9f63e7e8e3f80aec7c3004db1f09cd26c7c2ffceb1f17ff2ac7d0a3ccb1f0c6522c7c3994f31f0bcf2cc7c2bbcd31f09ef24c7c7fbce31f0c1f28c7c347cc31f0e9320c7c29bcfd1f728f2f47c22dcdd1f08d92747d3fdced1f7f672b47db4dccd1f17772347c2cf4f51f1f752d47d979cd51f52db2547d420cea05728f86ec94a3e12ba628f8fba99642851f0bff3e47c5ffcb91f730f3647c3a5c991f17573a47c235ca91f09d73247c2f5c891f0c373c47c3a4cb11f408f3447c395c911f17973847c35d4a11f53573047c21a4f3cd408fbe819fc3e10025f0f840b9bc3e11b24f0fa7fb9dc3ec2ce570f853e99c3e122e470fb6d89ec3ec4ce5b0f84449ac3e14624b0fb27b838c2e61f0bff2987dcddcc61f6d0f2187c3bfcfa1f0eaf2e87c2afc96ed6d0f85589343e1d26750fb6079543e141a650f87069143e1a1a790f84319643e117e690f86df9243e133e710fb1079443eec1e610f84fb9043e9c1e7e0f86db9783e1bb26e0f84ae9083a9c1f218f3c815d83e13b2560f859e9983ebdd2460f9fc09e83e3eb65a0f86259a83e19364a0f872d9c83e2f2a520f848a85d32c41f17593c815083edc327c0f8bde9703e1d4a6400b607c2ac4981f51f73a07c3414a81f0f053207c32bc881f17af3c07c33d4b01f1fcf3407d003c901f0b593807c2364a01f5de93007c25742e6d400fa6fb9ffde99b65ff7a9339bfdeafee4ff7848e9dfdeacae3ed0abfbdfd9ccfef6d3723fbc35dcf7ef0b3d2dfbde2a4d7ef088d25fbc3594e7ef3f8129fbc7d6cc7ef0c4b21fbc326cfbef0e5b2efbc5e54dbef1f550ba6537de1bb275f784ae957debad265f78752917de70b279f7872d967de1ab669f78625927de129671f78fad9d55aa3ef09cd30fbd2ddc83ef1ffd3f7bc200cbdef0ba3377bc34b49def7f773b7bd9bdcadef175921f359bde18be46f7a07b9ebde12ba5af7b1339abde18ee4af784449cbdefece52f78fba98bde100242f7853e9f3de171e5cf7b6d89b3de14624cf787189d3dee1ee54f7871f993de98ce44f787689e3de1b2658f784809a3de16a648f784a08d24ae1ef6d57287bd72ecc1ef094b062d503de3eea4776bfbbc2474beef0c5f37bbc7dd49eef7fd73bbbcbdb4aeef1ff733bbc7d648eef5c293dbbd899cb6ef0d8935bbc3764ba914b77867a905dae6ef0bff29bbc5ffcc6ef087f21bbc31fcfaef0e7f2ebbc5cbcdaef0d3f26bbde5dceaef77b72abbc23f4caef51bd22bbcf784d76d79778bff965deedda69778bac9a86292ef0bff38bbc5ffca2ef0ad530bbc3b5418fd4177b6eb9f9de7fa25e77b43b9b9de134a4e778bd29d9dec8ee56778749999de1626467784499e9de18c65a7784dd9a9de17764a778fdd9c9de1896527784a5989de2e9642778be59f1de1c965c7786959b1deccd64c7786009d1deb6ba5477b0db909aac8ef0bff223bc5ffcf0ef0c7f2c3bc23f4e76d687785ff921de2ffe7077a1db941de18fe6077b9db901ded76e7fb7866d97ede12966fb785dd93edea37a77b785ac95ede1bb267b784ec91ede1db2) (ReplayFast.packedGroup 6 0x4cbf84869d2fe1a1a54bf85c3992fe2eae44bf85779e2fe1b7e58bf85af9a2fe2faa48bf8ba69c2fe1cb650bf84ad982fe16b640bf86259fcfe14965f3f86a59bcfe3eb64f3f85e59dcfe1536573f8fcd99cfe1276473f84cf9ecfe7f025b3f97b69acfe1aca4b3f9f9b9ccfec22e1f94a99fc3004c67f0ab1219fc7ffcfa7f713f2e9fc7e04da7f0841269fc5e44ea7f1f912a9fc39c4ca7f17a7229fc379cf27f17d52c9fde79cd27f0dd9249fdb59ccb21713f8600944fe3ffe613fab1f904fe18827e3f8bbd978fe1d2e6e3f842b938fe186e763f8bea9423aac7f0c01331fc2ac48c7f1fff3d1fd30fcb47f1781351fc7d84947f0ce1391fc35c4a47f0887311fc7d1c847f17d53e1fdb6bc160d5c3f86ec9b0feb8ce6890a61fc2ac4e87f1fff2a1fd477cc87f0d05221fc3c14f07f0bcf2c1fc30bcd07f17af241fc5f54e07f77df281fc3764c07f1fcf201fc2574ffbf79f72fefd77a4dfbf516927efc3a9470b177df8b9b95f7ec4ce67df846c91f7e18ea7bdf8fe796f7e1c5e6bdf844692f7e1aca73dfa2ef94f7e7f0263df8fad90f7e19b67ddf86259777e12966ddf864d9377e1cb675df878d9577e2e9a65df8fc6966ba8bbf78a93cefc3694b3bf0aa534efc3b6493bf27ed38efcfdac141d51df86009877e139a41df8fff9fb7e89be5edf86329bb7e1cca4edf84b79db7e1a3e56df864099b7e130246df85169eb7e165a5adf8bea9ab7eef624adf85379cb7ea9be52df845b98b7e11b242df86c49f37e6d7a5cdfba6f9b37e12964cdf870d9d0c2e9bf52272c5d5537e1bb264df9f209964289bf1fff3c6fd4804b1bf17d5346fd837c91bf0869386fd4d5ca1bf0bf922335837e139a40dfa66d9fd7e11b25f5fa9af9bd7e2ffa4f5f84019dd7ec4ce575f863a99d7e18be475f871f9ed7e1aca5b5fb6ab9ad7e111a4b5f8b9a9cd7e1296085aa9afddec4c6bf625f21afd497cfabf091d2eafd99c4dabf626726afc31d4eabf0a9f2aafc2234cabf7e5f22afdbc84f2bf0a2b2cafc34acd2bf0c4b24afc5d2ce2bf0e5b28afc7eecc2bf174d20afc7e34cbf97e5fb9fd9797e159a6e5f86879397e1cb6765f84ad9597e431e665f86259197e14967a5f8fbb9697e13766a5f863d9297ecbfa725fa19b8914aa4bf462f3a585897edf62425f9fc09f17e1b4a5c5f85529b17eec0236bca62fc2ffce8bf17ff2a2fc7ffcc8bf0961222fc29ecf0bf0d7b2c2fc5fecd0bf0a07242fc3c1ce0bf0987282fc5e1cc0bf0847202fc391cff3f0b472fcfc3a4cdf3f17d527cfddec4ef3f75fd2bcfd367ccf3f1f7b23cfd127cf73f08d92dcfcc584d73f1f5325cfc214ce73f0d0729cfcfe04c73f2f6d21cfc33ecfb3f3b6b2ecfc3becdb3f0ed929d65367e1bb2759f90409567ed0c2659f992b9167e9802799f85fc93862b33f0bff34cfc5ffc933f1fff38cfd1c7ca33f096130cfc29ec833f0d7b3f4fc5fecbd3f0a07374fc3c1c9d3f09873b4fc5e1cad3f0847334fc391c8d3f0b473d4fd9c6cb53f0e93354fc5f54953f0d07394fc7dd4a53f75fd314fda5bc853f77b13e4fc7decb93f3f81364fc2364993f2f6d3a4fc33eca93f589f324fcc584893f0d093c4fc2224cf4d589f87669a27e16a6489f8fa99c27e1b26509f84299827e1be6409f85459fc7e14665f1f84459bc7e64d64f1f9f689dc7e4aa2571f85b499c7e1dda17c2a38fc2ffcf63f17ff2d8fc7ffcd63f4f17258fde33ce63f5c1f298fc21fcc63f0c7f218fc39fcfa3f1f872e8fc359cda3f08d7268fc5cbcea3f09ef2a8fc34fcca3f175f228fd087cf23f0bd52c8fd287cd23f552d248fd3db4e23f58d7288fc7d64c23f08d9208fc26ecfc3f0bbb2f0fc37dcdc3f0bb7270fc312cec3f094b2b0fc2cf4cc3f0c3b230fc392cf43f0efd2d0fcdb04d43f09a532765287e2ffe721f84ae9487edeae621f846c82eda843f17ff06cf5f07e9ace0bb6ae0fc2ffcd83f73ef260fc2694e83f17a52a0fc3a4cc83f0b13220fc224cf03f0eff2c0fc251cd03f0ce7240fc2f5ce03f0eaf280fc307cc03f0abf200fc2dfcffdf0c632ff7c26ecdfdf0bbb27f7c7eecefdf0c4b2bf7c252ccfdf174b23f7c5f2cf7df0e4b2df7c34acd7df0cf5363b52fbe836e7556b9f7c2ffca7df1fff31f7d45bc87df0eff3ef7c251cbbdf0ce736f7c2f5c9bdf0eaf3af7c307cabdf0abf32f7c2dfc8bdf0cdf3cf7c2f7cb3df796f34f7c21dc93df08d938f7c3624a3df666b30f7d4b0c83df1f753f77d6bbcbddf65e73777c5fdc9ddf26eb3b77cf32caddf4b6f3377c26548ddf088d3d77c881c16355aefa9619abbeef624aef9b5e9cbbe129652ef872598bbe1c3642ef86009f3be15625cef84e69b3be111a4cef86b29d3be159a54efb55d993be1cb644ef8f9e9e3be117a58ef86259a3be155a48ef85159c3be165650ef858d983be137640ef84ca9fdbe18c65f6f987c9bdbe3fc24f6f8bf09ddbe3ee2576f852099dbe129a476f84e29edbe3fca5b6f878a9adbe184271bca5b7cd7ace6df218f29b7c214cc6df1f5321b7c34ccfadf17e92eb7c2234dadf0d6526b7c5e54eadf1f952ab7c5f74cadf0ae122b7da6bcb905796f867a965beccd6696fa961925beef62716fa0db996daa2df1fff30b7db9bc82df0b5f3f37c237cbcdf0edf29d35b9be2faa4e6fb5579d9bedf5e566f8434999be1bb2466f9fe89e9be139a5a6fa6379a9be3e5a4a6f84569c9be2f46526f8fd1989be3e8e426f86f39f1be1a5a5c6f862f9b1be12ba48aea637daebce8df446f2a37c267cc8df095d2e97511bee0de786f84ae961be90de686f840392cba90df77fd3a585c1be160e506f8fe7981be2f2e406f85379febe8e065fafbf0194d5adf5f49af27d7cff44ef5f6baf2bd7c30c4cf5f626723d7c267cf75f0d892dd7c2fd4f0656baf860092ebe156273af8fc094ebe108263af8bc890ebe10a27daf8738976be12e2478eb6d7cc3e49b5f088d3ad7c3594ab5f0da532d7c7e548b5f74b13cd7df63c193559af84ca9940ad35f0b110648526be139a71af8bfe946be1006)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9641872db990612b6a6418625b190614968641858dbe90618f6ba4184e6b69063efa9a418bdeba90648a6aa418556b29061d1a8a418671bc90616cab241ad20b4906852292418baa8cc83c48368615120d90b584830efd4120cc95df8834c015e20de0c4173ddc418684997eb38830ecd7620c248d58830bff6620c5ffd18831fff7a20ece05688317cd6a20c27f528831f237220c351d488317476220c2b9d088309e77c20c20dd70830baf6c20c247d308309bf7420c7dfd50830aff6420c29fd10830adf7820d9c6d60830e936820c5f5520838b817020c369540831f256020c33d5008377b17fc0d979d7f0336bd6fc0c252d3f030e4b77c0c386d5f03085f67c0cfe051f0371cb7bc0f5e056f0354e70bef75e0612aa97818600b9e06111aa78186b2b1e06159a8781858abee061cb6bb818710b6e0618969b818520bae061636ab8185a0b2e06132a1f94c5c0c33d5e7036fb1042f6ce061962d3818491a4e0617fee3818bffa8e063ffec381f040a0e06100afd818602af606140add818482a760617f6ed818ffdab606164ecd818f93a3606152ef5818767ad606139ed5818417a5606125ee5818597a96063e5ec5818557a16061b5ef9818758ae6061362d9818591a66062e46e9818749aa6062faac981c240a2607a902f181c540ac6072302d18185ac9eec323037bb170c0c376543030ed960c0c2765030392817f40c2cdd7d030c0f6f40c25dd3d0335eb7740c214d5d031f336740c2acd1d030d0b7b40c2c2d6d0327816b40c27852d0386817340d3c554d0308336340c364d4901868185ffbea063ffeba81868eb6a06163a9a8184debaa063fbaaa818fccb2a0618d20918c540c29e5e5031f795940d5fa5a5030dd9059b64a061002e28186eca8a061db2c28184eca0a06166efc818607af20612eedc818788a72066bd6ec818429ab2063e66cc818559a32061a16f4818bccad206673e2780ea40c5f3d29033f817240c7dd4ef61a4819600b12063e527c82c240c2285f103b0815c40dd86db1034e1b4c40c3695d1030aa55440c2cdd910334b94440c3a85e1032fab0be76c2062f9ed0819fc0a4206697277b0f040c2ffd410317ff6040c7ffd0103ab017f80c21957e030e076f80c2a9d3e030d977780c373d5e030e6f6780c23bd1e030eef7b80c2fbd6e03081f6b80c387d2e030e937380c5f554e030cf56380ddec50e030d897d80cdaf57603094b6d80c392d36030e1b7580d3e8c18ddab0185ffb2c062ffe8b018fffbcc07b202b30184c8b4c061cf693018763b8c062e4ea3018653b0c06174e83018633bf40612cebd0185b3b740611ce9d018773bb4061d26ad018beab340619ea8d01bbd8bd406134eb5019fc0b54078a029501d280b94061b4a6c5ed280dd02df201c5018552a14061d4af901992bae4068a324c00ec80d25fd320391017480c7ed55203599f6480c7de512030cf57880c2ffd620317ff6880c7ffd5c01910185ffb84062ffea1018fffb040691fe8101853cbf8063ef2be01847cb780616f29e0184bcbb807f402ae01843fb380618fe8e01873fbd8062f0eb6018fc3b58061ace9601846bb98062e5ea60184f7b18061a7e8601be0f85d7bf4030bff5d00c7ffdb4036aff4d00e0805d4030b5f5500c237d94030cdf4500c3b7de4030f075900c221da40308574900c30bdc403096f5100c3a4d840350ff17a3608061802fc018558af00617fedc01d200a70061702ec018bc0ab0061ae2cc0185b8a3006148ef40184a3ad0063e8ed401847da50062faae4018749970fb48030c016200c2ffd080350ff7c00fc00570030c416c00c35ed30030e977400c5d5d500309d76400c2f5d10030c3729ab7c00617feb001b1ffb40061dfe90018757b8006183ea001855fb000616fe8001843b9fffe1c9e5fff86679bffe1b124fffb2b39dffecafe57ff84dd99ffe177647ff8fdd9effe18965bff84a59affe2e964bff8be59cffe1c9653ff8695957fac7ff09cd21ffc3a4cfbff75672effc3764dbff65ff26ffc7cb4ebff1fa32233557fe7f42546ab2ffdc7fc8bff17fb3cffc281cb3ff098734ffc211c93ff696f06835c7feb7d251ff84ae987fe7fa241ff85379fbfe41025eff8fad9bbfe18964eff87759dbfe1cb656ffa37f99bfea7d25356a37fc2ac4f5ff0a0d2d7fc38342e996aff860092bfe156272ff85ff94bfe3ffe62ff8fc090bfe10827cff8bc8973fe3f226cff8538933fe1ce274ff84b8953fe2f4e64ff8fb3913fe19ce78ff86f3963fea1fe68ff87499c3fa91ff417f2ccf5c3fed27e6266a87fc2ffcc1ff17ff207fc7ffcfeff777f2fbfc5e9cdeff0d6727bfc5f5419cd777f85ff95dfe2ffe677f8fff91dfedafe7b7f85af96dfe2ebe6b7f846f92dfe19be737f876f94dfe1e0e637f842b90dfe185e7d7f84b7975fe1d263726b6bfc2ffc9aff797f3abfc5f54aaff52c30fcf595fe1126457f85898318af2ff0bff2cbfc5ffcd2ff3797063f525fe2ffe717f8450945fe8236617f8bc393c5a82ff0bff3f3fc5ffcbcff1fff373fd317c9cff46bf3b3fc3bfcacff0947333fc339c8cff0bd73d3fc3abcb4ff0c1f353fc2afc94ff0b7f393fc31fca4ff0cdf313fd71fc84ff09a53e3fc5e94cced5c7fab5f9b1feef624c7f86c49d1fe17fe547f9b5e991fe1296447f87259e1fe3f96587f870d9a1fe1736487f842d9c1fe17b6507faf5f981fe10ee407f846c9fefe9d7e5fbf848e9befefd7e4fbf86189defe139a57bf85ff99efe2ffe47bf861a9eefe111a5bbf86b29aefe159a4bbfa0df9cefe1c9e53bfbcdf98efe14ea43bf865a9f6fe106a5dbf99989b6fe7e6e4dbf84369d6fe1aba55bfa4db996fe17da45bf849883c52f37f0af32cdfc3bccd37f0d9324dfc294ce37f099328dfc37ccc37f0e333b58506fe13f22b52bf5fdb45c13995ebf85ff9bafe97de1f9ea75fc2364ed7f0c3129b855afe17fe66bf86ea87e7a8d7f17ff3d5fc7ffcb57f4abf355fc21fc863d4abf87499cafe7fa252bf860098afe156242bf8fff9f2fea67e5cbf85069b2fe1c1a) (ReplayFast.packedGroup 6 0x8574930c20bdc4c30c2f5130c39bc5e8dc2618fffa0987fd82fc61e6e0af187c8c2dc61846ca7186178eec618bdbab18614eecc618fdba31861b6ef461855bad1863ef6d4618beaa518611ea4cdaf230cff4548c3d8616230c3b1d08c30a977c30c365d70c317573cf3761863ffe9861ff60ba187bf42a86184feb21862f46886185a3bc1861dceb06186d7b41861c3e90618bbfb81861dbea06186ffb0186c4ce80618beabfe86b852bfa1852e8317bbf431fff4fd0f1e85df430b5f57d0c7d7d9f430adf47d0c3c1def4308875bd0c2e9daf4317a74bd0c20bdcf430c2f53d0c39bce8e1c7a18400a1e861962fba184e6aee87fd82dba18beaa6e8619eaeba1c8d0aae861322cba186c8a2e861722f3a1873dace862e4ed3a18653a4e8618cee3a185f3a8e86178ec3a1bbd8a0e86ebfafda19613af6865edadda1b6cfa76863f8eeda18613ab6869d12cda19b5ea36861296f5a1865dad687a342d5a18511a56861c46e5a18bc1a96867bbac5a19391a16861d06f9a19e8bae686155ad9a18493a668611dae9a186a2aa6861cf2c9a18b94a26861d72f1a18439ac6861b266244e8d0c2a9487c191a184e6b8687fd82a1a1f250b068610ca81a18603bfa861c0ebea18553b7a861d9e9ea186e7bba8611deaea186f7b3a86143e8ea1858fbda863e6eb6a1bbd8b5a86ebfa96a1d7e0b9a86584ea6a186b7b1a86e96286a197b6bea86db3ebaa186d2b6a86154a9aa185bbbaa861c1eaaa19b5eb2a861e228aa184a5bca861976b2a18511b4a861c4692a18bc1b8a867bbaa2a19391b0a863fb282a18741bf2867a2ebca18556b7286169e9ca186a1bb2861a8aaca1873cb32862e528ca18631bd28645e6b4a19dcab528610a694a18ff89aac3c943f8a15250c5edd89430db74250c7dec99b5f8a1ff60ae2873642d8a18bdfa6286118ee8a1878faa286198ec8a18bf3a228610def0a1847fac286cbced0a1bbd8a42874142e0a19fc08297b4143fec16050dd2c501430da57f90cdaf57e43094b6f90c392d3e430e1b7790c297d5e430c016790c27351e4371cb7b90fec856e430aad6b90c28f52e430b657390dbb954e430a416390c2d050e43088d072a7ec861acabb21e310b6c8613ca0b14cd90f0c85d6430a075590c241d96430ea74590c2f3de6430aef5990c5fbda6430a6f4990c2975c64374315190d838ce961c3218658a0c87ba42fd2186d8af486130e79e6ee90c3b353a4309237690c2ffd5a4317ff6690c7ffd1a43fec17a90f58856a430cdd6a90c2b752a430edd7290c228d4a430c476290c5d9d0a4308af7c90c7cfd72430dcd6c90c2f353243dc417490d899d52430b9f6490dd7f5124317797890c297562432f6d6890db67d22430bf77090c263d424341836090c3c7502430c0b7f10c282d7c430d936f10c214d3c4309937710c3b4d5c4308b36710c7d4d1c430cf37b10c87cd6c43289f11de7588615629621c910b98862ee2a62184029e79b8c43088d4310c3595f4430acd5d10c396db443095b4d10c356dd4430c4b5510c292d9443094b4510c212de4430a9b5910c386da4439781054a648861562e22184e6a88871042c2218506a08861a1afc2185c3af08610e2dc21a37fa7086133eec21872dab08612b6cc2186ada308616b6f421852ead0861896d4218525a50861296e42186a5a90863eb6c42185e5a10861536f821870dae0861276d82197b6a60877b82e8218556aa086139ac8218ff69d44310430c017810c2ac56043dfc16810c5e45204308517010c369d40430a5d6010dd2c500430da57fe0c22357f832d311f9b77f0713829fc18583bbf0614ba43ced7e0ecf059f830ab147e0c2735ef830a0d5be0c3435af8308714be0d1bfdcf830e5b53e0c256d8f830b5b43e0c312df7830a4b5de0c352db7831f5b4de0c2f2dd7830a9b55e0c24ed97832c2745e0cbdb5e783bdc115f06cf06ef62d3c19613a4f06f762e3c186d2a8f06154ac3c19b5ea0f069d0efdc184a59981b7b8308916ee0c28f53b83179576e0c31555b830ae50408737063ffe8dc1ff60bd706101ab5c18743b57061b0e95c18433b970614cea5c185abb17061a5e85c18677be706167eb9c18b9fb67061d7e99c186afba706177ea9c18beab270611ea89c184e6bc706ef62b1c19613b4706e96291c186d2b8706154aa1c19b5eb0706129681c1865d95a23fd8309235f60c2ffdbd8317ff4f60c7ffddd830ac35760f53059d83080d4760c328ded830e875b60c361dad8308674b60c299dcd8309575360c2d5d8d830d2f4360c7dbdf5830cef5d60c24fdb5830b3f4d60c5cfdd5830cbf5560c3afd95830d5f4560d9c6de5830e935960c5f55a583f4c14960c3695c5831f255160c33d5858377b14160d979df98336bd5e60c252db9830e4b4e60c386dd9830afd5660d539d99830e9f4660e5e04c895f4c1867aad306df620e9eea60c200529830ecd7260c2ffd498317ff6260c7ffd0983d5417c60c2e25718317896c60c7e253183097b7460c2ded51830ac76460c271d118308977860c325d618309976860c7e5d21830d577060c7d5d41830cd76060c2b5d01830dd77fa0c5f5d7e831fd76fa0c3a4d3e8317d577a0c33d55e8377b167a0dd7f51e839b417ba0c22856e83a7416ba0ed5052e83686173a0dc184172da74186d2b1d066d7a874184a5bed061c96bb41870db6d06c8960b96cda0ed505d6836d9f55a0cbdb596830e1745a0c305de683233759a0e7505a6830dd949a0c7f9dc6831f7951a0c39a58683083341a0c28cdfa830d935ea0c214dba830ed313b567506d0c2ed41b216ab5061dfacd41992ba35069802f541bc1882e5b6a833f8105cb7550617fe95418bffb95063ffea541ce20b150611ba85418623be5062eceb941876bb6506115e99418bf7ba5063e7ea94186bfb25062efe89418fdfbc5063ebeb1418749b45062faa9141867ab8506ef62a141b2f3b0506ebfa8141ac7dbf907c482be4186d2b79063e4a9e419b5ebb9061296ae418725b39061c368e4185cfbd906c896b641cbc0b59065c06))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb4118402b50462e4e941186e799c6bc82309915208c7c9d88230aa7338d61046ef62f811ffb0ba043702308656c08c329d302309cf338d7a047fd82a811c380b20470022881185f3bc0463f5e671ad808c39eda0231ffb4808c381cce35e0118763a8046152ec01186cb99c6b00232c277ff0d3a257fc336bd6ff0c252d3fc30e4b77f0c7f2d5fc3d1a1334d73f87fd828fe185c4bdf8616f6b7e184e3b5f86192e97e184cbb9f86146ea7e1bbd8b1f86584e87e1d3a0bef869d12bbe1992bb6f8698029be1e8d099a43d7c3080155f0c3b3597c30bff45f0c5ffde7c3fec159f0e0785a7c30b8949f0c5e25c7c31f8951f0c312587c30b7b41f0c271dfbc30c975ef0c265dbbc31f574ef0c375ddbc30a3756f0c5f559bc3ff6146f0ddec5ebc375fd5af0cb09dabc36d9f4af0cbdb5cbc34e8952f0c385d8bc3233742f0cdaf5f3c39d415cf0c252db3c30aa54cf0c3765d3c30a2354f0cf77593c31fe744f0c5e0de3c3272358f0cf45da3c30b1748f0c39e5c3c30d4550f0c39a583c33b21055c607862ffefee1dd70afb874dc2dee1f7b0a7b863f7eeee1853fabb862f0ecee18fc3a3b8612cef6e186b3adb8611aed6e18597a5b862e5ee6e18777af3834dc30bff6370c2bfd0dc3081f7d70c35fd95c1bae185ffb6b862ffe9ae1ff60bab8613feaae1f7b0825fb95c30bff4570c5ffde5c39ce15970c31fda5c317874970c7e1dc5c309675170c359d85c308d74170c2cbdf9c3172f5e70c27bdb9c3093f245a6738617feece1f7b0ab386128ecce18673a338617aef4e18757ad386183ed4e185ffa53863f3ee4e1a961a9386ef62c4e1f470a138771c2f8e18752bc38371c336bd6c70c252d31c30e1b54707a386a82609ccd470c273591c30a834470fec841559f0e185ffac3863f3ed0e1a961a43861beae0e1ffb0a8386ef62c0e18711a03861b12df60ffb0c7ced7ec35c61065d77d8615069f6184418888bdec31fff57b0f09859ec3086947b0c3765eec366815bb0c2ac5aec31fff4bb0ffb05cec30cf553b0ead858ec3c36143b0c35c5f6c30b715db0c221db6c30a474db0c7d1dd6c3ae6106636ad861562cb618fffa2d87fd82f3618738acd8612e2d3618bd3a4d863ecee36186f3a8d875cc217e6e1b0c7ffd06c3fec17eb0cff457ac38d616eb0c2f3d3ac3096f76b0c2bbd5ac30d1f66b0eb9841e3d8d61ff60bd587b4c2b561f4b0b55861d2e95618bd7b958610dea5618bfcb15861cba856186c4be5866cc2b9618775b6586c7d299619eb094463d2c3fec154b0ef98592c317a344b0c37fde2c317f958b0c3975a2c321ad48b0c7cedc2c30cbb50b0c312d82c3094b40b0c28adfcc30d5b23fe6f987fd82de61e730a79862eaeee61871bab9861cba6590e730ffb051cc396617b30c39756cc320816b30c5efcef619661ff60b9986d122a6618bdfb19868dfe86618bfcbe9861ab6ba619fc182d6bb4c31fff4d30c357dd4c30b5f5530c7d7d94c30adf4530c3b7de4c30f075930c2e9da4c3) (ReplayFast.packedGroup 4 0xf891dd70ae24619bed891847abcc433123fec17448c23d4146da891ff60b224611428891e048bc2472e22b091c848b4246573ee090c848ffb04773de091946fa82466972671ae048c7ffd01231f5f7f88c2e9d7e231f976f88c20bd3e230e6f208d7bc4617feaf118773b3c463fae8f1186d7bdc461c3eb711877fb5c46ce36ef60cb88fcc45ce2308a15388e6c458e23e2114388c319df6230d575d88c24bdb62308ef338d66c4611baeb1185b3aac4615aecb118f97a2c4617de411af988c2ffd6623e3116988c2b5d2623ef6105bf78c4617fea311ff60b0c470a22831185c4bf44616f6bd1184e3b7446192e9d1184cbbb4461aaead1186ebb3446146e8d11f5f0bd4462faab511bbd8b5446ebfa9511ffb0b9446584ea5118711b1446154a9d40c288c2ffdf223ef615c88eeb85b22309474c88c339dd2230bd75488c3abd92230c1f4488c2afde223ebe15888d55fda22377b14888d979dc223ff615088c7fe5822309cd4088c388dfc230c235f08c37b5bc230aad4f08c7eb5dc230c6d5708c36259c2336bd4708c252dec230b9b5b08c216dac23da114b08c3a35cc230acd5308ce71d8c23095b4308c3115f4230a4b5d08c2f2c8a2dda118558a6846111aea118b9aaa846d576ca11872aa2846116af211841aac8461de2d21185a1a4846b5060c62f108c2ffd4423dc116108c239d04230dd77e08c2abd7823081f338d770462faa9c11e7f0bb047c022ac11d808b304770228c11f208bd0470822)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe7f4cc8c5e1dd3231f8754c8c259d93230d6744c8c7d5de32308d758c8c2cbda323172f48c8c3bbdc32309ef50c8c24fd83230d3f56486064617fefe918bffafa476d22de91dd48a7a46100aee918b93aba46192ece9186e7a3a462e5ef691eb8883abb6d230bff6b48c5ffd2d230c677348c355d4d23092f6348c23bd0d230d3f7d48f5c44157dba9185ffb6a462ffe9a918fffbaa47fd82aa91c648b2a463f7e8a91843fbca4618feb291853fb4a461cfe92918bc3b8a463f0ea29184b3b0a461ace82918fabbf24611aebc918597b72461dde9c9184f7bb246127eac918bafb3246916a097ec648fbc45e923a8915a48e9245a9231fff4a48c7e5dc923989179886924617fec4918fffa1247dec2) (ReplayFast.packedGroup 1 0x1eb230bff5ac8c5ffdab231fff4ac8ffb05cb23819152c8d564d8b231fbf42c8c21fdf3230c7f5cc8c29fdb323))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 36 ||| neg 76 ||| neg 96 ||| neg 106 ||| neg 119 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 36 ||| neg 76 ||| neg 96 ||| neg 106 ||| neg 119 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 63, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 4 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 36 ||| neg 76 ||| neg 96 ||| neg 106 ||| neg 119 ||| neg 125)) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b76 : f 76 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b119 : f 119 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 72, 153, 193, 213, 239, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 36 ||| neg 76 ||| neg 96 ||| neg 106 ||| neg 119 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 153 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 239 ||| 2 ^ 251).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h239 : (2 ^ 239 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h72, h153, h193, h213, h239, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 239/2=119 by decide, show 239%2=1 by decide] at ek; simp [b119] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b119 : CertH5.Sinz.extAssign p w 119 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b76 b96 b106 b119 b125
