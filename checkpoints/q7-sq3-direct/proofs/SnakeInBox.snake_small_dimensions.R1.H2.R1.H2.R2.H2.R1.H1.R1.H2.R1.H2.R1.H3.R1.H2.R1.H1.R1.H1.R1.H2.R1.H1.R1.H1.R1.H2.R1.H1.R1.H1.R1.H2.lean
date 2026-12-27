import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 20342374506501) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 21442020368391) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118480929112868742923075716)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 112710479126669)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188135269272494218) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43433863667727)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 113809185431687))) (.fork (leaf 113810124972175) (.fork (leaf 113810124955783) (leaf 113811198697607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121)))) (.fork (.fork (leaf 44533509398537) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 48929945346069)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 88520954929301) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 1812094987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579275))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506840682651) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 125905692598437) (leaf 125905692565637))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952352403462) (leaf 100616656707719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605737)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 132504104607919)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258023) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 105015642742935) (.fork (leaf 135802505322647) (leaf 135801968320663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 64)))) (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57730333745221) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 110514274869385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 51132458639373) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541))) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))))) (.fork (.fork (.fork (.fork (leaf 130306155323589) (leaf 130306960662733)) (.fork (leaf 121510062301325) (.fork (leaf 130306155323533) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 122609573945487)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750412305))) (.fork (leaf 53331750395977) (.fork (leaf 53331750395921) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 132505178595529) (.fork (leaf 132505178579145) (leaf 132505178579089)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 52232775720983) (.fork (leaf 65426915254295) (leaf 52232641470535)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641470487) (leaf 47834326425623)) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051153) (.fork (leaf 70925010329693) (leaf 70925010329681))))) (.fork (.fork (.fork (leaf 70925010313297) (leaf 70925010280529)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 15772475619) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 148707174039094307952623788)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 132507192107185) (leaf 141303419363561)) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554793) (leaf 136905775554745))) (.fork (leaf 136905775456473) (.fork (leaf 136905775325369) (leaf 136905641107641))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023611969)) (.fork (leaf 70926889394241) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4276487) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425)))))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4424073)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4522419)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4489679) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4489695) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967723868206)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2a1d1ffe5ad1448d8261cb1ca58db2c719637cb1a40a8747ff967f409cc0a4e2d7901ff01ff40ede076f81e580f8c0fab03eb01fc81fde07f803f623fedb5e68b972c5ca1a0008700a1693a5579db0fb05446cfe963ccb5ba875903c483c580f220794079501e601e6c8f1e63df15e79172e5ade450782aa8087124a6b16962be150ed8e72c6b16354b1c858d42b2d810e0142c161f07afad122183c2a1db3f60fff2cfe96ac00ff80ffa03a903b781dbe0f2b03cb03e2c0f8c0fab03eb01fc81fcc0fef03fc01fb11ff6878045cd04a20b172d8d759c321cc51bac06ea0a27155807dfd6a71b54c07ca03ff03b9c1fec07da03cd02a1d09895582150ed7a9426501d640f100f1603c881e500f3004c4af4f0a876d1a9634c150e85446cfe95ea40f9407ee47ff01fd80ffc0ee707fb03fdc0fb40f9607db01dd00fc4875603cd03c190b9804c42d3e21558155e0558080330a800b548082b4e405446d3a22ab81554577b421804a8ca41c16a8ae5d63c2150e8544430c8188820388c3a105f0285825468a46052791efd0f72da464543a2f6d0cb88fff02a40151414ce0a6621bda6f4d0d10868a4d9021a241a2c06a206b5836e81b9c0d3a06e30333996a8334f04870589d193c0459033e35d4c51dc1269150ed77b426806f4db19e0d0e434526c151a1e0d16053b035581a7406a90252213bac5b41005150e854442f7219711974d9fd02650266c133c0e7703ac83ad80f100789078b01e440f240794079501e600f320f36478f31ef80f188eeb42e6018800a54587743c2a283c155c0a9f050b813101e0ed8e6452595ded0a64068a421806c151a2c053a053d037180f0c8cce6c6131ea819be065208470cde82d702e3acfcc1ce8098961ee150ed995434001a040d040a8e02a402a580a980a9a2c6d9638cb1be58e52cf2a1d641e2c079103ca01e62ccb43ffcb34859e16c6a0fefacd996761b1ce565b2c6b16354b1c84a5d0de9bd7c87ff81ff01ff40ede076f81f181f5607d603f903f981ff6ca5d1bd78507174c258b94370a1b890dc88d0f03448346c0d940d9f035101a78b376587d6531595f87ff82e6c0f00b9cd67d322f38a2285115669f0fff05e7817a0b34e07fc07fd03b781dbe07c607d581f581fcd668ab1ce58d52c72599787ff963103fc43ffcb32e07f207fdb62e51ffe0b4f07dfa2e6c0f00d768a24358d60d82d8e6acc922a1d098963961ffe598c43c881fc9150e84c4b1ad0a876cc4a152ac77c2a1d09880fff2c7483ffcb1f0598043cc163543fe5638c1ffe58db2c6f964ec1dbe079603e303eac0fac0fe607f781fe01ff6d96a45a39297437a60a876c10161f5142d5c1a1ffe595d07dfa2d3c94ba3b6b25310ea611b3e8d0f069b82a1d0a14ece20af20a8742a223ffc142c5954429501e01af243d6e1ffe594d2c7a01e01173659406c5dd76d87ff965118dd8872046eb01cc4670c576d45cdd94287ff965000f00843890b3054445cd962dd0ab02020670d593743c481e48b23458d42c3d9596cb1c80a87450b02a1d1ebed77b42990126937a68d0e434421a2975089b05468781a241a2c08c7069f0367c0d440d3a06e30cbe4094884766515073a078b01e501e5405446c78a70d8142e0f076bbda6f4d1a1c868a468baea111a1e0d1603460231c1aac0d6606b701aa41b8c06b203c2a2a1d0a644f1765e3b5e0909fc04fc023b206b82f723ffc0bfc58b81ff50438aee105ee42ff58b883ccd8afa15434a2ac76a292c3c2c2a1db1d40a4b8df3565bb1970759076f3596c773c6f4ebbdc3ffec6f5596c3ed43ffc09940f2b6b2d879a839d587b83c403e2dacb61f2a08028fff02081630c3a942e6ac64d596c3fb5596c3ff5596c7fb55ea87f741e481fccd65b1fdd0a87426d014e8418c13aa150e8a4b1ebf054447ff83fed0a5416eaaf37565b1fef565b0ead0544431002e6c196cd877439622a7d9f0cce1938511bb2af375db6acb63ffaaef55db609a0089609e90f3663df15e98b0ee8b8f8d5b58964543a15110d000a8e02a402a580a980f364d82962040f1886202c4d961dd0a5405280775a1e19af101e1617360b970775a3c792d58ded28f7c4db403c622a1d1e6c86202c45a2918149c587745cd8eebac42961dd17360b970775b5ebc78f415110a540eeb6bc907858543a2a380a9057a885010fff2c3c8fbf87ff961e03a8d596c3f15596c755c2a1daf8a58132c31961bd0e740e6f44c3d65b8543b5ea9150e84ca03ac81e201e2c079103ca01e601dd68987a94d04014543a17b9b03cd7a942650266c099c073a073b81d641d6c0788078b01e440f2807982b0901310b05a8a162b971612d795a533a1e3cd1395d200f2b437a68cb7465b22c1d1a1c86884345329750c8c5825455f8343c0d120d160463037580d9406a2069d037181bde0498424ca120008e0324916dd0f1b45a70e858150e8a160de98cfb8af9d006e19748e4e0398818f94d6c31fa9430d7b29d750a876bd4a13280e74075903c403c580f28079803c6213126da41005150e85ee42621596d0994099b026701ce81cee0759075b01e201e2c079103ca01e600b900eeb6b0902e3c150e878c6bfaa2e38169c0f1e478daf2b4142d5fb6150e8b8e078f21e15142c0a4b2bf62f2b4ade4533a150e8f1b6bf322a380a90242f9e070a876beca25b8a27284300de9a42181a1c9b63068783c1d1adc053c978f57d646878343ab79c34981a7c0d7603620367caf9a08cf675c822ade5ac126937a6886b0345234581a740d8606e31bdc82d502a1daf5484ca039d01d640f100f1603c881e500f30078c45c7936d1150e854a08a835ec51a74a03f94c30a87454bb3848543a10e0142c3a5221a687858262565b8944565b8d82ca61821d577b82a2229180a50052a03c323bad0f0ad79c03c622e5a6da415e6bc9c3ffcacb60751076f03cac1f5607d62bc7d781abc402a1d142c0438860f054447ff81720171e078047dfa14aabbd42a1d151c054802a606c142d58e06eacbc2a1e0a888fff2bbb01e010a54577aae6355eb150f46f6637621c898df04a8e08700a874527028581ffe54a71eb70a87452702859ff943ffc0fd8d75103c02172abad49119118c08c7068721a210d148d0f0344834581a7c0d9f0351034e81b8d443a150e8a4e26da02a1d08700a161d29575283088c67a42cbff282a223ffc0a5456fa2b9aa1540154e10c04ee381be91bec86e806eb01ba8ae720b8e2b9fa513ab98c2a1d1ffe0a16263e03efdae1a95b61ffe46ec07dfa17266da42a1d171c572e02855730a6da0fbfab88a1866b9642a1d086157ae150e8fff263e03efd8dd88e3e439021c890dd00dd606ed83d6d0dec0df606ed0292c0930c36107b7b5c59168e56dfa2734a5d275d234580d4c1bd36fa30b8e2b8535c2dadac8b47252ed70787ffd708824c35c16b7ad31f07dfc6f4c1fff5bd208028fff05a382d3c1f7ea5782b4ca1ba0ad02885a042f56ef82a22283c155c0b8e2b7892976b79d4896306c6f4e89cc10c289cc2d1cadcb44e619748e2f071d838f81cbe46ec12bc832d9214832a720990fff021802d3c1f7ed6d6024c22a1d1ffe56b8448b03dbd0a481bd36b65a2a38db541bd90df086f9437401bb01bb60e3e0715039788dd849fea9410fff0de9a2d380d1487e6468b03718ad7886f6437c21ba00dd80e3e071511bb216f4126509308470024056988200a3ffcad0286e8037b01265093084702b4ca38fd0e4087224374837581bb60f5b46f5837d81bb4041161b0810481234896e0de9a10c8118e0d0e4808a343c1a7d0b828dd895b6150e865c4de9a10c810d608c60463834390d10868a468781a241a2c0d3e06cf81a881a74324905eb21780177e101161558cce8200a24d91b9e0dea037d038ac1c5e0e3e072f810458dd854a064f9040d43a7810a42163032d94af88e27471521ba40dd80e2e071d01be009328498441f823dc1234a03204bf812f80b2cb5da9dde053202681dff8200a15110bdc86862ae1a15681576055e055f01d100e8c0ec703c503dd80f7807d103e901f501f5407d803ec81038abd45619450782ab815540a17079db5290a2728ef64218010e837a684322afc81f311a1c868a4a66818800b048d0f068b050701c4c8e2a46ab035981adc06a9037401bb01cbe06f803970126508e0561d07cf22e3a52ed0c581eccb66e27788f4fab01303650b5407cc45c78e794742d2cae0a888cba42a802a9c2180b737037d237dd196c8cb743740376c1c960e66063f2966031f41511abda55fd42951529877b557d81decd5ec45cdc9fd82e302e6c9b681f32abdec9fd45cb817181f3cca5d1d30d4a383e6221da50141880aac01f320a1344e6168e0b4f03e621880126c8544465d22f28a94c0ef6429502e6c0b00c9fd4713a38a9141e0aae02860286c0dd206ec0378838b81c7406f80397144e5169c1d45421803e6d0932b3a31006a2ca90ce804b402dc8bba82a2217b91974d55f45fb831180c4c0c4e06278336c0cdc0e9e03a803b680edc0f2707c383e9c1fbe07fa05fb019a019ac55aa4295557daad421882ab0d55f90b8c55a2077fa2e6c9b683efa08028bca2ac422d1c169e0b4e063ba3ef91f968e4b439322e5c0dd006e906e7838bc1c760e2e071d0811915fc056902d0a2cfd082288be0bc9558507df210e6abe42a1d172e0fd76a1692974488c3abd4fe7557b2a530effa5010fbe848d955a49e080fd76ab6018f11c968e4e4374037581b9e06fa072b037bc1cb70ece141e4c7c238a8fbe821815599141f44e60c788e4b43740373c289c0fbe45c7cdb4849b22a1d0a888cba677e215e40c4054b942e701744174c0ba703a603a6c0ed40ed703c801f040fa007f007f503fac129c54cd03bf214a8173654f62a97154ed0860144e52e522d58142c55350fc90a876a9a01f9185520a160de994896a67410050bdc8b56139c91e494b951f660a888a0f055701430143649e14de9a21ac08600d0e434421a2985520d0f0344834580fc88d6e06bb01b281b3e0dca0351036681a740dc605ab050702bdc257903f527515196cca5d43230326c118c54f828508126917b68499424c211c00900324905eb22db916d6b32c0565a2dfc09488604769f0a8745258f5782a235341141e0aae02860285c143607a064f0a6f4d08600d0e43452581d1a1e0d16071f234981a7c0d3a06e301ba0283806f607130126508e054d803f225338af7c126908980b4e04672529508b00bcb1c8204a4aa67216b8af7c16a9dbad5304a99405aaa9930a0fa94949e342e5010e0739a0a87452702858869a3d5e150e85444523014a01ed68f57450b010e2791c17b91974d498463f8321c19b40ea7075501dc41dcc0f2f07c783ebc0fe807f902d515280a94c1e0a68910d36150e850a021c51398543a29382d589fce0a88852a05cd875150e5886e806e781bea4f9410010934d41842050205811ac08d702360236c127e04a00250839b80ec0076c03b80201c101c548042e301720171c0eae61d70ecf832e216a8a858545c6a2f03ab9169c5430434c21a6516960d0f0344835e80d9806e106bb83658a8c28bbf02f303339a8c80ecf45cb93ed908601c467fbd0b6b45b523238565c2f6d0b88b3e7170f525105a707668543a1511a87407666a2383ab91736409b450782ab8142e0eba50100292c0a6404d00decb1bd50860257812bcc2c68543b5111a85b50be150e8ecf45cb8d549141e044c0527010e008d0936a09250a87692883ab9a860d42d0767a2e5c93fe843005273fde8543a12490a4c3aea962e19720a888a460294014a80ebc8eae475d212490d308699434d2343c0d120d16035401b841aae0d67035c05072778c10010934d3964204010240880044102210221809440946039b01d040e9c0ea6040301018127453a542e402a1d0a888a4e29fc14fc50a500e7e4543a10e0142c08ca49b539b78543a2d1c16ac043803a422858a730232a08700a8742a221971142c08ca46932349d0d288d2a468781a241a2c068c035701ac01af406cc037081a581aae0d6706bb836580d9c069a035301b48283809264493b4e9d169c0b4b03a434ec1142e073c69df22efc0b8005e60667229a809ec84f45435019c009a00acb02da08f685eb34ee411ec85d9426814a88543a197116be0bab0667229e80a048631033cd2f1939dae9001c9686e8071f0397c41a0074a44750e7b85ed24e2c2f642a1d0a888e6f429502e6ca4a2470f03a421d29169c0b8e050b023391a4c9b658555049a42a221971a53e8b9e05cf817400ccc0e9a076b03c7c0f840f9f07ef03f9c0cc25374077da14a817365251238783f1d3a2c07e945c70af491b3e86d2468781a301a1c0d2a0de9a097848d817200870054445edb4acd168e43300e8b22d2ca6708a46055502a780aa4052902940a80c5398273b5d20070d81ed48f564725a1c99090a39b7437401ba40d308699469b238bc0e320e3e07238397c1cd40e37072301ca80e680d0f034481a307d6086cc06d3836581a9c0b9705c3a17116fa287e94309023a80bf0860116d704014543a1511a54052e6698f8285c0fd28f3f45cb8f7e8281e49ff456781601405805760208a20dc0834532107b5214ea978417b941f50c4e08008a8742a22a3cc17ac8a8e02a614b99142e0f3f697814c044fe68698469b2343c0d1806ae06bd01b300db80dbf06a70837990465303040bb23e6979426d8115c281a17b68d0e43442343c0d12069806a5035ec1b3406e0049328379090852f2460f39db832802bac5c341214736e84da034c234d91a1e068c239e2353809a10a96150e8b4b050b074594e76ba400725a1ba01c7c0e5f106801fa551e60bd642a414ad91a1e0d0e0358035a81af406cc06d389fcd0d328d36434481a301ace0d9606a714aec1ed4848502e222e1d19360c9f032ca2bad0c8c04dc1c390b6b8515828781eac9bd204750512834c0249d11d43d5a08008a8755e92367d0da286d24687834580d180d0e034d034a8149c09264493a1210102e84140e1b04689d520a87a94a229580e8407612151015110ef0852a05cd90a6d08613ea60800854445edb4939132c09970266039d80eb40f0f079303cb80be405f4293aa10c008700eea429502e6c9e081c360b39949d8a4a48fff05a70e88c09d4cb20186f30e6150f0a87692d03ba9149c05c8024d22a1d854a8a1606a52352d0d4c8d4e468781a241a2c068c069b81b841aae06d1069b05070124ca2780493a79f992e415111236052a05cd91c3c386c1673292803c6916ad48f2150e8b4e61cf0a8742a222f6da232514f291d22fa81d3e0edb03e203bf90a540a1602d5148f089d48fca45a73d9c85cd91f268f442a1d0a8884e6050b1487d1d0c076207bb81f200ef2c9e1429502e6c0a18522045c7148941efc8b56279229728a2742d38864a401b5cf28507289c50acc3e0548209e4c521843aa01dc81fb4c70f0f03054442d51483ca4208eaf43b43479d0a54d0eaa41544e60a888738474b214a868753c8a0ef4c70f0f9d054442d714771155c0aaa028613c7517364f2202d502a1d17b6865c68f6a1900190c077202f802f9ca3d007ae4dad03f3914960b4e022610ea8dedc2a1da27290c120692292c7a7547968f341d924f0c513a7cfc373d1bb4916903740376c8f8c8e4b039601c88a54c1005126c854468e5a1110088a088e03a281d500e70961d029502e6c0b544a0128a809a292d2d46eca390d1bc0f0304004543a2f6da2728ab602ae01de9218240d2604da2a58168e494e0b55026e0802849a449b22a1d0a88846e046f01d900ee4081b040f825281d5ebdc624f0a14a8173605aa250089b6ca2a00ece550187ff90c5c20270725a1c991c9c9170049721ba00dd20dd6075da1540154e0702038281c241cbe07010384038b81c740e5b052590b183a8a8cb6475f280c8a2a2515f28b12223ca2de89df4507222ac11948d264693a343c0d120d370370834fc1b2c51726898a178008ec129217ac85d605d5d16c82f730a65182c13e609348a874465234992e828d0f02a2834dc0d421627094905ee44fb309582cb4367d0da286d24687834580d180da70353034a88584419444fb22839111e9ef684ae17ba161d44d20b9051370d9a82f6d0cb8d14446238312c150e8a4e19a007ac8543a2f6d0cb88a4e289ca19000c8206420643017c086721eba09e12786944011a2150e8a16052740d285a710aa474c2eeea0934865c45e50b9000bc00bbf02522333912b642e0466f8323c111e0bba05b722afce0d4e73417ac8d9f4368a343c1a2c0d0e069bc2a6821813f51168e0438a20108e6092504004423812380b80081744138b6a824d22a1d0cb8941c288182f590bc00bbf02522333911cd0aae093485d60f2fb24982a2343950b8c50f205a7011909eecd0a7029513c104b4a961d05570285e799424d90a888cba4297029781d0c076203bca2e380a54464105a701192854c1269126c8a8742a2219711974d0b24297029781d0c076207bb81f100f900779429502e6c8c820b4e02320231ca1529bd3468721a291a1e0d16069f035b81b3e0d3a06e305070a1760bd642f002efc09488cce4535812c908ec1e9a09348a87432e22eac0bac0cce4252229ec978e1e9a08c20b4e023202318118e50a72854a16b8a13741ee9e4c04e69ee90544476723abd0a540b9b2782a1bd90df086e80376038f81c550b7a09348a87432e21d141d3e07540de9a34390d148d0f068b034f81adc0d9f069d037182838508345d581758199c84a4453d92f1c39f4126917ac85e005df812912a3404b2423b073e82a2341dd0ef4c3f81f35049a42a23400889d44d87077f01e040ef8b3d4139dae90090400e4b439321ba00dd20e16071f0397c1bf40e2e039501cd0a0908a460294109f51dde9bd3468721a210d148d0f0344834581a7c0d9f0351034e81b8c141c282582f590bc10ec264928bab04871b20824d215110cb88cba4de9a34390d10868a468781a241a2c0d3e06cf81a881a740dc60a0e140850aa00aa728122175064928bab02eb01200199c84a4433c0243819bc8eef450f90b2419dea5640a45049a4543b407432e41269150e865c680b82f590bc00bbf02522333914d73fce0802849a449b215110cb88cba5924a2eac0bac0cce4252219e012dc090e066f225691ddec2c905378cea0407127c60a888aae055513fd59f3e0efe03c086f4d1a1c8d0f069f035b81b3f3fc60ef88b9b7a1304b2423b0eee824d22a1d0cb89bd34345234581a740dc60a0e13f7817ac85e005df81291199c8a6b0259211d88e063bba09348a87432e22eac0bac0cce4252229ec87f24bc71ddd040042a222f6d9f648ab6055b815701574074503b203ddc1f4c0fae021c01de90a540b9b2782044f00f9c92514a0e246950dc286e242a802a9c155c0d0f0344ca6e82a2216a86944c32f7bf54f9b43aa01dc80f90043802a221e050a540b9b02d50961d155cf426080085ea4a22a241809788492442339c085cd895e44e7220209f050a874230814280a88cf6727bd216b89efe1bd367c6a14a89f1887c40ac8ca5d85c74f7da7c3a58712c3a3dc605ab28faa52ea3a7c1db60fca45ab3d4192bc074f0214831de0b8c0b9b021c06f4d1dfd297609cc04382793070327ba41df10ef30b860b544f6e03be23be90ef23fed299d0544429513ca9155c4f4047430d3083e04151109cc04380de9b3d589eba8a460294014a81dfd3c5a126ccf54425503b6c1d5e96355f033a1682e302e6dff8c24d90a888cba6797a2ab8153e0aa6050b93ce80b544f40452f814c01d0c07c40253012a00cd407795a5987c0a79e0f4241df4bdfa694507384c7d8e9682d713cb09e6a8e9f0b0eba16a7990ffc50b54f4267b9095a942d52578a795216b89e4a87c40ac8ba1682d5097284b4a8e8693c50b9b87a905aa4b4b27393ffd4f19860f0e7603a283a681d3e07549035077a077501e041dfd3bca151c0548703704d009e90a87450b010e037a68781213ea3bbd1a1c868a42990343c1a2c044c02680641c1aac06a9376916351d5f05ae32d10a87434081a08151c054802a60debdcb9535f89d6e85c6276713b2c9dea8b8f1d9705446772214a8ed2536e8543c2a1d0a120a87432e214c8978e84d025f2028a914ee04ee0667219c16bbd3b89171e3dee9dc08b8f0fc34ede45c78fbb82731203c3b48cec90543a2e3c1f2e07dc478b81f781ef40fba0747028589c80843096990544450d13b29171e3b2a9d908b8f0fc14ec645c78fba85c783e5c1ef607e1076583a3c1f7607dc478b81f781ef40e8e9b270dc6963d0a87428433e3832e213989d5e8cca066581d380ed84ca20fbd049a432e339c914ac052c052d81d000e840ebf03b083c380f7407c107c703e3c1ef48f7f421d01001150e854445a7828588536ca02030c8d9f50ef0bb14071f238fd0e4087214391214a8173406e80374837580dd80ddb0951a1bd80df80e1e071b01c281cd60df6038301cc40e340dda08600d9ac0f388f4b552a8292c57982e3c102f4e6b43a601da80f2007d007f5136d07ddc100117b6ce5944cb0265c0e720758078f83cb81e2e843a0543a2d3c142c4bb05872a1864152ceb3e9b664e5243a081d801eee07c826da0f7b82a2336e49c7c0f9703f083a3c0fb88fba074703b280fc04d93271fa10c008700ef7429502e689b10d382969c2a1e09348a8742a233835141e0a17021d137f49c688e879c050a87432e338a5198e0ea607a32fe38645cb7ae430c8c30e6e3c100109348a8766da2110408840886040301cf111968d264693a1a511a1e0689068b01ab81b4e0d5706bf8a3d49c1e85460547827fd139c13d26aca314d63d70a87450b010e89b7c4e042700231fc1d4e07719b690e87076303e7c1f5d006209348a8766fb224fc645c8619075d2292c150e853266f50a8742a2219719b7e8cc7075303f6961b886191b3ea38f91c7e87204390a1c890dd006e906eb01bb01bb606f6037e038781c6c070a0735837d80e0c0731038d037689b840781429502e682180126b5b3583d190f5c8a4b02002af309b8e08cf44570fe3840bc34990d288d0f068b03439d8ec2a1d149c1e9774753a2f9b690440073701d140ea936d20a13278611ac073603b201dc81d96843a94350b4726d5136b89b5a8b4f1d970b4f1d1f0b4f074703b2a6d4c2d3c7bdc2d3c1f2e07e103ee23ee80fc04d930543a2d38142c0fb766cd03bdd149c043884ab0544429502e685dfcb67d65a6a10c0951c1511141e0aaa02860286c93c28438021803bdd173434c24951b67d837d237d91bee86e806eb0376c1c96072007333a1fa6ba231fc1d4e0771079783e3c1f5e07f403fc934343f0c2a1d985e86190310818700c3c367d471f238fd0e408721439121ba00dd20dd603760376c0dec0e1e0725838180e140e1a06fb01c180e620e1706ed135190e800ebf078701ee81f0c0f8e07bd2172408740a1605a782a1d51d42e3c18b00e9d13bf0a5fe17b6865c668aa17d817dc0640032081908198c0cc7075301dc00be00be7032f032fc0fc085c9021d02d3c150ecd18050b134b47abe82aa0800849a4543a2a380a900a9615e60b2589a3a04a45d8c0205d1a1c8d0f06930bb08467d346d1a1ebada1a4c06ca175c846882b00b5e1227c2bee9a1285ce03a601da80f2007d003f803eed0b924a1a6530a2d3e52ec10010934ccb542050205811ae08db049f812841cdc076003b602038093c0eca42e492a240ecccce3021d02d3c150e8a161d63016a49980854444559334999ca0eb74637831ed653e862e02a11e268563133198e1415110cb88a0f050b83add169e043a1d631330199a48ac6266302f690bd88bab18de22efc8a0c197115f686be46bf235fd1a1e0689068b01b841b2c06d10f830b6a8543a1b45636c8d1602a3027f905642f6d119e8d26434a2a31d1a1e0d1605630369c1afe28cf0bf10400424d3329d08100409022081108110e094603a703a390b920a87450b4bcd832e33281199407de42e482d3c0874ed96366a0b8e264d23c7c1f3e4c7c1f7505446646a29180a544c9107cb83c5c1dee843881c94c7d021d11eb585683baa98f6840045edb31f498f8899604cb810e813ac8d4a43532343c1a2c06e10a0e02d3de84410ea00c410ea3d6c3e5c1ef60ecb074783c5c988e4c72252e86f4e5a6c197119748b4705a703edd98aa4b4d4de9a34390d148d0f068b037281b8c141c2628214c498b60cce433c03379653ecb606d2b0cdf05d58caa10c500ce7464787a88543a43006f6c0ef74527427b82a2215650a724c4a4687835ba5fb42a1d1a1c1bd396990544455702a7c0a180a1703cf3278508601bd3421c034390d148ef74687834581adc0dc61bdf0507097c80f6761b0a1958143ecf02150e8544432e32ebd141e0aae054f82aa80a180a1725f083e5c1ef60ecb074783eec1e2e07de07bd03ee81d1c0eca03f001e7993c284300de9a10e01a1c86884345234691dee8d0f0344834581a360d3e06ab035b81b3e06a206e7034e81b8c06d60a0e02e387528c2a905a38231c1f6ecbf5466f8333914f44bc70f51049a465d32f8c978a85de02f302efc0bc004a44a8d0256c0964847025f203d9d65e247a219bd16c5150f0628080f87a8824d2172497b44bd9449f82d3c0874c8da0874fea297ae8ea697910400424d32f2108100409022081108110e094603a702d3c087408ce65950eb19af742d3e5d842a1d1496cc9209348bdb432e232e917ac85d605d581291199cb2f9033c033791cbe86e80725831dd0c602016433e22ffc0c9c17e20874c3e6962085c625cfa17380e98076a03c801f040fa007f007f503eed169e4a5d0d9a92989e46d2d2c1f2e0f7b076583a3c1e2e07de07bd03ee81d1c0eca03f012d410a88cb8f429537b08543a15110a140438077ba6f4d1a1c868a652eb0aa41a1e0d1605a38cf746f6488c707dba35581b3e06a906e3043001c96941c19d681ba01cbe4b5a42988153896dc04ee0dae04f48543a19711974cb60066f219e0199c8bab05eb2177866aa0f67429d01490d82c2a1d0cb88cdf066721ea114f4d54e150e854442acadef80a723c6d360b049a59a78129108b0589e150e84e6050b02a1d78db09ee169e065c65a292d0d1996076c96690ea625333a2fa59812cf11d8c07ba07d712c6c08752c760934cb3942504a7da59a92cc80874429b94350f0e021d070d987cc19710cc929f60ed20f1f07cf83f9c9602af4a94c4825e1754056002c521b110d8a8d0f034481b840da0141c41190daf5c1086d98a0e3a94820032c645edc1af936ca4582156c0ab715ef0698434d2343c1a2c06e1036885070f83c12690cb8caf845cf02e7c1d2e0769078f83e7c1fbc0fe707dd21724169e05ea46cfa1b451a1e0d1606870369c1afe2b322530ba6da55e22d1c171c049a4543a1511957a0b4f07cb83dec1d960e8f07dd83c5c0fbc0f7a074703b2809cc33dd256103bdd0a5410c0050b0dec91c9c8dd603d4237bc1496427b421806f4d118c08c7024ca12611a1c86884345211c009000d0f0344834581a7c0d9f0351034e81b8c42e01924850719a2c2a1d149c04380543a285a13dc2d3c3f041971956e86640753129f83f0410010934ca83448d817289552840a040b0235c0ed80eca4543a21d8142cc42a09cc0400424d22a1d9536840802048110408840887025101d381d1c88766bf94a9445eda197117d40ccb03ef221d9d28d2a3875780f9707bd83de874c328b66aaa4a5d043b03e5c1e2e5ab217540560190922da92838913f0d95049a653da24fc09400eca42e4870d80874c8ba0a88ca6f429501de873560eea073783bf80ef00ef7652e9298650d4139a535c1b281b343737230d4a5b45c71299894ca843a1f2f043a1d1d4a63421d0f7a821d4a609cd4840099e30400878b81f7837a6868a561c3a84a527a172473568f9707bd83b2c1d1e0fbb078b81f781ef40e8e90234a4843a601e400f8207d003f8128687ddc2f6d0cb8ca16252022fac1996074e1d9387dea51da29580e820f0f250d0f7b82002126994608408022001104088408860443812880e6d281a85363a61250d82a1d1d1e0f17050b1289d152d09ee75083b6b1d670233d08d0ca201e708fb785d5050ec08940bda59a842b28e1b32368543a2859a1dcea51655eea8e08008a8745eda2ad8156e055c074381d140ec807ba07bb83e980ef48f97492d2153191b42018080c093a1aff8e8e85cb3ac58543a2a5a3cdcf7e8a0ec95f065b432e90b008e26438a238a90dd00dd603760397c1c9c072e4b3910c08a9d05ee4725a39390dd00dd606e78391c0e2810524200a15d84074858144e394399dbe07ea9a4407c08543a1398903449d943bca2938862a48fc0f4d0a8747ff9273d0d0049d103c022938869a3d6e0a888686939d49ca07832711c862a48fc1ebf05446494a291815540a9e0294124a89348496a64de32510930285c61ce6c85e8543a3ffc0f008eeb075781ce01dec0782077f909f51dde862002990134091ce3fea02d51114c0ef8c7a6202409ced7f1a48679303049a4543a1971862a42801993b09f51dde8d160299013402e940d3a035481ab00d700dc622c4213b8153684f4453b829d8199c84a44338012b814548d6646b3a343c0d120d0e06d38352da28c3ffc92de8619106aa34580d280d3a035c036780da20dc60a0e125c10af2062003c0325107add1eea4b5525a091cc496a618a82e3da1c41ea191f83bde0af249644775b25103c2c2a1d1ffe494a03c023abc0e700ef603c103bfc84fa8eef4299013407fd448e70ba51114c0b54077643be2ff4c80902a03245b312c092563bea1ffe494407ada3d681e9e0f5e92830a8742991239e1a6d23f00e7c0ebb07a521720739a39b74242903680d30b841468781ac01ad4050e0b5403cdd7442485903d4a1ea9540642d5694549250efd0a876491a1df9149c4315247e0f578543b24751d5e8a4e218a923f075dc3ffc90e248e1648c017203c042a1d92224910477fa2938862a48fc1eb505c80f054902430c8188091c820d5468b01a501a7406b806cf01b441b8c141c23dd1da3a48021720775c76910af21c4602e448f88543a14c891cf0c1e09a26ef60e700ef60dd3216b80b5405445fe98d5490ef88a1705a710c94089807765cf80551487923bba09a1121e1dd6c3150f190a87452702e3c77bc3ffc91640780477581ce01dec0782077f9235d0c41216a388c343842bc922cc81b448b4245b22d380ef88eee420021005150e85444299013407fd444b0077d2f7e8258235524567880b0142e041143bb210488ef28817429e026d8311d1e3e87da8b0e741f48260a8905ac68950a87452710c5491528a8e02a40d1206f5e209790854305039f03d688578ba2105a381e140f5085ee465d31be50c40488b45fd8321c0c88064507e7a19690e588e5a439721ba00dd206ec06e7838dc1c54485b643a94ce8200a15110bdcc85c42d703d3c281e3dfa1aa92285c0f528f375a5122b3c4058474602c0210451e948576020d020de18a41005159e202c0e1b8b7a82e302a1d388c48620777214c809a04868614044879a1d83bdd7fd443d4624fb12c1d6750c54739a434d03d422e5c8578c8590f5548591fb7343b1def1cf82422010010934a7fb13f9a205d0d30869942420343c0d120d37035081b841a7e40df02522cbe40bc00456669b04d12009bff38543a3ffc0d040a8e02a40e94828389b05106301b850dc48dc7468781a240d180d2b034c035581b6c331b46af01aa8124ec75d02770a15050d4062a38bb479b450b91e943bb42f6d1ffe0c1b18cd070c470d21ba00dd20e4b039833b6848d91ba48f7e078507afa3d788df285444343480e82e302e3dcb5c2e3c747d2025168e05aa03d422e3d63451fb88f948a8742bc81880173647ac429203d3c1eae07a623fe21d421fbc1005126c8544475d91fc5088a0446073d239fd142e0a7e76dd0544604da285c79bc27dc0f4c05ee465d31f8d0bf80cdb03a811f910c4117d269523efa8fc286208f9547dd075d81cf81e9f1f6a150e8a96214047a587abc7cf8635031f918ae0bfe471f21ba01c4c0b064583a2bb8a1cd1f2917364703238222e3a38e4d2a43d441511155c429321810cba46e7a1ba90dd00dd6072581cc605445b342a2415111ffe079643430f36824d22a1d68768b4f104b8172408d088cf444b0129112ec04ba0a760bd782e4b43ba37ca1e163d44122837e412621e9e47961ebf0b5653990a874547015223c1c24d91cbe8e6643740376c0dec0df720750a87434081a08151c05487af70544429501a181eaf1e424b943dc30c7d073e8f090400424d31e151a948d4b468781a241a6e0d5719e284a4a3b8a0de83d3475e8a0e28318360a06e14371283b51a1e068906ab0357a3aec2a1d1536a0c60d82835b941bc8d0f0357475482002126917b6c760040ba22b8136c08ca4274a225809a404f20252281b90d388c1b0344a06c826881125a0251c683d44100117b6c74a44db826d809d0206e440ba18013de41001150e8a9b63a52debc54d889b604fd0205d0892232a0800bff84274a22b8a6ec2a1d09b4053a239ca22b8121e473c4687835284f7d014a0d600d6a02870a36820031ca91a1e0d0e0358035a8102e850e0268828dd2d5084e9464f024382a34831a08008a8745eda35281adc20de4274a2a6d09a404d1029a081b9102e8c1b40d739be0ee737ae831002e6c8e2a0f5e075dc71482d543f782a231c398e008aae02d544ea82d743aea38191c11171c3a841eaf8e98481b4209722752f5303d4d0eb83d542d1c169c3d410f530a874547015206f5e05aa104b8f4603d4c3ffc7adc376c1bb4513a47185bce412e844c0ddaa1a516f5e9bbc468b013f00d4c13a60bdc8c3b061f8bfe8543a15110bdc865c47ff8292c0a6404d0234ea186441aa84ec468b0352d418c8d3a06e301a24151c0d67235803fe80ea40edf03cb01f180fac0fe603fc03fed0a54451f07dfa2e6c18760c3f05ff238f90e4087224374037581bb606f606fb037682180144e09518126586c207ec423803dbd14548a7706478ccea28f91ab11e6c86200f190544635103ef81ef60e8f2352a285e13dc1269150ec25a0f3d062007db03fb80eac0f968745093642a2232e91ffe467642e881748174c0ba7074d83b5c0f2407d203f883f991fd6094e07f721a180a54451f1ff51121c1f768b9b02d5011848cf28b4e03f22f924896007ea4af722b3c7c7c513a885245151f2b07e4849b2151119748fff231ca297814be0e8603b101e240f780f8a03e321f240cd80f964343014a88a3e3fea224383ded173605aa232989728289c347403e03127d0d4c8d16034a0825c8c923dfa0a888aae050b83ce92e9445c94323075150e589c268a9d25ca0a270d1d04e7207c04db183ce92e95130e0a8884c8043f0286c4af2055952dc26e3c70f415111ffe45fd07fd01d481dbe079603eb01fe01ff6852a228f83efd7fd4448705cd918308c220fff2310a2d380fccc614227587ec87ff910a48a2a07e6630a01fb1893e8d4a43532343c1a2c0d37034a3b3885678f7e8281ea8161ffe0b472214914540b501f9a0a888fff02ac0ce190e62a02046eb02d1c0dd4144e0b7981fb1171c449f4c463a9482f7317cd0bf80bfa03a803fdd8a3e0fbe42d502e6e1fbc10050a8885ee62c991599133604ce04cf01e641e6c868602951147c7fd4448703c622e6c0b54040062d422d381e36c5c51d20032dd0c8c45c94ba503c1d36c68e4b437401c246f6aa03b429c822ac2e64b7af0befa232909b8e69a68bc990e068b0783e2d54151119748a9f05530285c1e0e974a226181e191e3cc5af4323075150e588e5a437401ba40e180e5f039a014856c64633668bc99a04c8703458136e04ec624aa06e82a230a2d88524515078db1681142e446c1e0f3a401e5c232dd1a4e86945bd7a19180d120d1606b381a9868bcc3b48759040142a2217b91576055e03ec83ed90d0c052a22b41147e2c1cb5dd203e84ee44fb8d12d976c15111974bfea224381f3117360580471321c511c5486e806eb01bb01cbe0e4e0397032dd8ad80f3b450b831f90c7c8674377d174a226183d99862c3e7a8a3e05aa0f99456145a39147c0b540e8f88e7054442f7232e98a988c87032203aa81dcc0ffe4343014a861b0872c43740373c0df410c022a71147c3f0c2e6c289c95e60802893642a2314a908dc08de046f812a4129407744343014a88a3e3fea224383b2d1736442e45a703b398a5a8aae050b824b90eb886f64ba501ba089860e3e093f87689eea08fb089601da20802893642a2313e508880445044701d590d0c052a228f22d3e2444ffa8890e0e8f45cd91461169710a68a28074945a710c961e4c15110bdcc4fa45570285c1cf4974a2261839fd1d2c99655ff686024159e431642c021cb11cb48576037401ba41c7c0701072302ff96c80e6fe4d12969688e88b4f1ff51121c08c20b4e2274909ed89d414df4dfd8cf5076b807ee45c744b0a22a054482a222ab8155e0a9f055302aa8142e44ca03f123edd0f3c974a226183d9d0fb88b9a0cb2a4b04301243164396239691cbc86e803748376c1bf40734037c9096c6c64cd6e898414df43d225d28898607ee42e63e1da248449f85cd912c9893ec4b046a52352d1a1e068903580359c89680a1e0c8722d9828945d287a823cfa875c3d411f8d049a624fa35291a9686a650632343c0d120d16069b81a840dc20d3f03688cbe409488896875f04004274a783c09d8a06e4324112551a2c06b412a8b45e8543a1aa40d5806b8206f0a9b8543a19711a94a0c64c872343c14f40c8f376d445f85170a87454705071418c06e146e32371d3c1e04ec4687834580d18206e46ab035980d6206aa0e3a2953850f511580a88c28b622ba285c88be3fea03cf2deb91a4c8d27434a2debd1a1e0689068b01aa01aae06a6206f0783d0374cc9d51ea8d16036b21a501a740d1b068d3b389a54c27b82bc8e7c221741a1a04dc2a1d0cb8974a2222235291a96a0c6468781a2414ee06a803708355c09dc3a19199d04004543a2f6d6fa284e94f078137040dc881743000113813dc8d5646aba1ab11a1e0689068b01ac01ade06b40e3c0a9b823090f5487ca43ed61fbc4188543a14c809a0428b5ff50f0e11a4c8d27434a2debd1a1e0689068b01ac01ace06a60f07c3fe82a2310351d9c87745fc421a180a541dce5eea2285c5abc1d720a88c3b821fe81fa10a54409b45570285c7a128f3e4a272b578258237ae4b0e39be8e3c206e8543a14c809a03fea7f11054442953d4182a2217b919748626062701db81fee8686029510f4463bc3abc1dfe077c42a223c190d0c3f885fe79dce82a221718759c38620ee710f5c1dfe077c478330f510d0c3b6b1e702285de8dc2e6c0b98efce864b0f4a1e0c8b971df50b2e87930e4b472721ba01bac0dcf037d051382180806e87760a87429901340412e9d17422606ed56f5e89fb029e0519c29f8155a2cb3065c45d710ca4667415110aac055810101006828b04e9886010d840ca832da0948847685c105444343244e8543a14c89c142a1d1ffe0c37436c21a2436b40d6702990a26830c830e80c40437c42e301ff81e0c8ffe07fb81730203887ee471fa1c810dd20dd6070301c280e0c0a8742a230d5187088a1703d2214c809a033134ba510df506f42a1d86bc8a2b029901340662684ec4324190e87ff01dd01fee101c471f238fd0e408722437401ba41bac0ddb037b038180e140df60383037680ffc0544478324300289c436103dcb0d79142e8c4e126c854445279df283dca13c013bc174a1b25a1e910a720c6f1bdaa69d84e5c1001171c3ace1cdf0773809d89da113af054445eda19711ffe4307463f819000c820642064301e600fb005f003fe30cb80ffc86862199a15e40b900a874dad014c8407aafbc0687af2783f022e58169ec35a808c151215550aa20c32432b431007fe83f022e58f4cc2a1d0a641d17616ca0978200212690dc28dc643722343c1a2c0d1b069301a280d3c08cf4a1d811a184d0129231a032ea172cd09e3012430e216322ff91cb4bf8f737f0cba471f21ba00e2c072c1d028633465b50aec0b901e0a123782a1d17b6853202680783c6806c2fa027630b6903741269150eb81b5bf5029d8094884722172813a51a948d4b4353235391a1e0689068b01a300d600d67035c034d8e47414580a3205124e43849085ab3fd38543a2999945417b9160e8b0642b4147b8300c2d8853d37af9a2f303791a2c1aa608028c6f0db1a392d0dd007020384878bd41109c25020e080bc4e5c17b918ae0c5a74a705444294032d94ac832de08028bdb42f72267c377a42ba0bf11e437c590b9668770bff05ff226bd0aec0569041b858185a7b47682d535528200212693bd604a445eba115831be367e14d612ca6c0a1972169ce85a1c4c9b8f2859069a83350a87421c02858274c1d0008710a6e187c0c76031c818e81874814e150e8a1655f90401438081c2009f484f9441d89af837d237d91bee86e806eb0376c1c9607204131049a4543a14c841aa84d0068b013b137b68694069d0d9e1063450711b8c8d16664f054442950eee83e603b2c0fc20fbb212f83edd150e854443f121a1884d48681034102a380a9037af05a73972a1309099877bc11580894205e0b900b4e0ee70e18873ca7132169c39a773cd054442d4909550d0c1f8a176cd9860a74053c196b84a4861709cb860b89af82a221f89668833ad0278107cc84364229429c82a78849286196f7733d4139da392d0e4c86e803748397c1bf40e2e21002bbf80fb887a8420021005150e8bdb4268014c83c1e1732427626c1440dc86010befa23b8102e8422026e0104574063d9e0a88c1fb139da392d0dd007050384908790a500f67607507a882a221565218108020a88855202a7107ec4e768e4b437401c140e120e3e072f8277883fc079e506f217b9840087a86075013403c1e0f674274a81b909b20bff1cfb8bfe877bb06283d44ded509b21b5c744b06191b3ea275d41bc0e3f439021364830e1e7a1a948d4b43532353983320d0f0344834580d180d0e069b81a840d5006e1069f8355c0d2806b80368834d8283841bb430c8d9f51c7c87204374037581c96073120cd03bdd218041be4298883198390079e4277031bc3cd0862816bb87a8824d22a1d0cb88a7a029e0333909488cdf2053218a0efac15110ab285396f810544539da392d0dd00705072f82778734ac19a077ba43005dfc07dc45c7106a40ab2b7be029ca0c68200212690a88853102a70831965f204a442eb08219664608ab040baedb8115c1e7a0b90b9e60a88852a03d423bdd0b90782a13be4143427d26a411b4e88a604cf8343c135e8bff407b091b02e40e7360c141ba41bac070a038302779bdac2a1d17b69e0a12378ca500fc4b3ad20b50783c09a0053202fc213b1744ab40345ff8a1a90c3204d9029c8a5ad09f80e4b5927079e82a2218b882440f6760af3054418de0a7e02aca31ed0a6c0a6e74c5054443cf3051d0c32273b43f12392d666c06e820a1a15380a6c0a6e66b7054442a802a9c826a079e60a3a18644e7687e2599b414385eda13b113ae89a766dd0bdb4725a1c990dd006e9038281c0413be1a90427d2267c114c1bbd1b1809af8637879a018f68e4b439321ba00dd20dcf06f501be80e120e2f03840795c671a0a0e4dfaa22fc08c0245e0800854445edadf450c3233dd19ea09ced0fc48e4b43932ceb4666c06e8037481c080e120e2f072f839a80de80dfa038081c441c5c07341cdba1a611a1e0d0e0ba501e7918de40f542a802a9c3cae09f644cf86ef409d285f8426e02ffc780c205e0a88c0f142a7079f5be6424d90a888559429b0256908c03399141d09de026805d28744a879e426cb7b582a2214a00f508f674f0537d1844b3ffe85eda301850d4b96c09d30b4781b105a91f3705aa02d49035176c0b1a2736a14421f6f040045eda1568156c0ab702ae02ae80e8a0764078b03ddc1f3e07d007d303e9c1f5c0faf02f8901cc0ef4c098205d22d1c0b54ed9a0a88c0994230902d4209f02d20c401f6a0a88c09c455702aa80a1840a103e721f6917363d1807cd22d3892d4337918b431de150e8534044b0ece580482a6e0b983b5f5cefa2d387c3a3e6a0fb4854442953b7ea00c0f978543a15110d000a8e02a4050710fb4b7af0370a1b910a540d0f068d81af81b3e069e203e902101f2e8b4f15ef062005cd902007a823e6a169c267a09e4c07485a384f2480460af707cd23e5d0c400b9b133d0d3803e7501a1283886e143722343c1a360698034f0249d0934c01e80450a87600e301550af2405b4535817601e9c84720493a1a650d120d3f7359049a600b812911a6e8d0f0de8a03da02010114809a1f3a150e8d2606b7080f57872232a0934c0170252234dd1a1f00060a888a1b803b0a1b800505ae20210e8847cd42c38802f00ae7ff8403c45a7072dca1dc19711e9c84720493a1a610d32869a468781a241a2c06cc037081b380d7006d1066722efe010c12690948b34f069ba343c1b360d9f3c0109fb11950b5676cd401709490bd645c32176191f411c87a7500482a2500647cbc2d3873ca233e169eeb16169eeb86120c227842f004a7c34c42b2902fd00110aa2055402ab01560200c9e1f0398a39991bac0ddb0375037dc28aeeafa53983fe150a333d467e306980493a23a87a742a1d11ccca2e11cc05d60493abb785b5413a513fe84f202788debc4654112503047a5df16410e037a68efe03c0ba1682a22a80d1554f7ea1a1c8d174d82a343c0d180d4a06b3080f50d6471e20a888a1b14e61457820021269150e88d70236023681d74849042990134062861a662c3e961e1fe7a172039c415117f8c3dd4539dacf500aa40529139ca515df4141511141e0aa605550285c7f4212881fdeaf7e9ee44fe811c7c87204374037580e580e670398832d97f443dc8465d253396c640430066f271180ca41bd41fd38fe990e80abf20b903bfa0b900776477725d28777c172077dc503dee4458657f3a8acf7b91040142f7216017b908576057702ff908228c570326020dc196e860c472d21ba47234b5787a3415110b8c3dd45ee2a1549f41410050a8885ee5f31a291815540aab02ab02a780aa43e871fa883fb85406273b59ea0392d0e4c86e8037481c080e0a0709071f037787ea88a4f03ba051384e72892a1fb0816050ad205680208a2ff918d41e6a7ead040142f7215d815dc0afe04e582ff90822b2a604ef0ded47a781bd476931d141c310eb39e19c151176f4052a02940fa285406273b59ee8e9001c968726437401ba41bd40dfb038101c140e120e2f038c838f81c8e0e5f073501bd01bf407010384038b81c6e0e46039501cd07e588edb03b90f8b0757c1005126c85ee465d2fac1172e0caf06570fc4d0aec0aee057f02ff90822848c062b8183110761c1a4e13a167016740b3b067f8130101bc1005126c8cba5f61816057df40cde431b033fd178e3ee002ef025690b42becd045584e05119e841a041b034a9096c868c02ea01b482f541005126c8c5a0677a17500bb8095a44b70fbb10844042a042b06e285ae01302080285ee49c0a20dc6d28060c04ef02ff918d40618427221181db741005126c85ee431b0cd3019fe8bc704ad2fb342702841a041b820d8096c8b1f1b4a018303c50160b17fd040142f72709410ae09df030c02ff918ae060c595836408200a24d90bdc856902b4023fc08228bfe463501861085c085b02d0a2c780b1c0b1b0677812d86548256a080285ee465d29ce57d1827431f4e016010ad205680208a2ff9085408570635016850c308b1b065581944c3c410050bdc8cba42bb02bfc15dc0bfe49c0a1068106e1c2743062167016740c960655b35c8200af9c465d41fc01fd43e2c0efd054442e30f9990a5415db150189ced1c968726437401ba40e320e3e072f838dc1c8c07340b0f010051974a7395ee422b3c6c64058050160729819bc857609c0a18d840a68837737f0fee139dacf51ee2c24d90a888cba5f15217440ba40ba7076b81fc01fd4094e1f2b21a187f74f8bc0efcbe491f2602a1d78a0bc56454701520152cdebe0a888a171d6407a082a2217182bde8b8e056783fb96aa4be3802860533976b8843e06e7a1ba00de00716022a0b2a8713238a90dd006ec06e7838f80e5c144e0b0ca5b88543a29380b9013541c313b6182a22f6a10b8c3db51ee10f751155c0a1702860f8342c3e87740b3aa2b3c76bebd32421f051391b9e8dd7437401bb00de00e36038d0115167460b5b05db0b778200a24d97c04bd41423702378125c86f643740f7191c7c49fe2c3c3dfe42e401e05cf84f721159e140f1efc23899371e51b60800840142c0280b015be041142090205d0b90049a4543a19717a32877643c0826d81a4c8d2a44570343c0d181467068f81b840d7206d20214a16f8090c0bd74252212c40bb00cce453d0711854dccf504e76ba400725a1ba01c7c0e5f1ee2a9631424c3dc60a2702e380b903bea171c1da22c3e87740a2727398200a24d90a8885580343040191cbe86e8037b0587d4040846e046f092e82a223b6c7b3833d41ed7a1a187fb49ced4e72944e077f217281fecb5501fad0a875ebca1a000d020682054701520152c3d9b5ece0952050909e5e7ad415120a888bdb47ff8f5ed155c0a171ebe2e7c10ee405f005f383d197a3037ae43c0a34991a4e869446952343c0d120d160346034dc0d9c069a036c81b4867720c370a0185ea83ff39f092a40a05d3cbc151170c43ace1eb80f09c78443c245ea601a19e75415117a92077403ff0f5557ad28a177a7933d40a270ed7c1facbd5f1e21a15110aa2100659793d5e9e20849a8467a11a11156088f1eaba18b83858ce867a788c6f741b05445cdf0233d08d088ab04478f53078d085587a0f0544455702abdea1415110d0c3d41476d81dc878688aae050bbd3782a22f4610aa00aa7055720a185eda1971188e06240625bb3a9e9aaf3083ae4f474737c37ae0f4905ee465d22b3c0b983b5f5010051391b9e8dda43740376c1c4c0716072581c880b00ba0502bb0337917fc8c5740ab3d181cdf02a1d770437ae0eed0b9b10100f425289c8dcf46ed2503c22d206e806ed8392c0e52072c039109d0c63bc95e0a63c34e8962cef0008028936465d2f3d50dd00dcf07178397c289c100642e902e9c0fd485a042e60806915dc4a56126c8cba471301c5879d885d105d381fa9159e2caa67a83b5c0fdd0936465d2f38514bc053003e40f38916acedce5c083dee0b5205ee465d2f30517f605fe063f8321c0c880eaa07730f30d737c3cc54725a39390dd00dd606e781c501cb63cc703c12ed85148c06591ffd3b5c1de00fdb8db18deb87a3cb8103f0ce6f9bd7410050bdcbcb244cd813380f303cb91702078c9cdf0233d115637ae0783a6d8d3a2a80ee080285ee5e51a15780fb0f2ae1c4cba3e0e2939be0467a22ac7670b7ae1d2d23ced0bbcb5c6150ebc8f1e4eaf27977041dfa780af0ce791a273b4725a1ba01cbe3c931e4a8f089e4943a3d3ffe1ce2777a3abe150eae041bdbb97b9e340f22d1fd42e041f770bdb432e29ced1c9686e8072f8f1b078febc781db58b81071b81f7278f6877203ba2bbf9de0c2f6d0cb8bc704320019040c840c8602f802f9c0cbc30c50fc10a8757020e5ed14961ea20ea80756577f0f00474b424d978683c5d425601d50540629cc139da392d0dd00e3e78010936465d2f11d0ba40ba707f50e6f8119eb7ae045581e8118de3b7b36c70fee5dbd02e6c76ea944e139c8edac36c637ae0f412a0314e60cfc00ffcefd61db633f01fed0d2646952343c0d180d37036902f693d3617b213ce2a6e080088cf4234222bdd98c1dc9df8cf088784e273b5d200392d0e4c86e8037481c241c7c0e5f03843c258543aee0877f4f080388e3b611e0d0a875dc107819e0d08340737c0a875de00ee0877d41511148c0a9e02a9014a076c20eef47772e6f8119e84684447822ac6d2207764637828393c5084d903173325820909af8543a1ce176c285260e7d39be77810401449b2efd508880445044701d590a88852a05cd89a252cbced7067e039be1de007ee8200a24d908dc08de04ab025284e76ba400725a1c991c9c86e80374837581c5e0e3b071f0397c1c5c0e3a06f78eef41d5eb9be0467a11a11156088f1de9abbf83ba415110ee8852a05cd8965d125c85ee484b84290196e8cb65019016590ad00aff05ff22d190ca2e81e0ed0ba9846cfa343dda842a1d76c285261d770400424d224d977403b8844ab03b3973ca08cf423426da0287608ab022501d71102e8c6f0db1a11581c9684a443740e9691c560e2f02ef2d76820021005093489364222822380e92b9e50467a11a136d0143b0225039e9102e8c6f0db1a11581c9684a443740e9691c5e05de0b450a875dc001f9026883b811d07a2939db0ccfc03f44100176b6126a67e08b9b4b950b976aa5144b0b450dcf5938a1ba018d40e4b0c7d07ea45cd35529cdf0233d11563b6e1bd70f3a8637814193a2a18fa1a4c8d2a468781a300da47ebe1f5ced8a17b68bea1da007de9d708f978e5b9c4c9cf30f1a82e605a944af05342159ea81673ca143b0467a11a108940817422b012911a6e8d0f06cf9dd4869bbb38832e22e29171685b005df8c90866742a1d0f728f5f43cd01e910a74053205238d9bdbd742f6d1ffe0beb03ca01f50764e3fbe76601e8629b82a1e09348468496a21001119e8468422b0112440bc2a1d5abc37ae46932349d1a1e06891028a355ca6e42a1d142c3236430c8ec68411420aa434a234585a28040055e60b54c40bc2a1d152ccdca5aa68456068b01a50467c10010a888bdb432e23ffc141e0aaf1d7da2fa817d60c4703120312c19940ccb07f7a285c0f42ad5e16b68deb9102e8d2644570343d99fcebdd09940788078b2e049d662ebc50cb88666078f83e7d70241269150e865c5d712295c0a580a5b078701ee812760cbe156e2b8f1152c28d955b33add420022f6d156c0ab761e30a875d220eb59151c0548054b0994972c4100117b6ae0444cb0265c61d8861904eb2352925901a9a1ffe0f2b07c583ead7024deb973e0e6fa5cea2a1e1ffe091b1d5e03e2c1f5607f207f7b47785aba7bb82930f5a9d59213280f100f1603c881e50739a0a875cfca14983c2c2a1d75208f1f07cf8af491b3e86d14687834581a1c069a06bf8acc83ce485261ead040045edaea4875288afb457d2345815cc0ae70345036a960742f690bd88bab02eb334f869d01b45721c1af9707e35fe08008bdb5d4122ad8156e07ba07d302bdd0d7c8d0f037085071d15c1a29200eb936150eba65478703dd81f0c3a77454b015305c782afc430cba3a8543a80490a4ce8b60800ba6d457da369d158e0d0f15708817820022f6d15f68afa456382b18102e85740bf105445d28a1a19cfc447819adc1a610d348d0f068b01b840da2141c3f5f0d37434f2343c1a360d9f0372050702f64cab45ff4740c543ce934150eba44050b322e8543a1864149c3a474793070d9872c2a1d149c1c363d330a8743c501f50142cb8120e588e5b4374037581cbe0e4e676d040054b2813b113aeb237469b21a300d800afa457da213d702c12690944d8ba74560f4b4003040045eda2ad8156e07ba0f1f0af78543a1424274c3529743c1a9a169c1cb72885367d3be10d0f068b034dc0dc206d1587b0a874314829a84f5434390d148d0f068b0367c1a740dc6587b0eae077db9ea839821cc90dd206ec038503838f13424d91794ce6a0bb40c5a3835093642a2232e90a9c055002a0029fc19bc895a462d33a89c20b9da8e8a1fff849b2151119749bf54f09a1228194e7832150e8681034102a380a900a9672e70efe03c0839bc0ef894424693234a91a1e068c069b81b859f14100117b68ab707cf93c983070b8682002790c3ce009264493ab9e509080d37440ba343c105c0d9f0f6f8af78543a2a380a900a9602a605071360a06e143722343c1a360698034f2e7984130817862b9e9a8693234a91a1e068c069b81b840da4b90a150e8a4a4c6d0d2646952343c0d180d37037081b480b522c3d1f6f0896096505c902e50ef7821b0219840bc1719cb5c105040bc1269150e8544465d2e5ed153e0aaa050b81e795abc37ae4693234a91a1e068c069b81b840da4141c03f12e60119be0a6a066f2debd0a78053a025223d9d12b605d8032902f690b8c0cb6439621ba19adc2a1d0cb88cce453d0def9bd7c2a1d70c00ef75cb7a1a040d040a8e02a40debd33ec11a12876044a38e1396942e30e5ac3f1413f0277415110a54deaa72b68d3746878367c17b485ec43f1277500bc00bbf07dba51140b522efe0fb939574687834981b3e4b0e08008d0e068f81a840d600d6a035b0363c0d980da7036e01b84258a8d16068f034b80d4c06b4035e0365c724eb8771c3521008726a0bda436921a301a54140e05edae4000bf084d237850400424d2b90012be05ec4252211e10da4848605af81a30170e8d2a042588cf82002e39c143c38ef040ba2f6d71d8840045edae4395c8005ec436921a301a54390f1c8a017e1180ca38a17b689bb05750275d0c1c2e2e720a100208008bdb45ed21b490d180d2a1c80817e172008424119f0a87444f014d02594269c3d441269150e8bdb432e226ec15d409d74214a1838171685e005df81291199c8a6b1478a22b829f4e3b5134c1ea217b684ec4dde817e10c0205140f5104005c480205d71b60bda42f62b0f43f220fb743ee216a45dfc1f8a0da08da643448346c1b9606ba03f12e349121c6e2a0a888bdb42950e29c0a1c16a803cf2e32109a833150bf1049a4543a2f6d0cb884ec4dde817e10c00060103010e2dd0a8a0a77053b033390948b24c19cf0a8742a22197119748a9b428e214c4193c0cce466f8339819bc8b6e02a101f711734dd0609348a8745eda3ffc134c37d14274a6ef409b405f84300828a90a28854505330299c0a3004a44ef7881291716962742cd0c6782002126917b68402026e013a513ae8c0602fc230780c1c090f05c522e2d14748b5a57200c9040a1c851105ed2129116dc86d2583e8acb9c352243c09b838725c1386a685eda13a513ae8c0602fc21838147485100a1d0400440ba105070ca85e036e9049a42522257d82ec1a6125901a6a0800849a4543ae0980b9038341c27a2a380a90141c4d8281b850dc88d0f068d81a600d3c9f220800849a4f218e104124c892753f9889e0090808174238810580948b43370790698434d2343c1a2c0d375c8b0d37434e2343c0d120d4a0352013a5377a26fa0800b4480f218e0ad1a1e069804932249d0908d0f61a6e06e10eff21a691a2cb9120b900485049321a610d348d0f068b034dc0dc206d10a0e2e42820022a1d6d0aa0c60d828e0151a1e069806b3035b86fe28a9b447385071102e86e2426e01a2409d29d9f46b58144147a41001150e8d6a03708507068068a9b46b7a1ae10d120d1606b381a686fe288e7048f8205d09b804e942880a36820021241120e081744d3013a5145e144a08008bdb469ba1a711a748d0f0344834580d300d4a06b3035ac0d1406b11be8a71e040dca03d460f81838134c08174483812410a2028ea17b684ec44eba91d1134ed9f2126c8544465d215040a841e4d04ad233790bb833a8101422b7901e4def1418c8a87429907a882a22833c41bc0f67453f079e85270ef7886037b0863785048543a2a38e8042d384e763ede08703bde6d062a1e080084684467a112548142a1d0a888cba448d82e380fb8b76f430c818840c38367d471f238fd0e408721439124a8d142c06e80374837580dd80ddb037b01bf01c360e1e071b038180e140e1a0735837d80e0c0731070b81c681bb410c005ad8d9ac0f3c9e181bba0771d0a6207a8450f8292c6ceab6e5429d029b83c203d9e150e853903d42292c0a64d9d6150e85444cb424b046aa48a161b980dd050a7205501ba5a1cb11cb48e5b437401ba41bac06fa072f837e80e680e1f07270d8f81f6e87a85b178292c0f3c981319f1a50701a4c8d0f03580369da0142a1d19748cb7465b2325c0cfc07a8466f2292c3012dc160a889dc71b9b843e51cbe8e6643740376c1c3c0df73b81054443962396d0dd00dd6037d0387cee0415110a9c36bc0b128dbf46e1a37250b3c03d9d6cdc368e0f5104014543a1cb11cb48e5b437401ba41bac0e16038601c640e1c0e37070f82d6c6db407a8450f8104514960857042b0da380a403d9e150e8544429b029b80f508a4b1b82059e06d1c3d9e126c8cba439621ba00df40e5f07353646849b215111974b6d34396239691cb686e80374837580df407050384838580e180719072f839a80e1c0e37070f82d6c143e36480200a2a1d13bc36da0208a766010ae085603cf214800a743d9e08028836020e02de916ee8c970da185388543a17b921f28cb7465b2437c2cf007304399219300c788f67437481bb017fc8628029d01c281c1c0c2e03cf276513804141208028a87465d238f91c7e87204390a428d0dd006e906eb01bb00c500676070d838d80e58070a038301cc40e340cde465b22d6c0ca407a847b3ad9b86d1c853a03cf276513832062e02c8816400822b449447d8b778637879e8200a20dc083427da080084da04571c35820022a1d0a6404d0106306c146cde1bc216b78817906306c1523a434991a548d0f034601b840d725ca2261217ba1a3489ba068d81b582fc42258119e84ba094904004d828831809d889d744d328188d850a878543a149014963d2a126c8544465d2d9800ab2854202a08337912b48bb7023e364d8200a24d90a888cba42a70706408228836020e024b916b60b7a45bba32a819d41b43066f2256918dc785e08029c24096d0a87429908319067c29b80a6c0cde44ad217b90c6c1a8119548bfe8200a20dc26b424d90a888cba42acad8c819bc8cfe0543018f112b48591059333bc82ed0325d05dc2ffc2fc431bd5e9c1001093484410221025180e9c093a074722e3c0cb89b351b070232d1a4c8d2746952343c0d12068c03708355c0d9c06d20a0e02f690bd8b61245d59053832e2176519cc067241e3065c4465a34991a548d0f034601b840da4141c3baf0d2646952343c0d1806e103691dd78543ad7490b9235fa050b35f185d5015800b1486c44362a343c0d120da706bf28f79ac50507011968a8745eda3ffc1a4c8d27434a234a9518e8d0f0344834580d180ac606d38355c1b6e06a606bf81b480bf0a8f5057d22f69184c0bab04eba18a8151e83c6150e874a5adca171817340e6f4527070d85cb035bc0467234991a4e86945463a343c0d120d1606d3835dc51ea314d159d0bdb4eef07795469417b96af28619030f0187017fc8e3e43740392c6b568b8f0543ad595149639ee0e9085a90e1b02e3c150e865c5ac5050706b300c7b594fa18a00cf00cce4535083c51aae8689069388cb8543a19710c60201646378d61c19be073c45ed233390bb28a7a06cda918828141b851a1e0d2611970a8745eda367d0da2b13746878345817bc0d47035701a981afe314d5abb8afb9aa9216a5ab9c30380a8c0524105d09d68543a2f6d0e908a160467234990d288d0f068b0369c1afe0b8f14678b125463c2a1d17b68a160467234990d28a8c74687834580ac20da70353035fc0bf0a8f518f00afa83bc221d87bd4292cd82cd16408c209364543a32e909880a161a500d3a569fa85ce02e882e98174e074c03b501e400f8207d003f803fa86a52b53a1a7f0fbb8543a51380efc8a4e1a9801f910c5c1ffe45678ceec39342d380b9013540eea2743939a2845629f934ff07dda51380efcb51903f222d38412e8d2646952343c0d180d37037081b480b90b0f608028acf1a83a1ba01c7c350b439321ba40de20e2e071b82ca916ee841a67470c7e431f286f528b2437e08028e26038b038d840580b2a45bba20e8208c15e4169ed30e69ee857905a788d4514ac0741698734f54a27345c91a8a3ded69d686e8071f089691c9e86ec06ff81c40a0c41bf81c3c5062696434e51a2d8d2211a8415e4169e34df43b00d20d123665a20800849a5a622102008120441022101d040e9c0ea60403024e808cca1260693a31f90c7c8689031406cf90d2c0d570b1f0407c1cde88f605cb310a957e02e3d91b424d91974996842970297814be0530078783ddc0f8407c403e4012980950066a0d7f07a683a601da80f2007c103e801fc01fd434a707dda2d3c171eb8124814063e521fa1ba01c4c0b07456b33ca8200a10c0087404381a45a3eed0efca40a031f290fd0dd006f6071301cb0160e8b06465ba2b580b740411442f1bff9a440969432d03bde126c8cba452f0297c0cd8d1d20800849a446b811b00ec00eca47572a868172c07664248a4da904bc4d50fffc2e58371a814a080285ee47bdad16c44b4863e471f238fd0dd006e9071301cb01c340e570583a2c19196c8ad606150104510be085e68a506b1035a190887bda351909328cfc7bdc373d1bb486e806ed8392c0e5807222ccf05200ca9040045edaa3d43a8c04ec505c89d7844f32bf9a1e0544892b0cba8543a2a380a90141c4d8281b850dc88d0f068d81a600d3c77fa11ce205e1436a3ba169eb8120a88850c51990fff03c023bdd1dec0b4f645d049a5a080d0751a1e0d370350835e81b1e06cc025222d68684c8b4f5ce90bdb44830bc9d0bc00b87425e21848116e08b615d70400434c0352865e884160276289e0093484a4469d234581b5428f50f510400424d22a1d0a7804a4469ba343c1a4c0d4a197a21058082820bd09d333b5150f0a8745eda14c82e64b3f95063026dc41bc86010bf10a874ba5013400a640a1e054da2899390c35be28aecf820a88852a540f33ea436921a301a54cf8e67cc0b4e0c09ac3d83090aeb869ba343c1a4c0b4e36d106d2587b1bee0a4333d419ee8cf493f341be91bec8df74374037581bb60e4b039003998ef841ba93a084d120de48de743740376c1b9e0e5f039404019944c1005160c94d045771002821a200e844b02329115c09fb142a08178200a14850a44842e1395047c096d06e907170594824d2249d39e2bc564de232ea15369b0506b721ae11a1e0d16069b81a68eff41c41653486ec030e0393d39dc100508a405dc025b220fce0d424d912ce1152200cb39c43992277d0dd8383a0a888554400b097b0bc90401449b215111974853605370256919bcb2a445e38caa4085c758e080285ee42708138808228bfe462f202982a22cc5c65d4100117b684ca039d01d640f100f1603c881e500f30cdb60800849a446b823681d7484d0027625c1828942f6d0cb88c470625b33a84db85f888a8234dd1a748d3b4687834580d180d4a035f01a281b5428f502762275d665c05f85933a070867f8cde849b232e90df40e5f19aaaca804ad432e91cbe0e6a066f21949056c6fb46cfc1269668e19726694126a167c059e19ff0d370350812f025242efc0bc04a36418a12920df4b2814374018713d6c91bd6bbc10011a1c06ae040ba26d8280c1eb136b62d77505584ec8707a1c210dd006e9071f01c9864be8c6a18f70400505b8bdb8543a197165f20bc6103d0a9b86d50a3d506accbe8274c14c854dc126917ac85e005df812912a3408eb044d04b2834c0352813aeb23709d9068406830cde84dd0327c51d41269150e8bdb42990835509a00d160276234e81a8c06b80368837181a948d4b50632cbe41a1e068902522369c1ace05d602fc2c9585eb4267c4fb41269097004ba04bb8c9245eb434ac0d3070e2226e392e0c6c0652102aa800867fc1269150e865c47ff813400a64174a195fa24dc65ae8c36147aa369d1b568d0f0346035981b6c32c64359018a90ce064220934865c506aa837964f68d1606a52352d321c86ac068781a240ce009ee43580359c095c77fe150e8d4a06ab035b809d2ad77427e0a9b824d22a1d657028f5106aa83791a2cca0e09348a8746d3a36a91a1e0d1606b7034e88634229c27d434581b54a3d619748cde464d0194432cc2f1cb1348059029c33ec5a3422981356108619748dfb072f81301178e337a0bdc8cba45ff2814d381a1c821c3c8710437401bb01c7c0e4f64bf0da746d521b591a1e0d16068d81a601a740d1a3bfd053402eb04b2881e218f91c7c905e037401bc93f3434e8218a831a0df48df64374037581c96072064bf049a4543a197141aaa0ed068b033391a7406b8053d20bc82f72373d1bb486e806ed8392c0e440bfe430f0315c63f4100117b68d4e03600275d09d88c260417857c82f729ced0c3c2ffa09348bd6425c8129112bc04ae09e90a87432e2299808ec0a9b4515233dc191e501e18de06e84111049a44af812c020cc1269150e865c42f30175817561b5e0949143a150f049a44bb012e4214c1269150e865c46672176519ec04b11537296908010544591721a180ffc0ff603ed03b9c0f34b8120800849a4543ac3e508140816046b8236811b604a103b001da80ed80eda03b801dc4100e080e024e0127862140eae573a8c7b56242320e42b08a31d04bc823117540560082706d099062779547ac2f6d63ec86be46bfa1b051a1e0d16068d81a440d6c0da7037081a500da20d4f02fc22f690bd889d7588c026dc08b8233e17b68afb457d2c7c11a1e0da755950d2606cf87d8823441d9963be3b9e17b68afb457d22b391aec8d77468781a241b4e0d4b02fc230984ebc2a1d17b6b15958cf21518151e31c3461b02b18518e0afb4467a1af91afc86c1468781a241a3606a806ab836581a9e05b642690301c13d489d644fd04ee98db02f690bd88bab18dc2343c0d7c0bdb432e2a33c177e830a0cb886e120a70bdb46cfa1b450da48d0f068b01a300d2206ae06d381a981afe0d2a147a817e1582004684467a2be908b88c2603080140109e4275a17b6b16018c782f691b3e86d143692343c1a2c068c03488369c0d4c0d7f06952935832e22eac630aa8f546d3a36a91a1e0d1606cf83718f82c2f6d0cb8b17002fc2c5c91a1e0691037083339177e05ec4368a1b491a2c068c0353035fc1a5428df119f0d4a035f2e358543a19711b4e8daa4687834581a4c0d4a06b70367c1b8c04684276217b1199c89e725a30c36056302bed0d828d1b02690353c27643b3d62423140461b0a5211a1e06e118a6a34580da20bda58a505ec85eda1a981afea5160cb8b14146730134809d88d4b475d21a241ace144a20a619720cb8b13705ed2c4b50ce2064942eca36f91a2c367a1b3e86d04368a343c0d120d1606d3835dc1afe28f561bb0bdb58950c4882fc419711b4e8d0f06b30366c0bb28ce605138eba830d311f8543a292c75d415110b522efe450b83add136e0ae6519d0a87432e277e90ae205e106bfaa339199c8d1604db826e819cc06b8029f0a9b8543a2f6d149c0927434c234d91a1e068c06d3835380d8028f502762275d15f68afa46072e30820022f6d61d88ab6055b83e7c1f4c0fae057ba1af91a1e06e10a0e12ca8543ac3711e3e0f2607970c39514961e1238808d4a43532343c1a2c0d37037081b455d542b3857dcc35918fe07f403fcac6882a2214a832cc2f6d0cb8ae774320019040c840c8606630331c0f900fea03fd017c017ce065e065f8c170150eb0c2452587ae82002126961083090185927738102e844a0234234991a548d0f0346034dc0da41b770949040050450205d0934b0a3025226e281a6e8bda4687834980d940d9b02342b9f02ecc100109349b7746cfa1b450da48d0f068b01a301a8e0d6a0353034a808d088cf4415012e808b0096f5773308d422b06de8467c1001093484a4434e2519d0d12084b0212036685c541269126e3069183da2ebc17b486d24346034a8a1dc10010934a08a040ba4b2860da0bda42eb012c008d08d274344835dc159cbd960da4868c069502258234410010804049a422406e2808d08bda4693a257c0962068906b3af898dc50bda8543a15111ffe0a8e02a402a580ffcafd3450b83d195abc2a5c58010c0ad112c046846932349d0d288d2a468781a241a2c068c035701b080db80d570362836dc1afe06d218192134413dc862a42b102ebc15ee85ea42c522cbc2c2c10011ffe081757b0822b8136c0c66140d0400424d23ffc602608174457026d8119e9467069321a511a5484a44687834580d1806ae06c701b701afe06d20503231995efebd8208008fff020101344089204684693a1a240d2c0d5706b3836581b6e09ee431522c385af0be7e0800849a57f98205d5e0684490687811a11a6e06cc034a234580d3409274238af24824d23ffc115c09b6176dab5e4119e946706878349d0d288d2a425221ab80db80689068b01a30112c0a06436281a680d4c06d206332249d09d2af4d44af82798162e85980bd52f6345870bedd5f882fc8424d2bb6d1a1e0d370252211596bcc10015f70af274687af0385d78bef85f72889b0238880f8493c10010804beee08e4bc8e5db68d0f5e2904004f4b881782002be450804056217d322ebc11362f64468781b080d98143b4693abd3c0d1205850362858a97ce0112808d08d27434481a581ace04d10daa2289823cc126917542d784365236591a1e0689069b81b40094885e00bd52f7b17c42343c1a560d6603650b5e008f00a270f5d0400424d234381a6e06cc040ba129115ce04861715057202f102bdd3c0617aa08008baf17b22343c1a1c081757b50225c28768d27434481a581a7e0d670259211e936b4289a0ac005b446cb21a241afc0ae715ef0d2628770fce42d4af2d83662f4f8200212695eac8d0f0687034dc102e84a4445781788a75412691a4c143f4467a1a2908b20d163b33057005df0b868f4b8bcf95e068d0f069b8b2111a4e8694469521a241a2c068c036701a680da4b23208008817576da22bc0ae40d0f0467a726d1a4e86944344834581aee0d9606bf8bb74159c2bde5d302efd07ed2bbf80f02af0e5e45049a469b81b305e0812924c16249e0934af14468781a601aec0d9b06cf8249d124c8ace057ba17080bd4895f0bb30400468701b30102e848405738b8a824d2bc0d1a1e0d3703660bc10094884480238873482344241912dc10011a4c0698023421050493cb5b82a24bb59158e2ef3177aa343c1a4c06ca173e0468869b81b31776c11200bac08eb023422da9227a349e09348fff0252217800b88896f0467a349d0d120d5706cb036dc5cf820b3031509ee889e869982eb023985b5c10011a4c06980467a1090493410010934aeb64687834980d9408cf42342bae45d8404a4434e234e90d120d1606cd01a28102e8ae702120b8a82002126912ec045604b781711102e8d9a43448688824d212c0095c2dae0800849a47ff834381a6e06a8035701b300db80817457382e29170c8424021301218179c0bbe0467a129118cc0d27450301a2409dc0d5706cb036dc16d6862a38b50400435f235f91afe86c0468781a241a2c068c0687034dc1ad406cc06b3836580d280d3611da8b9e40f02aae207ed2233d08d0ae7c040ba109010962e2a08008ac7020a05b6820029f2024d4b2005be8b812152cb962150e8a4e17090b8f05cb00bda42f624ebc5cccae2f4687835285c6aa0183c65040056100205d3c64935b468781a651a6c8da7034481a3051ea0d7706a72c358543a2a380a90141c506301b851b8c8d0f068b01af81b54b8d61a1c868a4687834581b3e0dc605ed2b0dc2f641b840da2b90a1b8c0bda42f6212690cb88bbf02f013568687234691a1e0d1b06a501af80dac0bdb547a8a52013ae8afa461305f8820021269150e865c469b8369c0dc228f50a0e02f690bd8ae1e02522176009620cce467bae16820021269150e865c449b825dc3bde8ce6054da83180d70abc709d9040046cfa1b451a1e0d1606870369c0d4c0d7f147a82bed5aa604ec4417881782002aed05beaab3215e92367d0da286d24687834580d180d0e06bf834a855bc205e58cc10020a888bdb432e23118188e062406250312c19940e9f076d81f100fe00bdf05f3019805ae6ade0450b8b1d03d0c10015aea2dd546cfa343c1a1c0d37040ba126929f8adb737e10400424d22a1d5b228ff64b4c81e855b4e2db70252234dd0d388d0f0344834980d3006be0349070c408d0845c44258109015eeab5a02c40b6d417b48efe454b092695a12225c822410011a6e8d3a4687834580d7c068a040ba212c18de0af7431f215805b243f5a0800849a44bb025bc08ac05ea440ba2ea818de0d0e434523f590c7c8d0f068b034980d300d3a09ba0ad681dfc8b9a424d0400424d2519c119e8d264693a343c0d120d0e068f81a840d980dbf03628205d568404a4457381780090c0b8b425e210a50a34194209025a860ac0a38209a0768a0b0c168a08941044576f0fca56b6ad698637944d82ef05ea8224846882952ae282688112408d0950e13d7040042a22b555142e07a156af0205d136c08ae0280a6d54467c12691a1c868a4687834581a4c0d3a023424b54467ca7305a9c3fda080086a606bf8275d109e2bea0800ad23469ba34e91a1e0d16069301af80d1408174200224d90a888cba42342233d115c088f04558212c0f428af7463782afc0c7c8e4b439321ba00dd204f0037d01c140e120e5f0717027780a0c854202a08337912b48c5a02ee0596820022a1d5a32081746872343c1aac1dce42a406d6c4f541005084404114543ab44d14961eb2593c8d0f036602b9c0934ad0a436921a301a54b2720934ace20467a349d0d288689068b035dc1afe0af745672b3e4094885e00243017a916bc2e1e126c8a8742a2217b912b605d602f522f690bbc0a8e152a81e8518de063e4725a1ba00df407090389038bc12b4846002a0ac99820021269126c854445e5022ac084804560457012910f42895b0637818f91c9687264727a1ba00dd206ec037d01c140e12071207178397c0e100e2e071d01c4012b4854105072141913bc862e04530b29c1dfc8926434ca1a691a6c8689068b01a301aee069406a701b0037848af744cf82afc159c89f642cb216b814dc2eea0a8885ee465d214a821800559453703379178eb26209348d2602342233d08ac4b52141c8b46461785788200234dd1a748d0f068b035280d7c068a04eba82d057d41269150e8a4e0493a11c408e804a442eca66f824d211a1119e84485033054445eda197158c42c0c450b8b1bd188e0c4a066501e8541609b684a8625a6508b0056239072c6855e921b490b52068c07e3a34a904bc100157682b77040ba1a295870822a188c0fdf162f016a47e5cb0e851ea2c52162c234dd58aab082587aac484370a15881a1e06be15f70bdb46cfa1b451a1e0d160687035fc3c420afb42b085f882002b0f50dc28dc64687834581a940d76035f01a28586a205e0934865c4a0e1da886d5276c51a2c6ec6093491540cb90400424d22a1d17b6865c457da2be90ae8084f04eba2759152c0c0e02f622f690bf08daa4ed883458159c8dc622a9040045eda34dd1a748d0f068b035280d7c068a06d50205d51ea0afb457d215d0109eabfa17b6a8f551ed05f842b2081782a222f6d0cb8abce468721a210d148d17468781a241a2c068c069301b101b3e0d9a069d037180d9208cf55e90822927bc141c4623831281d3e0edb03e201fc01fec8efe4295012690b520fca55a1077ac4cf41b68025222d681fac87a144b782e6832d08c6f02e22326c196c872c472da1ba01bac0e5f07270763831e412690cb88b9e05cf85ea95bcaaefd5da41001578804684deda1a51105e0d1606bf8afb8200220a8105604ec4efc0afb95de8aed42344349d0d1206c515dba0b08274a14704df411280ac47ff2089482c25750ab32147aa369d1b548d0f068b0367c1a740dc60a0e07f885ed410010934865c55cca2e78173e05ea4368a1b491a2c068c06bf834a815f6882b08d104004543a2f6d570c8a96105524b281a4c86945463a2be91a1e0d1602b2020bc1b4e06a602fc230984eb410015702a8c74415820bcdedc1001150e84685055220a8151c0548106304ec82002adc840bcacf855c28d0f06d381b8558542f6d0cb8ab2b55990acf9188e0c4a06258ad011a4c8d27434a234a91a1e0689068b01a301a3e0d3706ab81b141afe06d20573ab5682a2229180a5409261dfd0af742d4812691f94ab420252211580934ab4705ed217b10b1004b90214a13a04f5c2a1d0a9005e002f52162027b4225c175e2c5e0b5220971f95049a547aa369d1b549cb44687834581a4c0d9f06e3011a1283879620934865c45cf02e7c1fbc05ea5037a8f58200212690cb8aae146878369c0dc205a9158c0ac29173c0b9f07e3a17a90da294fc468b0212c1afe2bea0cb88cca158a02b9c57d41001150e8d7f4360a4b291a2c0d1b054b01a501a9ea38a08008bdb4a0e082a9259406945463a2be91a2c084f02ba01a980bf08c0e13ad049a4543a1971128e0a56052b814b014b40a5b03a103afc0ec20f0e03dd01f041f0c0f8707c703e3c1276093e065f0198851f08b0e14752ac985cd2a1a8200234980d7c08cf44258afa82a22285c54b81e7217b68d0e468d2343c1a3606be06cd8367c0dac0bda547a8176515f68afa456302b982fc4151117b6a9e843e521a18548a8aaa050b81e7154a20f7a5559a34390d108d0f0344835281aac0d5e1435081b9183ea22208008a8745eda3ffc54b88b4b153602a6d0bd20bcf02f40aa25080428544268811241aac8d5743562343c0d120d160697835e81b1e06cc06df8352c0db00d1e0274a6ef409b40c374575819400c0404195545812205c5c11d016b42e1a08008bdb440ba26d8115c09ff43572357d1a1e0d160695835d80d940dbb14cc080f50d20206e456581340183c064a0214aa9c009081de212360b9b1473a23bc5b74100117b68d6e46b7a1ae11a1e0689068b01ab81aae06a6142a0a1a8102ea06e44db288882002a954102ea85442248355d208411a2136c08ae0467a6d544ffc100151ea8b4f06d3a1b591a1e0d1b0693035581a3408cf542a290287ff8a85951ea8c3606d3a1b510dac8d0f03448346c1a4c0d5606b3036d81ad60d1a0315016a408008b4f1516211a10828082a02890f4b82002205d13d484e802002151109e008cf4457022ac0848079c451b031bc0f60863e453f078a4725c84984db6063e5464142382a223de916ac29cc1506aa8390a5405c80ef12a062ce929fb126a0a8181efeaa0203bc22e6d474c2e5d27141730289c2c1e3802389a150ea87613f9a1a691a2c06b814380a9b8543a151117b68d0e43442343c0d120d2606b7035781536868003e5293505330206e460f8306c0a00a742150e854445edaa46c0f948686126a0a5a81ef48b5614d68a7291a1c8d1a46878346c1a4c0d4a06b701b5813ae8a9b42fc226dc0f388a1712a40a659373c376920169ed2150ea9b914dd013b113aea9c046d3a343c0d300d6e530d040045eda17e11376081744d30f4b94c60a87820021511142e079c506aa34580d580d5f142a0205d136c08ae13ff054445eda3ffc17bc299554cc2343c1a1c06ae036e0a63d142e079c45a58835509a40c66068b014090d58046209e90d4a06b32852943c0f7f94880a63d1a1c8d0f06a50355943542a1d530004ec4353235391a2c068c035c034d81536a54807bfa9b9d173627f30ef109a71e97040045eda13b113aea970435f235fd1a1e0d1606d381a500bf089bb040ba20a82344100115f48afb442782b1c40bc9a1863f42d3d4afc2499124e8426020b081786a72353d0d180d1b069b01b04f39410015286a948468783438529e86a646a7a34581a36069403608233d15f68afa42b21fe0820022f6d09d889d7460701350518e768217b68d4a035f013b1181c2bee17b6a933468721a211a348d0f03448346c1a4c0d4a035f0a3940d2406d60467aa37c2fc4100152548d0f06930352851ca04684276220a840bc100117b68da702fc2a47809d889d744dd8205d1054082f1463846886a7a346c0d82a33e0a8885c602e401de1522485c903e521a180a54a44652023dea51cea3a208008544450b81e7141aaa0de468b035290d2806ac06878233d50a80d0e0457081782a221de10f94868602950a39d0b5c59d24b4aa5782c3328ec0f7d28f515f71dfa0bf128bf17b724be17b70d9f543a06d18543a2a6d38662f6a4b4aa5ca28af0a87546da292c7a5c51392d2c2e3c7bd43dfd2582a20208008d2606a50233d1094275e175416d20c341dfa04eba26dc22e4a2c0517c3dea17b68d0e468d2343c1a3606be036b0a33c0bf08c363cff061a3bcd09d74efc0afa936d884980c7c90194db49b3e85eda34990d288d0f068b0369c1afe0afb461b28b185eda825d1a4c8d27434a2343c0d120d1606d38355c0d4c20d55435018682fc42a1d0a888bdb42bc8825d1a4c8d27434a234a91a1e0689068b01a301a1c06ae06d38355c0d3406a6035c82a6d0d0007ca543f893500b54288742d70a1d80ef08b9b13cba285c0f38844c14350837909e885f842740306c280410011efe8b970a078a201124ca854284d28790ef1054442e3059d10b900b8e122707788a27196885cd8a1c03bc434990d288d0f068b034380d349fce50cc8d0e468781a60124e88ea1e970bdb4269013b10c0027aa4fe68698434ca34d91a1e0689034601b301b7e0d5706a70100150a80817542a86ef4505413a609a03d2e09a2044909e91c741e9720a913dda1bc91bce86e806ed838f81cbe072828470bdb432e23ffc4f3e281745f58311c18960bdf05f303fd91fac8b9b077f29fec4fd427f3461b81a610d328d36468781a240d180d3703508355c1a9c09d7541104ec820021370084c084a042781940119e8bcf17170400424d213d909a20896040ba1291084c084a480f0459094909b6102f280503f721e680ffc20c60d82850710dc286e246e32343c0d120d1606b3035ac0d620daa13d60f5f85eda1971173627e445f701900190c0fda43c0a9fd109348d0e43452343c1a2c0698069d27cf93f781001124e8926423a1426834ca1a241ace07ae44750a2786d7a1b691a1e068c40eb040153e20936824d28318360a141c4370a1b891b8c86e4468781a241a2c0d1b034c035981ad606b106d501a784f96878e47752249d124c8906047304a48200212694f8a8927449321210f30c9eb877d4789408d48469445d811782512104609a413a61156232a089227ba080289364f128508008d484695057895a86e7a1ba90dd00dd6072581cc4a11c9eb07774392d39dc2f6d4f4e0a1e0e3a0783c2fc4100148e8a7a11037280f5193e956a17b686014aad0400424d2235c0ed807700773a507117369e2a0800849a42a229c3d4f10277a446b812800ed807700773a50710a5406e14f0a8eae824d215110944074e075301d291d56941c429501b851cde8e7b4687823a8f0a412690cb8a772452d03c381f0c0f8e126a07ca93290151117b6a72813b2a2f7c17cc0ff647eb23bf90a5007b653ad07ac82a222f6d4e64852812f0a9d550be00be707ed21e050f5c88ea0f050249d48f698de0d3120c60d82850710dc28dc743722343c0d180d1b034c035580d54069e13a283bb94a9c91d249781cf10f5505ee465d2315c18b40bfe464d033790ca219620c7ca19718fd040142f72392d1c9c86e806eb0373d38bc1ff81e0c9b050a0e21b850dc88d0f068d81a600d3c86320a88852a052781ff81fec0f5f43dca8318360a141c523a21b851b8e8d0f0346035580d54953a1c7c07140583a2c190ad0056905ff22bbc208c9b9c0eac07ee43e503aac1f2c0774077381e680ffc0ff60d82850710dc286e446878346c1a4c069806cf81a7839e20f06465d299e80fd0a0a90860080804dde063e48138c7e8725a39390dd00dd606e7838f80e2820412cd725be52e5097644d3c26db133ba23580e6c075a03b083b6c0ee49b6a4b4632ea1974a0c60d82850710dc286e246e321b911a1e0689068b0346c1a4c069806b30367c1ad60daa034f09acc4d6a0eaf077d299dd4cf40e3e439021df10dd00dd6072581cb00e62063e463f232d918b441f639e21dfe0f55144e43b4299e81d9c8ebb5344031f91c968e4e48b801ba01bac1e68072f8396c196e8cb643230326c4ac825601d7d0401449b21100088804450447039b80e840e9f03aa03a59283886e143722343c1a360d2606cf81a784cf4074953422425c18ae0c5a100b063e863f2709d1c969170057f81ba01c5e168608d08449044b1c7085d502d383bd617aa289c266e43962396d0dd00dd6072f83938969417882f5432dd196c8646064d897691c968e4e48b80425c0dd00dd6072f81c504ac8264f132e21d001e1c991a0800849a5313a99484c8c8441022101d381d4c174111950f26079708318e2041001093488d70236023680ebc8eba428e26c8c513c12690cb8a63546872343c0d30263a452d03e181f1c0f4b525c07b09313a98d80f020efe360b0485124d04004200a17b94c142053430b016010838041142110205d4c282626531001ed92f0c3be90f020efe0777223b8134c5f7e4c3407ae03d601ea9283884744bb708e7125e21a650d120d6704d30a2a824d2197114b40f7f43bc23d2d0f608474125e2721c513c1001080285ee45ff818280b00842c0208a1048102ea5f843bc23d2d0f6084dc0483892f1402e28ee17b6a5f245f303bf90f6ca5eb0f590bdb52f0a13704bd48be703c0a1eb93c1491ee2838a0c60370a1b891a1e068906b5828ed120e8be61e9487b803da23bbd11d4141c4a25092792d885ee852b01d041d0c076003b103c3c0f8807c803e025071360a144e0370a1b9139f81de60bdc8dcf46ed282050dd00ddb072581cb00e44063e465ba96bc65b417b91974a5a54335096b84b2405ee465ba32d94af8871446eb039380c7c8c7e430a1cd382f7238f90dd00e26039481cb0160e8cb743050c9a865d2965d1c7c87204374037581c96072c0398818f918fc8cb7465b219d083ec17b94ada86e8072f896311cb6872e46eb01bb01c9c0e2a246d0cb7465b242904af89a770c7d257812b6a1ba00df40e5f0860095e4196e8cb64e9e08c800bdc8b0752b30b0692ba04018200a38f90e4092472407072e472f246010dd80ddb071501be48b9417b91c4c072c0583a2c19196e8cb64305018585ff417b91974865206531109820022f6d48e8a55602fc280f5137409a6051da243c40bc100117b68bde06030767d145484dc0477081785eda13402e94203d427701800ed1415111ffe05ae128d81ff00ea20752076f03b7c1e560f8b03e303eac1fcc0fef07fda5071360a0b970370a1b911a1e0d1b034c01a784a48252c4295252687ff8503c4a50944e4a4d0fff0b7981e013bfc3d6e1ffe0430128f85bcc488c1e020a888fff029505ab03c0410010a888bdb527922adc1d0e0ec603dd03ddc0fa00fa607d701f6928388b970370a1b911a1e0d1b034c01a784a02843011d3214a808701dea09348544527ca14a80a50077a43d9291f07a748e99424c13c9431f231f9169c21971f35049a432e2928d14ac0a5a052d81d001d7e0f0e03e083e181f1c07ca45cb892a049a82126031f231f9367c8628039621ba01c7c0e5f0a1181ef9089820974a8704f682a222f6d0a54052803bc21ec11e96a4b8125e21a610d328d36468781a240d180d6a06d38359c1a9c1c74123a217e10c1c0c1f146f04004493a249911ce785a17b68d0e4344234691a1e0689068d835281acc0d6b036b071d00bf089ba04eba183851bc1511086023a64295010e03bc4151117b6865c5230a2fac188e0c4b03a701db00f8807f005ef82f981fec8b97124688e990a540efe43d6210e03c1491a209348544421808d450a540528077f21ed90f589e0a123da34390d148d0f068b01a601a742393124f0fff123a230dd1b5e86da468781a30f02c100113ae84ec426e0269840bc35591aae8d0f0344834381a6e06993bfd0fff0dad813b113d48c374b5b8d57868786ae8200212690a88a44c446b0235c08d80e6e03b001da80ee00ee74a0e22e5c0dc28d0f034c012481d5c852a11c619689203210c048880eab03cd01ff9217c100108629022172e243b43a601e401fd490be1b9e0e3e086fa516513a490c908800736075309028283886e14687835591a0c90b91e1e07c80d829bd391a8a151117b6865c4295014a0482e8bee032001904190c078143d721ee12d588d0e43442343c0d120d6606b582899139e28de08008bdb4a0e26c140dc28d0f06b3036ec37a6899604cd017c8367e1e121c969c26467f086a102f05e009790401449b2151147b4846e046f812a812ac073603ad01dc8129407744a0e26c14172e06e143722343c1a360698034f08fb10a540eaf4eff0ebb865d22f28424c063e463f26cf90e588e5a437401ba41c7c0e5f071b838e828461b4702de233ac5ddc2f6d0cb8a37645f7019000c820c86075301d500f900fea02f802f9c0ffc8b9711d6a1a610d32869a468781a241a2c0d0e069b835a81ace069411da884980c7c9b3e439621ba01c7c0e5f0a118825c7e7415110a54052803c0a1ee10f5c851c4e318a2791c808e75124c892751d321eb947088e66424c063e4d9f21cb10e5c86e80376038f81c54533e0a888781429506004b6ac12690a88852a029401e050f708926423901208252415114716078142950503ca2742499124ea38411bba34391a1e1b5a407b040047ff834dd1a748d0f068b035281b5e203d4345030dc082c1c93102f1dfe0f5d09364a0e28318360a06e14371237191b8e86e4468781a241a2c068c068d834981a56069806ab035d80d880d6b06cd01ac40d900daa03550361c0d3c0b5a11a32110012ae04ac073b01d59172e234e1093018f946946cfa0a88852a039c277f839f41cb10dd00e3e072f903c82002126946728441022108ca863f218a1078c392d1c9c86e806eb038f80e2889d20a88a2c25198a1e401fdc852a03bf277f87abc1511461c0f9603cd086301e0c8a4f02e603d7d0f72a3120a2708c790dd00e3e113a28c700e28969c18fd0401471322c7913a238990e2886e806eb0397c1c9c063e481285d283d2482050c5004d00ba51c4a82a2214a80a500b970e2008b10268822ef02002100545e28acf0a1b080b008228412040ba8be53bfc092644838f4a85eda3bb91dde84dc04eba767d0c1c090f147722e0116da2cf824d238f90e4086e806eb038981c960731031f231f94590a2d902522865c45b69dfe04932249d0f528b4e2677077c45a7143b824d224dc45960eef5167a2b3c40581dbf03bb2847906ac1df1169c1c704e1e84688eff0249909043d2a08028b07458322b5901c41de53bfc1e9a0802849a449b215111974a23044b7024dc44942290471f21c890dd00ddb0703838781c4c0e4b0396037680c7c8c7e514aa2e5c367c852e052f0297c0a600f0f0253019a80cd8055943d3277f80ef2944e026402c1d15ac1afe4208a6a29137e276a1f2c227a114884a8d13cc865d139c100544d40f9603cd089c044f4227c4727237580e2822744a27089cd1e0c8acf1016077f8124e8411420908f6831f289dc63f417301e0c8906124d22711139850b028601006289c14df3a291436437b0dcf437521ba01bac0e4b0398903c85cb889900c7ca25a486fa72606e7c3939424c8dd6072d832d92cf00c9b03d8a24380bc017120c7c90df43962396d0e5c86e806eb01bb01cbe0dfe070f838a8299e94570a270506081e432e90f200cd707f722e5c4404063e463f288c421be872c439721ba00dd80dcf0715086f40fc894cf4a27088110efc85e80e3827fd4467c8888200c100509348cba42522256c43e08790066b83fb9172e2202031f231f9441e8e3e439121ba01bb606f6071301cb01bb40cb747aba77f80efc944e0583a2c1915ac05ba0208a2178497c437d0e58872e437401bb01b9e0e2a10de81f91252214cf4a2702d38e75c17b91c968e4e4374037581b9e0e3e072b01c501cb61678065b219510c2c0f574583277f8289c1dfa0bdca18b10db22e5c43748f0f10ec2392d1c9c86e806eb0373c1c7c0e56038a0396c2cf00cb6432a218580f4c8b064eff051383bcc18f918fc862810e1a38f90e4486e806ed838981bb407a64eff01de5289c14ce0583a3df9157e0b4e044b84a4458d4437d0e5c86ec0715086f4434c3dfa0bdc8acf062ba02e9093018f9367c9c430e590cba47cb01e68432a0c7e4314086a50e408dd603988337918b420970fd112d250ce81fa125220bdb509e08355113c058504f721631180c538217b6a0f9460d017e109a4089613dd0c5a062ba0168725a39390dd00dd606e781be842bc90c00783277f87afc32e90cd80ccf0200a17b917941c4010aca8599172e2126031f231f90c681b3e4396239690e5c86e8037481bb00df40e3e072f81bd01c6e0e3a071504300368e208905ff22eec0c100b7b4583a20d823f410010934a1084725a1ba00df410c010800f0687afa77f81e0c85cc0a27201b849b232e909e0213710a5a2e5c281e2126031f233f8367ca134039624a504ad424d90a88a14110842392d0dd006fa04ad22a18420e848e1b9e8dda43740376c1c964bae2522089e02d202c692d8672e21cbe86e80725a10882a22841c42468b971093018f9367c8e5a472da1ba41bac070e070f814e02acc425c2c4a91703cd1040043d2284590b9820e11e0d0bdb426d05d2809d2850e0603028dd0c1c17e208008401504b81fa1159e21084727237580e280896101602329082288ae2d5b06360c7d0c6e031f2392d0dd00705038482778e8c42499124e847102570205d0848232a172e60260bdc8e5f4398a1ba01bac0e4b03900423c63f4100109348441044304f685eda1b851b8c8d0f068b035281b5420d544eba13b10e7889b729c309274493211c4a13413b109a4040045eda13b113ae84d104db826d9063c1a280d4c0daa02762134906242e5c87cc100117b684ec44eba134409a409ba026e081e02fc45cb8543c17805eb42f6d40f217e20bf08cce46d5234586e3410f0982c27f84654544425243168677c14084df4269840e017e2181c04d402be2213c40bc1001082c082f0b6d05a91f950450045d0411831b0cff835309d78a868d4b85a7a008837d247801bec8df746eb0376c0e400e6641131dc7080e08259218086fa46fba1ba01bb60e4b0733142385a7144282a22771c0ab2901c070f21c410dd006ec072f8393ca11c2ea80b4c2f6a169e773a2038508e0e0a070937f9049a45eb217800948889611950dcf46ed21ba01bb60e4b03910407063f429a8667481cc20041b59102e8d1b1a350d37069b1cf182762275d09a209bb102f1e011b3f0bdb47ff9c9286af0501824d22a1d0d10868a4344834581abc0d3a0252211600a78281a08e86cd217b6a03d4687834381a6e0da70e78a17e11a6ca009377b05a9031b0c778f3a05ee89651ff8824d22a1d1a6e06ae0252214f008b0140a0cb886e10373019f0667424d9179405944595a25a85dd43cd80ee8513a1a2c1a2a2ce41a661ffe725e406a24da18de141618d40ca60c310aee0823095a42ee0cde847f2259c0968706a19748bca06750bba82bb058085ff230a82c041005299c842c0b0109ab13ed08a7096d06f646f7a1ba01bac0e5f072704018fff41cc51bac06ea0a27045d48fc445d49064533920601266200e36aa285a35aa0bdc8cba431b031a8e1542a1d1e1c0a16021d1c59843788178200a17b915760abe1657068c1a9d12ca057d27ccc57dc13e9200c91371c1f15151c97043905a7878f8ffc418b816ac31fa17b6865c46238312858b47e3d3fbe1ff015ef049a4493a249908e2096f09491fec09bda4ea4396e7f92150e8d37468781a601b3e05ec452701708493450843f6a17b20d2806d12585084b102f0bdb430107e4c3f7e85620fda8100109348a8745ed217b10b100baf02342232d0a92050804bb0790c09488d37434e2343c0d12069803490249908480817422e23c981e5c5a7a150e9fa7028507ed417b485ec495fa34dd1a1e0a4e3f5b0d9f4368a343c1a2c0d37034d137485ed27e442f641a601aec0d9f0493a2b3916ce2f6a0800849a4543a1008105c082b02342232d0a9205080493a1a610d348d0f068b01a440da205ec44bb02cb822e42a1d149c72de0bac0bab3bdf0400424d22a1d15f48afb4f9287dc43e988ac602b207cd51a4c8d27434a234a9396e8d0f0344834580d180526068701a580d3406d2040ba2f69109c049144af88f6820022a1d0ac005620fb087ccd0a921e430f39a205d0d34884b068b0232d0da2058817b504004543a34991a4e86944695272dd1a1e0689068b01a300a4c0d0e034b01a680da4081745ed22138175e08f6092304004543a7cc43e6a8d26434a234a9396e8d0f068b01a300a920d0e034d01b480bd89f38040ba7ba0109c12460800882e02e104918543a142808009dce3e4f04004543a34dd1a748d0f068b034983c74868a02a48233d3d0c11a208008a8745eda1971132c0997026603c981e5c04040407817c80be81ea90f58a15240a8c0a8f0525014983d841f04469ba1a791a1e0d1b06bb0367c0dc80ace45ed22eac36fc333a0934865c47ff87b85123c1ee846cfa1b410da48d0f034481a300d980dbf06ab835dc1b6e0d2a0efe2233d11cc05b10252227a912ec062a465d819402e242f690bd88b67095fa2b391a4e86891aef04914f6f017082f6412690cb88fff06cfa1b410da48d0f034481a300d2206ae036e035dc1b2c06de069502b39119e896f0252217580ae005c1022e22dad0a00864a465d8c66824d215803ba88d9f436821b491a1e06890346034dc0d2c0d2a0467a11a1112e04a4447b1b8e8e5b8249d124c8a874a21014283c749bed2677049a434c21a650d348d0f0344834581a6e0d77036882f690bd89dd405672175881ec193030642d3c3d248d0e43452343c1a2c0d3a281304004f42a1a691a6c8d16034601a500d8008cf423422be915f6884b3cb309274493250390d288d1606bf9e7282b08afb84af84a4849b215111974854e02a08150812b48cde45db110b8f340bfe8f3802be93cbc2bee0d7c8d7f4687834581a6e06d13c6108bf04e30a0e871f21c810dd00dd6072581cc4200c31ee102e8471048304a482002249d124c882e042708178415881782580bda8200a24d9114c08a70208a2569117e097b05a32217c507424d90a888cba42aca70840a820cde44ad21770192c33be1a1c868a4687834581a7478ca1afe9369068b01b442f641a601aec06be06cf8249d15f68bda45b39dfc834c0367c3be62f6a08028dcf038281c24082289de34ed06e8038281c2413bc141a126c854442630263c4ad410010b4c774a0a8886f246f321ba00dd80e5f03881e028efb040184bf8cff84838817868781a60493c38580e180a1f0a4318cd0a430a87428481340ddec256914de337a1a948d4e468781a301a1c0d37069b1dfe85878b368803055986878da782ec8bd6850f05128493a718c49341001105c2b3a1694057115f50d4f468d86c1842b89ca865d24018dbb44d6c2f6412612ce040e6200c40f20934865c469b81b848a94126908d088cf444b825d825242b9857d419711b4e8daa4687834581b3e0dc63baf065c435f235fd1a1e0d16037081b4417b485ec45d7105385ed24a4c2f642be915f6857402b10817868721a291a1e0d1606930367c1a744b0e0a888e3e439021ba01bac0e1e06fb043002acc100519748c6e0812a33791c7c87224675819d00dd00ddb071b037683b2e10460934865c46d3a36a91a1e0d1606cf834e81b8c0bda42f622ebc175c454a171e05c81def1c85150f09a60ddf881787ff835281b5e04e944eba269c61bc34e82524703c200c1005106c041c16f70a8742620763d169e0b4e1f6f0b8f3a87040142a2217b919749097031f275610e588e5a472da39790dd006e906eb0376c1b9e06fa038101c140e120e6a06fd039281c3e06f908600730408229d22043d820d8083409de0497275850a9c067602822141919bc8c5f459b817e419fe8a3f1397093642a2232e90ab29b5902a10256919bc8ceb096d05ee465d274f13a8a8e3e471fa1c81181e0674037401ba41bac0e1e039201c281bec0c5f48601d22861b1c7982a2214a865bc3edd1f2e0f1703ef03de81d1c0fba3a730544465d214a883bc1001150e8b2e0a212142808980d264693a343c0d1206a803610355c1aee06c502770161413d69bec058ba2c591754082f0acd093642a2232e918b60cde42a1015650a6c09ef04ad2118028341130df542d387e3c6fbc725c2a1d0a980f0643e501ff81fec6e3608009cb7023421128102e8d0e43452343c1a2c0d3a27bd1b36200d0a8e02a40153028389b050370a1b911a1e0d1b034c01a78e78c367d0da28d0f068b034381a6e069a020021269124e89264473011d0e2fc2a1d39b28681034102a380a900a960a0e21b850dc88d0f068d834980d30069e0234270f4112e71c217b48d9f4e68a53f11a1e045636e50c0f17fd136a124f049a4543a367d0da48da6468781a301a360d37069501ae808d08897025221de1149c53c608028544465d2215c08541ba94282a150837ec277a39082f6e1a549b6203461b218200212691b4e8daa436b2343c1a2c0d1b0693034e81a3408cf42522115840bc10050bdc85aa02c0210b02702883602bb02d6c17fc8c0f16f5049a469b87178d8741ba0396435281b5e1bbd061b84ec821309d782fc230dd1b4e8d0f1b5f0a874533011c8153684904289228b850f41a650d12359e0a6427aa3892159a09348d264693a343c0d120d37036281291162c84b00b1309a709d909a70e3a213a50a2c287a17b689a7051321804276410010934865c466726c140dc286e4440ba343c1a360d26034f06fc0467c1001093488e702390205d09021292093488f644af012b827b43afc0f7407784a78a35b90d7086b94687834580d180d0e034d034a8124e940e124d04ee13d50c0e030104ec8e1c8a878543a292c149c3bba0dd00e3e072f92d2820022f6d132e70be08008807022504dd03be42938783423d8493c20d8208c2858543c205d134c13a61b4c8d1b0d7508cf44579bb0820022f6d132c13a618de05a918f50cde45ff25b30398c6df4595c1ba06e7c31bcdd4c1068125c8856082305444637015080c7885594727a1bb0388416a42cb410050a888cba442b810a837528a0746370277914dc337a10ae042a140f0c5a366f0401449b211b811bc0ece43b423abd1d969bff481814ce831709de8374038f8a1b41511125e8aab092d09de0a090e264374038f81cbe1006286d0c5b19bd0e1603860287c2904148137dc1bda08ac12920dd01c260dd01c321a1e34de17b6860534b5049a4543a14c809a01bbc0a212233908641bd3434426c150d1204ba0349045c8dd284a4823426234276410010934846c075d21340de846d68de2c517c200413407ab413407a74100109348a87446b823681d6e8eba43af25aa10a641b230a250f464d98a13683dc41001086404e9442508cf86370cde8dd98bdb86932349d1a1e068903540355cdda41b8466741130a88413b827a413b1183e13a61b8c50720800849a42342233d08940897022c900a8200a10a810ae283a171c3bea17b68baf044b82f5d119c9b9a02c281629162e860405c705668543a2f6d0cb885e102cc833390b148b1745358181028ba12ca0dd038fa12de1246150e8a9609a6941c8200212691b3e86d2468781a301a1c0d3706950205d0948844808d10bbf0bd90c7e471721ba4393434a90d1806d202f005ec866f218d863dc11a1292e17b208008d0e03708205d2838044a05ed2525c23441520d82c44dc396411a1119e844a2d330d0f0370941c863796578695251500d1806d20bd904bc453d8cce826807a8826807ac826807ae849b2151112f4097e0ab310450d5d040045eda17d817dc0ea603b801f811f9c843a0d8a85109102e98de1a4d05ee465d21930192e404e126c854444b3025ac2acc1924513432e9196e8cb6486fa325c19f40720466f23758398c1428543c1065124e96b80d1d0a8745eda19710c800641064303d190f7087ae429d0291c0a640a374513235a91a1e359a0da42f6a09348a87432e21a291a2c0d3a06e301291199c8a66053b9b05822501588086c0468420ca349d0d121a3a09348d37035085ab8252434a92e82868c034101ae454dc2a1d1a1c868a4687834581adc0dc62e5104004543a151117b6865c4525868740f629a730d70a285c34828f3a4238014e82e948532026805f7d0864086b0c83a205d118e0d0e4d2ca343c180e06702fc50a874d5f06b2d0a6404014d6b810451b9e86e807259a5f8d2fa392d1c9c86e806eb01c240e281a760a6703ce91ef68b4f320f0f7e45a7013c008028a8742990641c1e749a7d43740373c0e121a7608231a310d47217b9352c10df472d21cb90dd206ec0380839181c5414ce07bda2d3c08741aa7026b031a817fc864c02b60315c30642f6d2e6c862e0447813e508d0899f04d7a34990d288bff0687834581b4e06a602fc226e8274c38f90dd00e260a6703ded08746a3e0c5c13e62e94687a1efc8b4e0543a14c8d0fc17b91c7c8e3f437401ba40e580e57065b2185032a419300c580cb74b65863c83920392c0e58063c465ba193062fc5094727410050a0c885b0a09040142f721030082408fa0d1486904345686280d268696c09e01a59422603df934bc86e8071f02ff918d405a90c7d06ee038001c90cedc223cd2cc303858b4100109a0101f46ab2355d1a1e068906870352c102e8432026e04e982f72193015b60c570304818b0196e8e5a4374837780de208aa08430a8742a22285c155c0f3a424ca14c82e9486f84c83a10e80dd80b4e07bda38a8299c3dfa1c1e8708437401ba41c7c0e5a21bf0a8742991a228725a39390dd00dd606f5037bc123424be0c788c7e45a38641c18de3cea0a8885ee4515865ed155c19b9447d067cc2cf0872c472d2396d1cbc86e80374837581bb6070c038c837780e020708071b838e81c940e4e037c824bd16b619bf0cfb818f133f20bfe4653030ac290c193015b65e3a33e819db432617278cef04018200a38f90e4286e8037601bb80e000e0f071b01c700e480e4b039601c68196e8646032602d6c337e19d84ceda13e10c5c042024ed09ae062fa2b68210c2a1d17b6863c463f213e8168e161a04d703ded0a6404d00210a10e8321c0abf056d0668109d88f7e460f82cb818de1442479d226d8b46c1005083c0b77493b21648164e31fa0802999c471f238fd0e4486e803748376c0dec0e260396038681bb40cb74208a1918122c092f4290216e809b2085f02c103ded08740a87429901340321c13a6080285ee4b3c21cb11cb48e5b437401ba41bac0dcf038601c641c6e0e3a072701045122c05224290230b809b20bfe45ad819302e4e0c7e45a3816a80b520f7b47bf210e809a043fa080299720b3c21cb11cbc86e806ed8373c0df265ae08028e3e439121ba01bb606f606ed0126109328916252b18010cb2a3aa8b6542a1d0a8885ee465d263ed188c0626062703a780ea00eda079383e1c1f4e0fdf03fd017e817ec0cd60b1f032dd196c84c4032303d69327e063c463ba283c142e050c050d02a7c154c07a2429901340149664e21c968e4e4374037581cac0def0b6a06548200a24d9168e190707b725b510dec8dee437401ba41b9e06fa0381038580e18071906ef037e80e020e37050f82d6c135c190e0c8a01045139408fa02902122812b49916420f025a85bbc108516de12da122c0520426c816a809d2843a1f7d0d4a46a5a343c0d1206b006b38287851341001150e853a0ba5210c810d614cd040ba50701a1c8a9b46878d6e8200a24d92daa8440022201114088c088e0737039d80e840745074d03a7c0ea8081a040f0252c129e18d60c6e849fc0930964a087ca1cb10dd00dea1235081746878d0e871f238fd0dd006e9037b037ac12341262197498090c66238f90dd0072c065ba32d9192e065219bd0a8742a2217b924fe16250b3c212610932872c472d2396d0e5c8470037401ba41bac06ec039f21c080e120e160386038bc0e320e47073501c040e10070e0388838dc1c740e46039a0387c0e080a1f05ad861dd141e0a17028602868153e0aa6026b0292c09a004c40c420622c0a4284d904e5230bc0b428b4702d5016a41d1e8749421d10fe8274a1a511a2c1a9a0bdc8cba43290329819bc8bfe462b188182f7218e0300605ee465d22ff91394064c0290a18310ca405b806778cde8543a15110bdc8cba426205e400e928b4e0c1d8337919be0c970b54814c83094986044eda495509b08c17028f02dd919dc1566150e8bdb42f72197109ac0a4b0268031a817fc8bff062b05f890c188d0f02b50369c0dc20e8f42fc23339171e064e2fd1054442f7232e90c78863e433b033ac18ac055945bb22ff9147c051e02b7215f830c42a1d0a88865c465d22f280cf00ccf02a001948177605594290a14c40a7090194c0582858301a063c4283033fd0c50062c073d217780b540e8f42b702e3c08740b7643230604c28380cce42f622eb819ce86d043448dcb8370a52351a1e044a069305a64467c31b80c68272a0bdc84e0288f0e5f4398a1ba01bac072c03901678861581850290c1005126c8544426081540154e0aae0262826382e088440022201114088c0e6e073b01d080e8a0e9a074f81d400ea80eaa040d02078bebc2f6d1b1e0da705ad017e115cc415e1acc0dbb03248a2a8543a28a91acc8d67468781a240dc20d6f2e510a87465d21398142c17b5471f238fd0e4090a3437401ba41bac07000707838980e48072c073381c280e620cb7465b21930192e073e4b9b0337918be8a4b0329053380a640e7f4ba90e8f865d22f2828da127f0b1285c8d0e588e5a437401ba40e120e16038601c641cbe0701038401c441c6e0e3a072501cd02ebe0e7f4bc62333c0ca4178f424a02d6c2f200bbb0a24a16f10c9817360bac856e82d49423850f8522824a02d6c5bd432e919bc8cdf064b85d080cb8874945a70113025a40e8f421d051091a4c8d2746952343c0d12068c068701b081b4e0dae03708355c0d8a06d20a0e033392ec2063c4677a18c00ba80b2e063782f6917ae8585073d219e80b14857a2d6d0628080f873e8543a14900e7c85320ba904b48747c17b919748ccf0b3302ff918be06340c790cba45a7810e82e8e0cde4ba5039e918dc141a150e84da029d1732866f8325c2e82144203a4a3168a6f42a1d0cb88d2646952343c0d1806e1035c85070199c8a77153705ee427c213e90c1226be150e85320268013a51a9486a64687834580dc206b80a0e0a9b82f722f2818ae06082cb50a8742f7232dd196c9678087ca19180c980e7f4398259582c94073e45ff214900dd20e8f4497a30b80e14043a02380281c1cf48532026801368145484e946b3a1a246a5c17b9197496ca0b1f043010df48df646fba1ba01bac0ddb072581c801ccc10f943130313831e43ffc1ff4075203e301fe02c7c16ea0b6aa5b68860410050a888cba42ac034180d080cde472fa1cc51ccc86e806eb0376c0dec06ea06fb946e86fb237dd1bac0ddb0390161b8935945c849b21261093289160245011f0253a256a0a543d7e1bac1c822d38396e0bdc8cba464381e092c7c32de0a48053a153704004268827b91ab48d5b43460346c0d4006c60259220b858d41a2434cc1a2436c4100117b68af602b0815880bf08817426f0c2782f104bc8209081782002219c10dc205e2d461512150e84da029d0a36871324384a3d4316c14dc13ea0870092649b508cf82f621788b4dc375872742f6925a617b20800849a422c022b8102e8d0e43452343c1a2c0d26069d059e42344100117b68d264693a1a511a1e0689068b034380d840da7036281a98102e858502fc2112809a80b16430004ec844b84a482f7232d92c8032de171c1fba171c3dfe171c1e3a0d120d3f09650401424ca126111ee0916082305aa096922c1915dc483221be18fa1794056a0326032dd0e588e5a437401ba40e320e37071d02d6c17762dda09349631150f05aa0c7d05ee472fa59280dd0092f4396032d9196e864c02dd02ff90c2c160a0bdc8e5f439821ba00dd2072c06f5832d9196e891a4326032985ff410050e588e5e43740376c1b9e06fa037c84300a3741005126c846e046f092f8252258b5175e068117af049a425224a44112e0bd74a46941c848704bc83288cff8725a39390dd00dd6072f8396c87cc172078341720757c2e3874b42e387e34399887cc23e893cc24d90a888a0f050b8143014360aae055782aa82c0e8957025602e382c143a5a09c818620b5414cf4a368756849b22a1d197495a942e7017440ba40ba605d381d300ed4079003e081f400fe00fea04a7019a40f4084c40af181f9116ac15ee05c707ea8200a2b3c299c8e27437481bc41c5c0e37059522ddd10741152161c0b4e0226052342838154502d5057680b901dfa171c07ea47f72572d1796155a44558533d1c4c8e2a437401bb01c5e072e086f85a2824d22f6d0cb894a50a33853f0119c8bd7469322ebc175c1514068781291199c86a106d381b980978848005bf012610cf88dee46f7a18c00c6206e906eb017e11c940e4e05ff8317c63bc24d9150e8cba4a6d229580e82076003b103c3c1eee07c203e201f200950066c079d213102b2a0f7e45a7157b85ab017200ef2959005c707c08200a2f28299c8e26471521ba00dd80dcf0717838ec0df0072e024ca126111f40411442d021780bc80f96486f8b468543a1130291a141c0aa2855a0294a14fc046722f5d1a549514034601ae42ad40a9b429907a68543a292c3d34197117960bbf0667218a40f4c901f46ab2356d1a1e0d1b036101b180b0a2c5e17b6865c4467234991a4e8d0f034481ab80d840da70362816140b148b174302018a40bf08cce44db818c419ee281a09348bdb432e2116829f808ce4a33834991a4e8d0f034481a840dcc0d3f06ab835dc0d8a0dcb0a92a2f2c0bc205e20a8d03339094884b243148339d13dc8b1a45b301818a70412690cb88bd745d782eb82a2804a44667212f10c640b7e0cf9049a4543a19710a680a6a251b06e81cd50a87429e029e8948c14d054dc510909e88d2743448d578543a2f6d0cb88c4703120312c089808ce46932349d1a1e068903570355c0a04854509ed040046cfa1b491a1e068c0687034a8119c88cf4225010c840bc1269150e865c452b814b054dc2a6d14d4176608008d0e035081b081b1c0817425e21610109c2cda09a417e209a2159a169c1fa20bb433be09a2205e0a68089609ed0401449b2531908dc0b8e02e401da11d5e8774493f849982d5051f82f742d58a0ec10011b8c948d468b011240d14205e298032ea19748b8e02e40520c1df487ee42d5052e0241811f808c0032dd2148107618ef0aee08baa2c191bac0e2a438c01c781c9c0731037601be00e5c049848520413120e831de0cb88ce6033909ee82002126908b008ae0a4aa343c1a1c0d37040ba129110d60baf0a2122f5d1a54868c0da50400424d234981b3e046845eba21ac175e402a080086e146e32343c1a2c0d2603450233908d088ae28bd05ee4a3c83c190b54147a0583a2c190ad4057617fd147508030401495e016a828da50c21c4c8e2a437401bb01b9e06fa037c049c094b438991c5486e803760397c0e5c43e608008d37469d2343c1a2c0d2603450233d0864086b102f05b20acd12bc093f85160200c40bc39744a1c94b4100510f4087708230d26434a2343c1a2c0d37034d135b88730401831f22d192886392e227e1a621c6e0e3a24ed09db44d50bfe824d250e032e41ba0717c2a1d0898050a08d104004543a205d115e5092112e11a214d6339e0ad21046175605d6251b0e26438a21ba01bac0e5f072714238583a49d015ac10461a1e1a621c4c87144374037581cbe0e4e20790484102f0dd60e29050a119f0c7e4820863e89680a8782a22263c08a211aa159e2c1e150e865c434081a08667424d90a888cba45e5014b814bc04a60254013242acc2e5c960c100108d088cf420a0109040bc34980d304d1a17b6865c45f302f9c66741001150e8bdb45270285827b813de46878343827da869a469b234580d18069406a70233d08d089d742762212810544f2a0800849a45eda249d124c9374425c81a5109488d16023881a9813ae899702130817869301a609ba4100117b68d37469d2343c1a2c0d26034c035280d1408cf42342249d124c89d74276210a008300997102f04004543a2f6d1ffe055a055b0157015740bef074381d141d8c0764078b03ddc0fa00fa607d383ead1f5c0faf020284cd80ef4898709aa13a8835f21b011a1e068c069b834d89adc2938543c4e7c0bd88d9f4368a1b491a1e0d160346034dc9bb44df11a6e8d3a434f2343c1a2c0d1b069581a601acc0d9f035881b9017b4849a4543a2938124e892644af82efc0cb88cce4673019c417560485047b2287809a0289a08028411443fa373d0dd0377e26de0bda4368a1b491a2c068c034d034a8150e8a4e0493a2499142c4cee150e8a4e050b04d6d257e90fa0d350a87435f235fd0d808d0f068b01a301a6e06940368834d817b4935b42a492bf824d2249d124c895f025c84a482522176066742a1d0cb88681034102a580a980cce4370a1b911a1e0d1b069301a600d3c0927499d892686e7a1ba91bb486e806eb0376c1c9607310391103c824d2233d08d0896f025704a48200a2a1d0a88865c494404c5d0d0006810341033390fb486e14371214a81a1e0689035f01b281b340af707cba10f0087c062005cd8104525820dcf43e721ba00e58461a256c1302498283e5d15ee86be46bfa343c1a2c0d37034a01b4417b493070bd9061e030e0bfe8543a285895fc10052038843e200512ed097524be40bd886d1468b035fc15ee10501f2f10500543a3e5d15ee86be46bfa343c1a2c0d37034a01b4425a02f6a0a88852a0fb5072225a50401497101f3922c0125a457b8401921c83e5e080292cf0208a373d0dd48dda4374037581bb6072c039881c88200c49b208b00896094905e1252305aa20790cf71537050a257f0a87421f03e5d15ee8a16035f235fd1a1e0d16069b81a500da20bda495f85ec86ed2402c95e41269119e92a508d10dcf437521ba01bac072c039890f9824d22a1d08780f97457ba28580d7c8d7f4687834581a6e069403688233d08d08bda42f6225d8096012920e40926b46eb037d88604343c0d982e1e080286fa46fb21ba01bac06f603750126511f410460dd01bea0bc00bbf024d21971175e0bae0252233390d3c8d1b0dc9089f12b504c4150f127f024c249c1091206fa484701ba00e5843e60dec86f943740376c1cbe0e5e21f30b56056b02d6c19748bca21a305ee458322c1d15de4416126c8498424ca1224843c43e43ed41005126c8e3e439021c890dd00dd606ed81bd81bec0dda024c2126508f808fa04ad21224208c458024a40f97421d0af7833b053882a2228684ed416a4926c4704150e84c4092622d5822923e6a08029217491fa38f90e4086e806eb01bd81c4c0df605832430010bc12620a8885ee491822ab8218086fa4374038981c960b064583a18f918fc8c2a03040bfe88baa37581c9c07310912a2bb8160c8e2a437601cb821481f6a0bdc8cba463ba452c1f348c57062d02ff919bc8aef0583238a90dd8072e234d0544465d247e0240611ea0906031dd0c7c8aae08a5846008d4c10051c968e4e4374037581b9e06fa06f781c508f6c10051c7c8720439121ba01bac0ddb037b038981bec0dda23db0401472fa1cc51ccc86e806eb0376c0dec0e260375037dc160e84114860117688f3218a0208211451f35054448efa2ab821808c7e437d21ba0725c10050bdc8cba431b031a819bc8bfe48e221ba01b9e0411481a82b5c160e8e27471521ba40dd80e2e072301be00932914b041f03e690c188cea0b2d0e260583a15a08a64100508600af707cba10f0087c041146e7a1ba91bb486e806eb0376c1c96072c039881c88235c91690fb511ac45ab114c865d231dd22960f9a462d0337920e81f6a08028a87432e21a040d040cce43ed21b850dc48d0f034481af80d940d9a08c321cb11cbc86e806ed8373c0df2118c421802bdc21cc3e5e093084994240011c0170e8bce16d50cb7465b21918193605b445e70b868200a1cb10e5c8e5e437401bb01bb60dcf071501be481c420fc24cc10051bde0714024c221785834392d1c9c86e806eb038f81cbe0e5b21490dcf4375237690dd00dd606ed81cb00e6207222149049a432e21af91afe8d0f068b034dc0dc206d108a802f690bd885d605d581291178c333a09348a8742610261825243e69150e84c405d50113017b491420b150baa05ed21625208c1b420d7c8cce468786e186bf21a246cb4171821ce111b0886844d8860c1ba072fc2e3c0fb48f9742d5044b51cbc90ce46ed841bc8174449920de0498437b21ba01c7c0e5f21f310db08910437c217831de08028e3e439121ba01bb606f606ed10c782a222ab8218086fa46fb237dd0dd00dd606ed8392c0e400e66081e216a887444429087843a2192e33be220e430619bc8c9617fd1102088207da82b50bfe8879043b887cc10050e5886e806e790ea8274a11300d4c8468468b069482f7232e9196e8cb6464b8193020e0337a0802873146eb01ba8875410050e448ddb06ed01045087c0b8f1f2f104f0a89043c021f0411821f01cc5218810460dd006fa218105ee465ba32d90c9841e208028e4b472721ba01bac0dcf037d037bc082290c021870b7745bd233a85ddc10050e588e5e43740376c1b9e06f908618411854da14f0252437583754126511f40b8e0f9d093642a221314131c256a080285ee465d232dd196c9074033a0303c19bc8bfe472fa1cc50c2c06e806eb038980dd40b8f05c7010451f2e87ce421f02b582c1441fc65d432e91c7c87204374037581c96072c0398818f1196e8cb6464b907d865d2392d1c9c86e806eb038f81cbe0e5b20ef0c5717fd0936472fa39990dd00ddb037b037dc830411f04ad424d91c968e4e4374037580df40def20c10cb6483e033e866f417b9196e8cb6464b018505ff432dd20e8067419bd05ee465ba32d9181e065117fd0401449b2122410bc0b8f05c703e5d0f9c8b064713238a90dd006ec037d01be012b4847c093306fa46fb21ba01bac0e4b0390040b463f419710d9806e105c322efc66742ff90ad0160617361f6a0d0c1f6a0d120d9616d5040145e5021680912085e02f20b46834486c586878d26823421b150d12349e0bdc8cba462b83168809c1780252431f9205a18fa1256848a12b50411424ca20fc583c10051074041e024ca2c1d0df086ec1c5506f909310c6a02f7232e917fc8c56031b0cde831b0316866f417b919748c6b063702ff918ac337a150e8532026809ee82f7230f818742ffa0bdc8cba463f218f90c580c5b05ff218d066f4100109348fff07c583eac0fe4402a1bb61c8a102e84a443452345869d4151119748d0703428cde8208a1c891bb6376a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19223 23318 == neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| pos 60 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| pos 60 ||| pos 90 ||| neg 103 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19223 23318 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| pos 60 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b20 : f 20 = true) (b22 : f 22 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b60 : f 60 = false) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 45, 87, 97, 120, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 22 ||| neg 43 ||| neg 48 ||| pos 60 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b43 b48 b60 b90 b103 b107
