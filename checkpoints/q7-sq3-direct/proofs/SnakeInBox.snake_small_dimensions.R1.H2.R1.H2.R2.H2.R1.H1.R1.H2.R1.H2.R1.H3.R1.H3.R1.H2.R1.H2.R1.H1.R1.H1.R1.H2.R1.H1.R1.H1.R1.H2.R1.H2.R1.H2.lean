import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 110511187370119))) (.fork (.fork (leaf 110511187370117) (leaf 118482109776547054372307076)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 1155085) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269272494218) (leaf 25840603750407)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830836371463)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 51129505521691))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 88255274414894044026257412)) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 57727112241189)))))) (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 97318524477583) (leaf 131403384938639)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 106114751783085) (.fork (leaf 130572843752768134553338000) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64325255864341) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460773) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 105015642841239) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (leaf 192))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559217) (leaf 17248559293))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 97926681115941660810297348)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 40136939708425) (leaf 48933166948361))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))))) (.fork (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455598217)) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 51132727140421)))) (.fork (.fork (leaf 59929625468997) (leaf 100344827939109294114947140)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306155323589) (leaf 114912724033677)) (.fork (leaf 130306155323533) (leaf 130305886822541))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 140244250453817950360633488)))))) (.fork (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (.fork (leaf 1744981) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 134704470319253) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 65427317923927))) (.fork (.fork (leaf 52232775720983) (leaf 48934106488855)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (.fork (leaf 135804116164759) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))))) (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103972048137830297449857048) (leaf 123709622509781)) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 140202833862871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 123709890896033) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7181492323)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 15772475619) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 139104127590605))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 66528440279127)) (.fork (leaf 69826975162455) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4260103)) (.fork (leaf 4227337) (leaf 4276489))) (.fork (.fork (leaf 4243725) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4260127) (leaf 4227361)))))) (.fork (.fork (.fork (.fork (leaf 4325665) (leaf 4227365)) (.fork (leaf 4243749) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4342101) (leaf 4211031))) (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4342105))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4260199)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4505997) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (leaf 4440469))) (.fork (.fork (leaf 4473237) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (leaf 4489631))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489649) (leaf 4407731)) (.fork (leaf 4473267) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (leaf 4555197))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (leaf 4473301))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (leaf 4473335))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 1335307))) (.fork (.fork (leaf 11543085067) (leaf 12080021515)) (.fork (leaf 483339) (.fork (leaf 1597451) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 16643981323) (.fork (leaf 9663832080) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))))) (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 1335315) (leaf 11543085075)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 876563) (leaf 1925139))) (.fork (.fork (leaf 1204331) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (.fork (leaf 10201096216) (leaf 109961363914776)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (.fork (leaf 136349643374616) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (leaf 876579))) (.fork (.fork (leaf 942115) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (leaf 11543666732)) (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 11677818926)) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 116560447045686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 14227767355)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1532019)) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1597547)))) (.fork (.fork (leaf 942147) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3b381dbc0762075f83ffc0eda875103b804414895a875a077f83cfc0fb007d903f981fd488f685fd0289311cc3f0c1d841dbe04006250a10141d5c0eb7223da17f41d5ec3a602fe075e83b7112750ed005fd88f70400624aa20380ef40ef7623da17f0874c3c3e0ed24480624201f54871485942242a1449223492a942d2016a013be0d7643f02f6d87dfc48e888cd12088754b4f687368b565a7d447b43eab11f0874c1f7a88ea144a0ea20ebf03b083b781ffe44740edb04f08881076c88e343eb433a443c875f0144d889007502227a15247c380771433c01dc087acc4644767c2cf87678144d0ed2445003b0309ac13dc4459456b8f6287c10e48e88a6056c17790f7c53f7485956d393cd8076ba15b613344a1dc8e510f887c6c3e2622483ff9272f10e20c9d0ff20b28075019d490f8916ac0b570adc90fd90a248674887343a543eec3e383f0b107988390fae0c9c07681f0e01da41d7e076a47ff910b17ba0442643c921fe116af0e9e3a9cc42847ef2168e1d3d10707b4910863a9c85fc221121652210d10800ee10f8e16ae0b4f87b707f6220107e18289213c40b948fff220222e7c1d6e0fb707fb817300b9a0fef42fe0481970c806c04361219e80cfa0679034581a20660614a8872d076103a842f983ad03bfc1f2e0fff03c010ea43f942e590ee28b5621fba17561cdc1da61d54cea40ea00ebe03b110f890ed20fff21f621fe187561ff667010fa21ffe07f261d50fee83b8a3ffc8736c3a305ab079083b4c38b87ff81f890fac07e403f081df00fcd0f3a0a24b2ea433a04e5c09aad1a20a24b3a903eb01f900fc2079c0757813548714859421e4a1f3867521f22220a05125a1483bdc0fc60eaf21d7b0edd0ae843ba03f02169085a286740278bdb582892160413bece420a24943e0a5323efd0b5042d1433a013c5ee841449247442d1433a3dfc85ab43a785ab438b878fa2d5e1c5c3b7a1cdc2d5a1cdd0e7c87430b560a9205ad873707f403fb438b87ff81f351f3e07d287350770872f0778079b03e3e1c5c3afe1cac1d461c8c1d443a9c9105076701da00ec2076e075f03b7c0ea0076c0767814490a26c2d52185a2b5c0ed4c36d42768277c09e004ee03b8a19e00ec0849503b2a1d9965f8c1d620e7836b80dd832ba594a237390dd48644032342598289b0c850cf043655a78909892090c22e0dd9046c42892144d195c8760424a827b8837ec2561f168f161255285f8035ca1ae91aec86bc433d033dc0cfa0cff069b81a940d800681034f01b440d18069a0366833f81daec3360969225bc0c143ed6061ba11c90c260cb644ff851b8097884b104af8490d9cbc100108028512465721854186e860a0304025b8196c93ac4284816f4129e0cd643b32203d18ec41d60205065a080cc1dc5863cc2f984d74312217b81d810a2685fc1f42a215c714038e11f8c84b486d2efbb62014874946d701b5885ee05fc216f3c58a17b21da90a24851344ef90be885fe8528029290b4d1b5c32e485f105135f4281dc50cf0056c84d5426885f105fc7b9f0771569ebdcfa13581da985e03e8503b8af1cc3b050b790dac943906d701d2420142d982171b0b940ee2bc73691905fc15a5b66a828930b5c0ee285fc027842dd96bd876083b0215b05af6b4550a1c8cca076b4144d0cf1075e0a248674859f05134294332f87e724469a14c14490ce2051a051b848cd1b2e86cc4366a1b390cf40cf7033e819f80d040695069b81aa00d80069e033e035d81a6c0771476f01dc02552428c61528b54468be37a7025aa12d15fac428e096901da90ed2076643b2b096927accbf2225a051359c0b09b1499804b5425a2d17c0b300b36056b8bf58851c12d220d121480665e876903b323b5d1dac8dae064741d382002f1c42e5410010b94c280613584c8c499804b5425a24ac45fac41a25e3892d28289b09ac84f889ee691941a2420021da40ed4876060e0a2b5c649404b44259210340864b18e020e025b86b7c4b4a2646fc727bf6144e0a26b05384c505135829c2569b352e48d0b303f020ec1051244ef90978844708665aa2b4f0467f24a556a0441220d141b4c0db40e8e838f085703a88144d1ffe4250433c076d8ea73076908ca07610767810010a2485ca611481da08464848e028e844f9837ec19c0345a1a31261292d2433d019f4093a049c034a819f01aec05d24407ab5019c2d08c00ad908662090b32f4377236b80db4074a20ea0766856b82b780aa2055203b410885227caf70671b421960e18f1901dae8ed645970f6dc5a80ce0e0a24c1bf60b284b490c144205428d048cd1b2e86cd4367219e80cfa067e069b81b001aec0d360a68ab5018c7411b10a248cae5bcda17e05a8086b9435d235d97d3e867a067b819f40a2806850687834dc0d4a06ac036001a040d48069a0366853455ef80c3744b78127012be339743098fb58196c850b4a3702438215688cf4210a11410aea0566652d0ecf03b03073c3b3507043b041b59248306ea0e6706f2172c87450c6fabf3032ac144d5af6c1ae436b214840a460a4f06d73dee85cb232bd0e620e8f658f05134292bc6f8289a27b9e374fbb50c9c0edf834534da56a3193b85cb232bd0da486d94ca1a1b4c0db40646032201d100e6841a3175d0caf56bdab9010da486d64ca1a1b4c1b5c064403a201d243bae19760ec20768088283b380ed20762832d0512428c844f9123e2f85095492b79ff8815b00ed48750075f01449195c8caf60b8228dc0a2a09df027701db80ec0c0c243b321d955ce010125f16836b81dae8615208981bb00e92361a594a2b50118ec0644035d2197519ee065e03688f12065b50325826a876e0950105950a24851d028c8247c7fe4af8525530400423621449195c86152089848cc809c92a9435ca1ae91aec86bc433d033dc0cfa0cff03400343c0d4a06c0068701a781abc069a067f030dd0c14060804b7032d92758850904a78257c0a3caf6d4407a11e808dc04790208a119966be855a022e216100b0a15a20a248cae43b021db878dc861520849044c246640d71f168f1611dae92a9435ca1ae90cf40cf7035281b000da20c374304032d9199e05bd0284814795eda8cd6423a813f418ec2f130ecb0d974366a19e80cfa06c006bb04aa4186cb211030510828289214740a2c0519207aa215c78b092a9425801ae50d748d76433d033dc0cfa06c0034f01a68186e9073235b0cae606b8f1617c5a12a9476ba1ae50d748d7646bba1af10cf40cf7033e819f819fe0680036001a780da2069a0366833f8800c0c37476b218205c748cb6463b3c4882a90b5ed0da486d6436ca650d0da60dae036d01d100e920734032b2b5183b341db80a24c0c3428e9030965ea44fa8156046d43b021d917cdabc6e59570b5ed0aa406d2436b21b6569c819434369836b80db4072d03a201d240e68065657cb90021c624144d0ec8c04b076bb023d24668d974366a19e80cfa06950360019f01aec2d51095481d99096884b55bd3814300ecab2fc46d70387c0a52850118c90763a041ad3bd15bc2d6c1a6424c505aa40dae038a8d3693276b4d00ecd406b46d70d3693276c07009548d9a969e0307805970ffd91dac86c24318018c80c68067d092e034b9bd4cf6dc1dac86300319049703b341b840dd806fa06ff8387c0e58073e03a481d341d3e34c8602724aa50d728d765edb819e80cfa0ed6469b81b000d18069a0366825bc7cf4bee91e28a52f03b34cdad69c63e168077058120109009c80528dae037081be81bfe074903a683a7c6990c03a09548cdad69c63d176f930cae4657a1ae51aec867a033e834dc0d80068c034d01b3412de3e7a60152c2d8617a30de7e001d9a32768c8e0ecd0ade16b60b5e86990ad5206d7400b87ff848cd1b2e86cd433d019f40d2a06b5033e035d85aa212a91bd38d9a90ecc876542ceacbf10ae80dae1f8022b79a6441d1469b4bef73277047312813e218200211b10c2a0c374305025b80990921002652257c101e8441029a0e42508ec08ee0823061c430ea30380c10bf2671c2f7a60a92056d1fc28fe3c0ea00ebe1fb68ff6108ca3e4f4236a144d7b143f011e21288a4662c85f60230822f84d200474569b228f87cd44ce67e12bf9042fe816047b1434c846d7038fc0e4c074502b9014497b0a078e5fd80d38c7f7004004bd80907466d6aeec436021b090a7c0a7e1ec7219e80cfa080f4349834b9aa041449146e123346cba19e80f1486a81ec32ea98848814497e328a37028a828bc7bb0378a583681e295dd886c04360a32385d52867a067b819550bcc3cdd434c81a740d7206c606cb8367c0c8005bc030a8f63968bc3138448512c671c70eb703c10fe010bfa366a5e6caf62869908dae1f0387c382ba0fc087ee28eb703c101e450bfa366a42cc01fb908623d8a0a1c8d3211b5c07020707838fc0e4c07457a5707501f9701dc87ed885fd7b0f05fd1f9b03c790800846c428921729195cb4e30bd8014f40a9abf4446d70f8687c2c0a5e052f81749101e861102548fa09146e05150517813b8654c3e0f030e2bba07b240cb64360a11c90c100cf702da01b141b3e425e0800851242e52f85814bc0a5f02e92203d0bcc04a90c6fafa0918ec0a377cab3d8a1a64236b80e040e0f071f81c980e8afc4a08620ebe02fe8d9a97e3abd8a1a64236b80e040e0f071f81c980e8a2f915f880144913bef4527e34d9aa0968bd7d096b05981daf38fe4919a365d0d9a867a033e81a55a3e4be450f14851345cb232385d52b44f42310fc21c98c17f5b3542f780c6006340a13247cd0a1cbd5208caf8227b14f3620a268c8e0286064ed1b5c0e1f072f01d2431e4e312172caf9f432283a3d175c86d302f201cb40aa6858d0b913eb0442b81d881d9cfb9a08da847318643aa983b8a14490ce80761076f81db87dbc07687d410549088281da40ea00ebe0289213c00ed0fb520a2489fe7c370513569e8d9a97d74076056bda1b490da6056c03870e3847140336b5f0b0d1e40ec686c243b2219f41a5c04b4425aa1d996d2c050c09e1876582328f6d47ba68ed659b5af8580ad82d4e120e8f45db7ec1d880ec205125f480fa4c7d4287dc03ef21f550ce80bf7026a8fa8860c01e320adcf7be0ee2be1c0ed50512465721ae51aec867a033e81a940d8006cd028f230dd13fe525e0a5407d65f0e0fbe82a48fa100ed2051243b8a19d07d1085fc60ad3e8543c62b4f98304f1d8289411947d021dc67a2e12d20a24867403a801da40ed015b902fe3c74823621449195c87634e60812e0186ebd9f43098120c196c847242803e1b83b801d880ed23e68169eb0608236a144d7c9a07611f2701da05a0a3e5651148f628662cad36445f028f808e89ce246eb22c78d0e4f9443b54184417ae861c48d10d7e88828f8200bfae48e7b109a4208dabc6e57800f8b47c8e84734a5d046d5f15ab8e97c6e08d7446b2f8d508ba0474437621bb91b5c06da03998d3690e94be5e1b9cbdd477c90401422a810250da4b1a6036983738538a235a40c62d52788538c446d701b580dd007331c05a235d11acad521e36997d8289a1cb07bdc8a1f13f0ae7882a4be02821d13168346ade5919fe0d9e246706b946bb219e80cfa06c00366848cd9b5c365d0d9a867a033e81b001aec127869d105a9787f07020707838fc0e4c074579b50512433a02fdc0ec20edf03b70f7e83b5412543b0444140ea00ece075f0d141165e059a02b68f0f028943b590ec4f0f60b38ca7e0a2686ec070f81d24788ecf66211a113e0289232b968f23db9030ea1871206a06121eeda40e00cc0386423a90cae465b2d3dd17f41729195c86b5599186b68c6c2d52876ba1d810ee2bdc27b9b056c1c5ab37e82cc8d2f8696033a70329a1949647a863c031e81a550cf45146227c85990345a19e81b1e06534329218f00c7a50de0d4ab4640d4d0b2e5a9914a05a990b371a580ce9c0800851256a88d21066d0080f5a542247c123c113e59ab81a2d22f8067a22533da145ab816943f041e350b463c7a0a2485134657232bd0ec69cc1076701350186e8c1f03098901927ba32da090604401d54a16f1662c17290ba4b13549808d76875f0980deb7c17f43b54d38c991c1799ebe4277c71c23d170bd80e205096884b54919ae1c81b2e86cc4366a19e819ee067d034a81a501aec04b5425a24ac078ae12aa0dac06e803810383c1c7e0723039301ccc0e8a11051eb0a17d80caa8c8e5a7907501ea5a215c0ed487681e160f5591e1c07d102188f3803c9c4c8d08623d4f1a71a27bc0f16bcda0f7b04014236a112811ae1dce0802846d428922e597a66844a0225811300ef20ef603c203c380ef8b3ce03b9a277c7a6a077e57c8ae674175c864578870b3619a6307f9e6f8f4ac0ed00edf02892f4b113be1d821d9cf4aa1f3cf3d21d9e076a5c708d9a97238923343b32365d0d9a87604647019e80cfa0b36032a21a541aec0ed6431a3318834aa19e81b2ef40a7a068f7e43de81e2971c20b361c40a3dfd2466af915c2e0365d0d9a867a033e81a541aecdea60f7af4062466c12a1efc8f4f5c74248cd1b2e86cd433d019f40d2a06c006bb012d5632412d20a2485ca45cf01f8d0f22bbee5b352277c166c06c243f4a19f40f8684015a27a118c7144040943d8a1028884cf3683e243b3c79b41d9a172c864502f70b1f8230b44f8ff387e39ca32ee78799c846106d701c081c1e0e3f039301d15a27c1005172c8caf430c0e51928720dae037201ba00e040705071f81c980e660e6f03a001d1409b2057219e38f2407936af591e51a1cb50e5c86d3036a83a3c1bbe074c17cfa19750b741f8305ffa42c50c8a05ee1ca1a81b908d204120905046d42e4a17210b7408fe02352ee98163c8f2608da8caf5e3e811d15f3e865d46eb21b4c0e5a05c943333c8a8200a1700117c33ce42c82104da22c1005172c8caf42e4a17210cc610b1432a21780163c04e319e72104c22c411b51d1e874a436981b680e5a06ee23eb05fc02780de61b354144d0cf0d472093a049c5ab93c6d209132720a270dd6437621bb90da60dae036d01d100e66074a5f3f04014289a1250209085c606eb24709237886d3031a0104c0dc422be70acd9aa080085ca4210012a40a9a85dc0ba5046d4289a11d17188b4db050f0c2d85e769568186f05bd19ad046d4289a1244092611d20bdc164a44522063179d2f9f82ba01d401d9ef0ee09e0e3821dbc3bc01b398eff90bfa3c3403b0bbd58289a17290c9c09ee19380f0ad173e07820b4e3bee82892f0150f3407a418c1af064784284ee07972ef743cc4c5d90d2a8d2e433d019f41b2e06c2091998cf87ff8160444523924459f237391b9e86e8435aa1ad90da606d506d7019e80cfa0dd603a60365c0d84123377f30400476f810c0085c0ece075f0d38c407c144d77a23bd644f70efb1779418710c3a8c1f03028cb64171eae8a5d54a2db80c862d03287905ca597e8cae82ac0e9800c3008d6446ba114c08aa1fbd72410dce437521b4c0db40731074783a397cec1158319a864408092235d73cc0dae653305fd03b8a14490ce804f07317040042e521258125c079a03d181e90195c85fd0259a1a551a5c867a033e8365c0d84123360ab08571d75a1604773c05fd020021729195cbbb0424b01e680f4607a41d7c2405555f6c5060edc0edf075f01449773e0ece02892c1e00ee28674728f04014374011a9084604611cd9a1050804413c03b8c144d195e867804f70ed490b6c3b7942e002dfc77168dae037601bc00e92074d1ca32cb650cba856272a704014236a32bd0dd0072303a28be457642065d43a521b680ddc04744229811a90b1604230ab339b38657a2e3d0e5a872e472f21b4c0daa0dae06eb01bc41d1e0722039d01d300e8a2f915cc50ceac76c8065d4321bb158200a11b50a268b964318062b9216286545cc62526c147c0bbf02c6011d1091ab0d8421101155cd9c100508da851345cb232bd76343a0746d701b580e46074517c8aecb8765e065d45b7018c0171e90b14396a1cb9177e06d3036a8c3611bac06f103a60114c08aa197d0fc1a11d173668a3e5cd3061874e5046d4657a18600b803b21032ea3a3d0e9486d3036d01c700ddc0adf66b30b9645b7018c02162865445df816282bec32bd196e064305bf8e97c0802846d4289a2e590e4c074517c8acf1d31be865442f6017b815ec057902c9a2e3d117c04230396a1cb9736686d3036a810481bac143c46ef811d1147c120a080085ca47ff81258125c07a303d2017f40966b3584697a2cf90cfc35ba0800851342e5232b9759c8496049701e680f4607a403cf2eb450cf009ee02ac0e8fc0bfa04b35d5f21a551a5c8ccf033d019f41b2e06c22a3d07a545fb82cbd9ac4144d759289ee1d5e8eb0dcd04144d0edc3abb5d61a19e00ab0eb060ffcb98e7343046d4657a1861d59cea09d4b41ff1731ae6860a26bab8433c39988236a32bd0c3005581cd02e8fc75043a96465b8eaa51b5c3aa64229811d174a4375a08da86ec072f39548200a144d0dcc06e8071f81c8c0e8a046a42b98108c7412b99d1cd9a49700a1c0415740d04015ce0aca6508d2042306d70e6cd0dcc0e3f0391810547362ba0942b98c36065d0864602bf2e81916de47ce0802846d4657a186074c48469021181224736684151d388ca651b5c0723186c0197574a43a3e0c303a5205cb238f80e620e8f03a7015cc740e8dae039181d145cf4b99d17cb926c9d2f0cf390dd08dae740f04014289a186008aa04561cd9a109008443a4e4288012350de286d3038e01cb415be1722195eb29946d701c081c1e074303a28136069fc3a404318015f00cba9096171f1f272a3904014236a32bd0c303a2442e08123009143a0746d701ba00e040e0f03a181d1408d48455022b0e6cd09b004240274855790c60057c032eae830747c11b5172c8caf430c0e7fd19be066d1d03a36b80dcc06e803a28637d0caa865445ef018d0284c3a0902352114c0af8047446eb21b4c0e38072d214f040142118464830c30bb85cb21b980e8a2e7a4c6fa11915f96195608028caf5ceb8e798679c84231cd9a105473628630032ea3a3d0e90874943a521b4c0daa0dae036d01c840dca0e3f0377011910ae6e66a195e8dce46e7a1ba10da606d506d7038f81d1e072216cc215cc0cba85c503180afe8236a2e5908a60455022b011d11bac86ec437721b4c1b5c06da037101c440e420744071f81d2865ba857317a2a2efc53b411b5195eb9b7023a237590ddc86d3036d01cb40e944e6616de045305c7a541823541005667210d60802846d4289a32bd08240415173d236b80dd806f003a48b66165328474432ea17159c8c2fddb3541dc517ee398f62730b96431908f6457fc11b508d2e52a73248f9e03e883e590fa88bf77321111a1cc7b66a8597b3a989b50771962787fe962687fc996910b183a8391c8200a11b572f6398305c7a170072ca11d208da872e472f21b541b5c0ddf03740e569ca44100508da841302348114c08e885c005c7a1cb50e5c86d3036a81b480e48074c0204a1094084405905cac8427915ec43da72b48dde46efa1bc10da606d506d701b481b9e07231cab846a8229b4fb8289a1411caac11800b16cf2a0a0a427a24022e3e08da85134657a32dc16dc329942e0011d10a0ccf0608bc12010afd191a08d5333271bb06ec072f01d2599e42e59195e8618071f81c981cde0745032aa2ef817fe85d402f7016490b26857245bf818c00af247de08da865443a221d150da60dae06eb03a3c1cbc0474599e2172516de1faa3248b12e0ea0076a4fdd366a8200a11b50da40dd65c570ebe0236232b971763901427c013e40f9c07d0046f0237c0f90b905433d01ae47212867e0361815b5a74414491ffe069006a71214828923ffc1a3e06a524290edf03b521db9c7ecd1e5bc5415b42f6034e309918e3140b94b36b436021b090cf4067d034981ae41a5c04b4425aae1c8095485d2453f029782a6c1729195cb47017d60c0c9816c3c790b2a1e3a70d2172a666434e309918e314195cb36b59530e2800d8086c143612be2c0cf40cf7033e81a4c0d8c0d97034901b141a5c04b4425aae1c86ea486580320ae4d9a3c914b8236a1bb00df40dff070f81ca01cbc073e1be50474876f8e28d5aa2843103f181f21a59cc1e0664e336b595301b010d8286c2433d033dc0cfa0693035c81b181b2e0692035681b141a5cddb61d9ce27a0a26850c6889060a1a38061d82b601da90b948cae5c40a18040c04060302e601734240cb864036021b050d8484b5425a219e819ee067d034981ab80d5a38855bca04008200212a90840083e0ad3304a025aa12d10b94b87219860e1e00ba4b49a0d73040042e5217680bb8093f0963b29c8200217290bd00bd6025485e602e4c054d4208080f833ca5e6125fe867a02f411f882e521a551a5c867a033e81ae40d8412060ba5051345cb218d00a0210b142f02f3182a48de601dbe076e07670144d709c86780ee3040042892144d0b948fff030c013546f728ad7056f0907469c60ebe03b8acdad654c3796036021b050d8486c3433d033dc0cfa067e034981a640d3a06b906bf0365c0d3806ad035e8367c0d060d2e06a70df240ec085a0459fa27b80ae805811bfcae02d1b5c07001c0781d91135c92b15a2f012e86b0a096e02e922ebc6b7a080f420e01075adf4131825a4b4705ac2b7038200a2e590dac06e8038981c541c5e07331a6d264ed11ae88d656a90df900812842902aaa179029e410054d2037de46d701b580dc806e8038981c541c5e07331a6d264ed11ae88d656a90df90081284584214818cd26741005172c8408020c815550be4152208d8846d437601be81bfe0e1f0394039780e7c04744241811c90b6437ca03b22d9fd0b7805bd05c7a4c0937e49d88289c144d692a34f003b321d91096a84b45a380de6c0a1804f41b4b01d8d0eca8501086332fc9bd2ad3c41e1e056c1a718cdad0d8086c2433d019f40d720d2e1bd52b5446f4ebf6a2a08144e5aa207b4425aada5825a415b060f007715a8e0cb911b5c34c8475f01d815aa2336b5a4a8d1c096941938220ade566c1c32ba0edcde462212881e0208055e876f8144d1d7c373e4293040290ad8de1a0c3a903506070182117f452e06cf20ece19b5aca980d8086c14361219e819ee067d034981ae40d8c0d97034901ab40d8a0d2e1bb68ddbd6650a2290ec10ed65b3987608200232b90b320b3716a88d25468e004b4425aada586ea4865803040dd6d080404a90250a190572ac1001195c880f425521040103c34d4055fa32fc32841001195c9ceb065b2dd20101e84aa449f831dc18bc1942080085ca465721008107c04200250a2b59176e06690ca1056c07670907469c6336b595301b010d8286c2433d033dc0cfa0693034c81a740d720d7e06cb81b400d3806bd06970dc6d0da486d306e70dc7d0b320b37076badbf476b4144d0ec0b69f5b4a37149b68215d06dfa0ed742cc8da500ec0896f02002144d0ecc84f31827a4b490c1434705b81a18440a84063d05eba12a412bc34e5101f040042e521749093a1448420e84aa8236a144d195e8fff02c0816795aa2349503b32d1c0096884b543b2214300ec692d204a7024d86d2c07654279014040a5291e3038721c410da606da06eb01c181d1e07301b6b0197516fe064805c7a13b116dec29208da8b6e063702e3d09cc85c0235d0ed6459b81658665087604289a32bd0ecc9a0202798c13d40c608d65114828fc0a440dce46e7a1ba10da606d506d7037580e0c0e3e039201c100e24072203a6039780ae436ab432f0197516fe06480b231ceb0236a32b9195e8cb64667819755dbc85bc02e0011d108eabaa20ecc9a02027988d68289a1d99340404f31114b3168279876682002b5782e5410010a2485ca430a8d1782562b6831a398203d081a040e0a24212a00ba485dd464f0424ca28c16080b7a058316812e4d820024ac50c2a345e1a398d1bc407c19e519fc867a067f81b000d78d3a20a268526080523a3d0e92874a4369836b80db4c4ee0a26b63f433881498201486780747a1d250e9486d306d701b681b9c06d60377015b01dbe0ebe03b7044141d9c076903b1014496c98b64d56bd81dc56c801d8268521daa6c86a229195d0c3640a24877143b2a3b5913bccca20ec087714289213c5a7acd3b108ca0edf02b601da40ec4353a43b7044146a7c0ebe1b0383b380ed48ade183c0d1ec2b64336b436021b090cf4067d035c8365c1a5c361a025a212d568e012b103b1a4b480ec8b49118dbad1b0329c1449195c8caf42768145409e004ee03b8a1d990ecab2fc573835dd8345a1a355e58067a067f81b001b3c547610ae0ece1a3d856c86a8c05124657232bd0ed48ade183c0ca9866d686c04360a1b090d86867a067b819f40cfc068b034c81a740d720d7e06cb81a700d5a06bd06cf81a0c1a5c0d4e1aeaa145409e004ee03b8a1d990ecab2fc46d701bb00e923294463b032380c8834521daf04004289a17296ac2b58502e922ebc181c35bd0407a1070083a04b2449f012740eca876344b7014046b7c0764496909a418fc41854264c100108d885124289a32b9195e8618020581034081c346f42eea16c0197e0624065b273ac69b48ccf06d701bb01cbc0e7603a481d34171e865d42de0d6490a440cce460f212e825a4896e02848bbe937d28441063b011c95c7405b21dad046c4236a14494d20321a023a21d9109061c514284811c913ee08ef0a3d040043088d5cc0864840a020581034289084a804b781d9920388dae1aba01d8d25a426906885060a097b04004200a32b9106e041e1a39a12a417ae8c760334865a032862e3a065b210251dacb494095e07658289ac1810ee28a3f02910ccc46726065343292cda80eca8ed64312031d80ecc9a02022b023591b9c8dcf436981b540e0c0704027621399129c6e860a26852404f7013d40ee2b3e00ecb093f025504b3876703af8678033df0a25051242e5244146a36885703b703b381d7c352303b52cf69146e123357d50365d0cf406950354012d533780a9e42a721771a6c414495af6b51c036b21dc51b5c04f0696d32eb0a2705135a86a13b40a4809ee0279813d40f860512476703af80ee28765433a243b87670d4100edc076a58290d1540ee28ed649cbb4b2828921db869fe8a37075f33da875f33cf8289a11780a1a13a6087a051342dc8141024141b350cfabeba674e13ec1a580cac59984c14c289cc1e16a8ccb8d15bc2d6c5aa50ebe03b703b381dbed39e2962172a0a24b4980ec1040b097b347d32870679433e233f92f30867a033e833fc0d805eca6192144e0e6607455b3305ca42e92c4bd17ac47e60b948bce02f50b35030e41005172c8646064702eb90bc8055342128548870f83978216885c84236a144d195eb292486a2337c9f74363d0d948d96433d019f819fe06790697b30196cc015b069643b5a0ad8c1e20a248674663b0d0f4345251ac0cf40cff06cb0194d28c8514608d885ca42342233d089c045a023921a2d0cf40d8f08d6019490ba48bce2275067a0360336b84ef8144909aace0268cc41120a248608027f1bfc8289a15b0664e348b5998950598e985138289ad21c0f1484f20f1305134279813d43da41ae51aec867a033e8343c0d2a068c6661064565a30d762563055802b63291836021b090cf4067d035c834b8958c10010838041e15ad2fac5fbb040042070102c55fc1729096a84b445dbb04e83c72ce4c3ca41b010d84867a033e819e40d720d2e16a892b182e5232b90c1406080607025b8196c85d2425413ac96cc236b80dacb9f20cbaaf2967b10edf68530b9646470baa50ca8865542f707df90b2484d8431a05728212840986470cf25754c11b50a2686ec070f81ca008e8b43702868117828568644374d051342808b06d0a52a7480e12870e90a1a051019ef2bcb81b9cad3b43698741828921729195cb3a94300818081d6e078202e60173409aa33fd1a0ba4c8d0cf2867a0360015b461b41449680e8a37090321b010d84867a033e819e40d260d2e0355015b42362b350184684008200215b4186c86c04361219e80cfa0679069701aa97d14144967e08a2e051b815b4186c86c04361219e80cfa12cc469701aa8cde448190d8086c2433d019f40cf20d2e035504c8c0a24856d054f2cf850a2a0a5f259919bc221323cf0a2533db6799046d446b29a419b4c28dc0adacf5e658814a60cbc32da2f6033bf02a7214f830d48acf19df8cd3d8514cf019e64144d13dc11aa0a2484d5677115660813065444ab2fca85cb22dfc0c860b1f432aa17b8c6fc114c24145ec00b9493235845033f92f308cff0308929682e52cea124668d974366a19e80cfa06a8033e035d80ada054e5843176a8843043e0858c1d419c4c15b583fcce8c0b948cfe48c2929782e5219e519fc867a067f81b001b1e06bc03292194d288605d822b7040042e521270093a40a60ad814b8660105060905338842ac010c59c1c14490a3a113e492eb36b82b7313999bf2cd3067083efe095212d2666a3f3e0ad8329166fd33740a25051259ba015b060f02cb4436021b090cf4067d034581a201a5cccc20a3a123346cba1b350cf4067d068781a540cf8c8f60ad8b2d20ad8aeee091211d2113c11a119af817290ca68c4f031301749292c466e0d728d76433d019f41a1e068c23332f5408e9056e62c504004236220fc08b404b44239249bc34ac15b4c92c15390acc053e30d504004236214490a3a123346cba1b351b3c867a033e833fc1a1e067c0346811a1666e233e08da8caf42d214548204a405c36e42278089c45b20ada053d0bd8054e82b695b28ea68653889f323d8236a32bd0dd80e5e0824216b816bc2e3a474ccc760b948cae46c7a1b250cf4067d035c8365c0d8430630c3933004364a19f40d8430da0c3b076a526607658657a235924228dce437422dfc0da60dae032ea3759734417290cf28cfe433d033fc0d2a06c0035e04bc825ac44f8166ec8f60d14c8f60ca6862606279cdd830092e685cb21ccc0e8a193b56a901918257a195a0d16868c4346a19e80cfa0cff0360035d81b3c12a92af509ee64e3079445ab8fce85cb232bd0c64063024b10e2f5add0ade16b60caa965800dae0717b2b88657a19590caa86302441046d4657a2dfc0b80065d423a218c0a4dc14e42bec1b490dac86d94ccaa1b4c1b5c06da03a201d240e68be7a0cbab2c40eeb8bae8289a32bd19dc06750cbb06d648e8236b80dd80749172210b48289a13d577fc1005172c8aae42ab214d814dc2da0175d068b4a10219e8a0bcb5ed15bc06d646d701bb01cbc0749181990b4865721ab91abc867a067b81b000d98c1560a2484f105fbac3d8218817f423604c2a195e8e5e03a493998304016c42aec650c32d0bbfe5e8c43520a248671033a028b80a340a37028e0147424668d97436621b350d9c867a067b819f40cfc0d0f034a834dc0d4006c0034f035781afe067c069f835d81a6c076a43b4326a824a84b956c7c1cb51cbc86d306d7037580dd0c3660a26876c191f229380a48075107678100108d8b253422302238111e0448022481dd00ef4078303c30100c080814a345abae4282002c928289084b442068203d083831e718c712d282002c904096a841d0407a102c6422096f04bb92d284af0c64825604b4a0ea2c8ee5aa2323a09690ecf64733198096b31de442b8c78c1d7c051356a881d81092a0b57075f810011dbc07701906812c9083a080f42060102c0ed2051343b109a406422096f03b2225dc0ec6947103b3226dd8d3c11b50a268baf060701775157e862402d80c62c858c172909500615081185d2820022578081a080f420e0107863ce320307df01e99827c1da40a2685ca43b221d884d20318e03b1ac69863ee31a90ba52ef80ecd05e6030882b5917ae85bc063b0735d33382e350c6fa1b4c11ac88d746d70375832fac35a0996898f4834a12744b74144d63be2e4616a8b1d398eb85138289a12d1096ab19218e80c74563ac89ee26b7051357230c6600f2884f40f150ebf639d0513424ab1cd98e58b91863301d8208ca0b5703b803b780800846c58de22238111e0448022481dd00ef4040302022e42895801da40ec8876343b1010010a2685ca43b8ac6985af6269018d5017490952080f43b3212798d3c144d127c076658c98765836921b590db286d306d701b680e880749039a0b5483286865657cb8be6d86b41001119e8468441f8207c407c140577c417290c14049d098a8c3682e521828093a5e221b5c06ec037d037fc1cbc073e023a2c3245c7c10010a2485ca58ba228dc0a38123346cba19e80d2a06a818bb053c189cc10015ddc172a62e4076162730400428921729195c8a56052b8153109aa06a8435525c990cf4067d06cb81b082f3418760800851242e52c54914ac0a5707c702a790d50867a06cb848cc09aa0cae48ff25e68b93410010b94b139424b024b80f34051258a2a147024668d97433d01a54259c1449195c84d50259a1a551a5c867a033e8365c0d84c1561b9c06ee61b31105626d05b103150661875f313382e5214f8c6b4c4c11d9c30782647312b61bd040042e5219e40d72c2e20a2486720339819d0146e051d188b03b38080085ca4657232d960f00d974366a19e80cfa06a806bb02a796172153a0800846c42e523ffc172e0c0e052f02a790d5086a94355235591aae867a067b819f40cfc0cff033c81a4c1abe06b3035c81b181b2e0684034301ab40d6206b8036101a240d301233461b22378499804b4425aa480825600c7e025521274176e30a9441f8108010ec0ace046782c3c157e889f02b882bb82dac172960fc86a84a5a86aa86072bb582d4b05185b7018c02c0411b50a2686ec037d037fc1c3e07280396039780e7c30c45864011d1143c568608da85134239814116154144d195eaf3b45c7a32dc143e2f7116ef0c1f0309b0a3838e82b7d6cc4297c0ba48541101f05134657232bd0c0a0608065b2333c2856af3b432ea28f80b8a0630199d046c460704095214a88f610ed046208e9305e32d3040042e52c2286106867a034a81b000c38914b0308817490d7486bc467b833fc0d280cfe099182a790a9c8a7e0407a12a8082012ce61101323610d1e0c430317b8820022a792eaa153a0b9486ae035c8c1602e94c12183b410010b948a9e42a72297814bec1862f70860860e705ca581f0bea82e9432b90cf8a00c4bcc219f40c2061ae0b948cae435421aa92e4c867a033e81ae41b2e06c2030ea303982d429f982fc9a41684c14f8814c144d16fe0a1f0321867082e9218408f2418440a7c15a6609e1d4a0c3a979a0c3904f40ecd30500a272efd11af09ee5b1b269056b505ca4c7c217a00bd4505a0d2a95b01a5d05ca582101875236286c242ee11c982e5217640bb41188153d05ca581d22f3c0bd043120b94861c4b9301b090a9c867d05eb10f4972205c8830ea18715fa6060903351391823621729195cb017423881d706044061d430e2bf4c0c125ce60b9486c04361219e80cfa06ae035c834b80ba484b442f42f5d82e5232b91d7c2fde430f030f8187e0620032c8bf8c5fca04b4425aa12700800846c4289218280c3a86c04360a1b090cf40cf7033e819e40d160699035981a180d380688035501ad80d9211090407a847812de083f0210016200a9caeec489f01199166c0450423c027f825f434b90cfa489a0a248937027e012d553be1372244e85ca43602bee0880c144d5fac07c6427907bc8289a13d009ec1ed20b948cae430ea18710c1205e8030812608f93a2f780c68509a08d8851242e5232b90ba4861002f4012d10d2a8d2e433d019f41b2e06a6065b213e009f2147a080086c04361219e80cfa06790697012d1096a84a925170d2e0901110986078127486cc10010d7286bc433d033fc0d2a06a8067f012d10a9c99bc258f065557cd8656832aabe5c32b42e59195e86430322ad4285cb232bd0c64063005d72190832ec2e590e660745032aa19590c8a40f20d8086c2433d019f40d720d2e4999046c428921ae51aec867a033e81a940d18113e23b312a9449b81ae51aec867a033e834dc0d80069a0a68a185461bc1410294c1a310cfa0d765a81046c428921ae50d748d76433d033dc0cfa06a5036001a780d18069a028f230dd23ae11ca0800846c4437021bc2b5411b50a268caf4283012048fbc144d195e8b6f02e4a1cb50e5c86d3036a83a3c0e98065d4283018c03f0642c627e032be08da8caf423a211610ddc86da03a5019750c600b6e0afb2f330a270744474721b4c0db406d206eb01ba8cdc4b9e1143c50ae0e040705026c84e38289a140d79441a2d5dce867a5c8f06133e550b964657a818c44521bdd032ea23590c620dce46e7a1ba90da606d5036d01c040e080e8e026c819593e4e138f09c7046d4657abc2008e89c4146d701d245836865d4333016e0e6e432bd1bac86ee436981b680e88074a125a0654856f2d8d846ba6d9c236c11b52aae045308e9103548d114818289a1430559c0529446b243c870fcb6611b5c06e803a2ad9b824b024b825943ffc0a9a854e42970b3e82deaee082e521a2d0d18867a033e81b001aec55f20c20063e37d304014236a144d172c8caf42308818c445212115745023590cba8dce46e7a1ba10da606d506d701b481b7e06f1038081c181c7c0724039a8387c1cbc2e785746215c8171e84730286816450b2086630332819980a52864906470213c175cab6e4204a1111153e055002660179509d284a409b10c8e31bf046c4289218710d8086c2433d019f40d1606b6174d231d84484850a03a804728200a2e59374c84ec42290ba340ae4059242fa010a8175c8409431b12449741ae638289a47ed73c432bd445219241625a19750dd08b6e318b046d45b702e3d0b800474422989a010c0c1ba01c5eb67e1c7e07235ce3046d4657a1bb01cbc0749023a248545c7c15cc57fcb9015af6863305ff01b490cac86d30e890422091b046d4908a42d10b8005ba08e9040147ff815d008ac2d9845b7031b80b3c85804667213990a92041a02b00a7682e5232b95c9a1038030ea32d90bb023a51b2f06c04361219e80cfa145103648650836010328289228dd6c0411b55ac232be0a248a375c530b9656bda1b65328686da032312df8200a11b532d0193b4ca1ae318200a11b531be999c06d70235911ae86ec02298115408e8845d0813051242e5219c80ce60674028d048cd5b008f0f46cba1b310d9a8465033d033dc0cfa0691034a81a800d5006b0036001b100d2806b406bf835d85bb005d242f30b8085c0685740316094c9319a8c7616c718f596fb877d82e52215c09688bd602f501538161c0ef7477f2b5ed5b1c650e08da85134bbf03bdd0c220c36430501dd55bb614484841012851dde8776426d0143009ac269016ee83bf931e68c760c9da6e991b5c045e21e72d8e02309bcd82e522f580bd4633a0b948b9705d78b7300efa85ca42998303815dc8c3645db81854a32cb6c45b7809b7077721158319a88d746e721ba90da606da0777a1cc41d1c125c4eee126a8289a24d8127c049d077721dd508ac063402808235d2476139a0a2685ca442b812d5126c05dc049f01274153c0eee43baa3bdd08ac063402808b5ed243a139a0a8c10265af608d7446b2114d5a54235d08a655ce5aa4195a08da8caf4376039780e9210b442e422db816deb57e5af6b636191c3bbe08da9320098a0b5b911ae88d646d701bb01cbc10b442e4223f8091411d20a24851d0919a365d2322528e5ae0100608da87164717a1b4c1b5c0dd6072f042d10b9085b923e90433021a0409839981d156ad411b5195e87314399a1b4c1b5c072d037601d24216885c842dc816e0216a11d2093c093e0407a12a42e942e595aa4193b432b21559155c85f202f20bae895f8b968200210b010bc203e3c1886082f710400435e24b2d19fe042c042f12cd85cb232bd0c8c064405d72317c32ec1db80ec24aa60bf81f7a0bf81dc60bfa3dfa195e9cdc45bba32dc0cc6b45e08da85134ab0843511b5c06d6037201ba00e8608d7446b255cc5a0e84014236a32bd3920ad15445f04ea808bc048a022c21721082c072e436a81c245a2c8cb7033207c9c326c5518507411b5195e847446eb2375d0da606d503968395c0b908b1e033685c495ad04ae9682414a526ce50860adc1daa5a021dc6274c11b609502f5e0a24867415ff215d059e02cf843cd01f2159e21f2a0ec2051256252b3cc09aab3920faa8b2f1f5f0b2f5895046d4c920b12d1b9c86e84369836b81bac071d072f04351598c11d208da93971669811d11bac86ec4369836b81b9c06d6046bab12c08aa101c07bf22cbc3e0443d43614144d0906155746d701c280e3a0e5e086a2b1484e9089f7051f0b30d0b80568e0c22053e15ad051356268b13c5950942b428081414199e1ce142d80b2dc596a3dba165e07b85658818750c38860839d70cae436021b050cf40cf706cb8367c196c860845c5046c4289232b958fa8b2f07ab21d641dfc060a030ea1b010d8286c2433d033dc0cfa068b034c8365c0d3806ad0239210e8097c897e44b7a185459060a0e43dc2197816dc04a0065b22e3d0a1205bc3aa90400560da16c0157e841002a591098200211b10b948ef7075781ea90fc0860a030ea1b010d82867a067b81a2c0d320d97034e0353c0d5a0472421d012f912fc896f562fab06d0b600abf42080177029ac1449195c8a0e47b72197816dc04a0065b22e3d23520509031e016f0df4c16d8171e85c026d507e545978fdf83f1a2cbc3f7440c4200c144958301397026a8b0f41d9c2c4143c1062903f1cb0a058520ef7121d8f6e820021729195c8a56052b83e381f6c07d542a625c990d5086aa46ab219e80cfa067e06cb81b080d944f864fc214a61d7c629208da8456046ba37390dd086d306d7037580e3a10d4423a2b06d0b6c7e3e0a269ce142819c51828921729195c85d0030f030f80eb8078503f2a327d1b1e86ca433d019f80cf20d2f06ab013c008008512426a866f0264604b44407a10802a7410010b948cae475f0af810ba005d1030f030f8187e075c03f2a3f5941da0c9f46c7a1b210d94867a067b819f80cf206b106ab014b815dc854c454f210780818203e080085ca49cb8af5d092c092e03cd01e8c41de4fda0a2484d5020021729195cab9315da08f0857788a56052b83ed80faa8fae47d7a1531272c06a846ab218750cf4067e06cb81b280ca68652465f140495dd23ce8c7b98f98c5203efd0fc613960e809d4583041cdd82002100508da85ca55ca21b4c1b9c08d7446b21134117c04610230011d10dd88dae036b0102508a82b9a452b014b40faa8fae43db21668e9bcae5d1efc859a1eff18a407b721f8d21dcae1c236c11b50eac0f8e03e701f2141d407c955baaae1011ac8dce4369837580de22b6e08e904014236a22f808c0047446eb21bb10da60dae06e701b5811ae8409422681150e8448f390a7a14b80297019490c7a181d2231040145cb222f80b8008d64de6a37390da60714071f01c900e82057202c8217c856ba884f151f05134246a42613b3415241d7c0edf159a843511b5c06d6037301ba00e2a0e2f046ba2359567e101c0ecd23b91daf04014236a11542aae0409423a210a41bac8554436982bdca4ec10050810041909ab015510a9088be0230865f528924d0e15ae0ade13eb0235d11ac844d022c8acb108c21d9a08da85124289a2e59195ea95654e2a12e854722aca0a8b8ab3855c6845408828ab910da606e2038181c380e5a052942448287c08e88dd7437621bb90daa0dae036d0395c0e04073303a509f840cba8b8f432f0198c0b6010ee449b01288175c85e6157d8abe509e01f1a0a2486740ee307c643e181ef80f7a040042e52abb9125c079e43cea16589fb43dfd55ca949c1573063e10ca48c4f08cc10fc82cb07c08add0cae8df0046d8200a11b50a268caf554ca122408ba1c3a4e28a14a50cca070e470f21b4c0daa06d2036f01b8c0812951b020c04c58236a144d08bc050c231f051344fb828f80a02050508828100108da851242e52534853ce2a3f154ea117808e88dd646eba1b4c0daa2a76472b816f00b888ccf03b8a19d055482a9f452b814b41f5e8fae43db218a40b2c065348fe058683f4a48191eeca3ab0314918b876b28e994314aa650f8c8512433a2a8e8200a11b508e88dd646eba1b4c0daa06e20372811610810119208da8b964657a120c0914045d02440a9d90da60dee037f01cc41d1e074e032ea333c54228c1f030b02eb9175e2a7707d729dc83df2a74872701cb53afc333c54d88eb703aca1d55475c15b20d2e94748236232b954a60b8f4e70a1cb51b5c06d3037c01bf80e9c2a11460f818710d8086c1433d033dc0d160d9706cf81f0c08e48cb642d9aa408657216c04e3a8e4e4369837b80dfc074e1508a307c0c3886c04360a19e819ee0d9706cf81f0c196c862623ab051243e9a1f290f92867402cb1d088200a11b50a268caf42ba0115808aa2a0d42450122408bc045d024409d212aae93860204a27dc0a0a0dae036a21b650cba8dff074f81b540db40ccf06f781cd029a4110514f381ef4172caa11460f81858175c8baf53bd0b964269219c10be612ba0802846d4289a2e59195e847446eb2375d0dd886ee436981b541b5c06da038701cb41bfc0e57036b01ccc2038074a0204aa71c0a5293b244fb81414183e14d2032ea333c0c2c0bae45d78a79c220a07bd53bd040042e521258125c092f079725121136e93b30d2d07be03e3214490b948674030e21b010d84867a033e81ae41b2e06b6036481f0c0ba48cae47ff853b9196c859e431e89f883284144d536632be08da85134657aa6c5528c2748023a237591bae86ee436981b540db4070e03968395c0e940529450f89f849ccc11b5172c8caf430c0a6310914048902440a65952940b8f4396a1cb90da606d5036901be40dfc073c038484ea80970099e4507213450be20cb7185d051345cb232bd0c3005294e1d21c39196e06d3037c94c18200a11b50a268b964657a186008e88dd646eba1bb10dda86ee436981b541b5c06d8036d01b880de807030387039380e5a06e00372837f80e1a0e57039e81c081bec074a025c0a5700a52850c050f89f8408c8865d45c7a1020084c1cc04331843b9185c85d3094b05134657a28f84e3a240649148b8f82892144d2218076803b08a0e1147c2932076701dc50ce8076e50ef283e538ea4ea9202e393a195e8456149f2555d526a8dae033301c28507411b508e88dd646eba1b4c0daa070803968395d430411b5091418c52aaf046d4289a14040a0a28d6422a8a434524e04744aaba36b8e70c1005172c8dd6437621bb50da60dae036c01b740de80df7038b01c840e720e7e036b038fc1bec040942b9812e4085226c202aaa15f5177c18e20802846d4657a171415ee28f0023a237591bae86ec437721b4c0daa0dae036d01c580e7a0742074f01b582038074a0204a1975085228db02aaa19c121e2193208028b96422f011742aae840946d701b490da8873e074f850ad0da606d5038b01d0851b606704326217c821e21556172c86180617a43c40be015560802846d45cb218605172a71d47272393d0e508729436981b541b5c06d806eb01be40e280e2e0372036f80dfa0e77023a212e408b0951b022e810600832a2820802846d45cb218605138848a022e87385171e8dae0396a1cb90dac0715071781b4c0daa0409437c81bf00e740416020c01064097204c34306a174c0bbc9c2e0802846d45cb232bd0c3004744e08a37591bae86ec4376a1b4c0daa0dae036c01b881bee072d039c81b941bde0e0e0381037d808b08b8f426c012e408100416020c019b408c884c34275218350ba612b608da8caf542d811d11bac8dd7437621b4c0daa0dae0384039380e5a0e57143009c74171e85c4465b8283920241d9a30d8938e2b570caf422b02839196e0b6e24a9046d42450a1492aae845606d701c281cbc1398141d0513476b28ea0508c93aa428181b490dac86d306d7039384e3a7386507c0b8f439721b540e120a0e432f05349350432bd0ccc271d450721ca90db41c2e08da85134657a545c502e052948f181c391c3c8e1f436981b541b5c06d206eb01be40e0206de037181bd40e7404744dcd812e438749c5153a404ea809b2065e033181db81d9c9f5e08da8caf4244811d11bac8dd7437621bb50ddc86d3036a836b80db006da036e81b880de80703072701cb40e72070d072b837d80e9404b913f082e3d0b6026a903b703b384fc08b6e022b0197523e60ccf03b8a14490ce827e9537e2144909fc09ff1e9d26fc4304018750d828cf706cf81985189c1ed232d432be195e8b774331832dc0cbc076e0288a4048139c14d24d55046d46e72373d0dd086e9436981b541b5c06d80369036fc1bac06f106f701be40dfc0701038301c501c7c0724039881cf00e820e8f03a7036d80dbc06fc038201c240e440e4f039a839fc1c3e0e5e038c011d14f5a07614ecb04014289a32bd117c05c005c7a9dc14e908b6e09d2819753250a78549b98102508aa053813c98573510fc850104bf89e504f22a78737870648374d10f102a2055585cb232bd175c95cd4251825fc098205e542a80164d095c066c133f040145cb212e4088884080ceca1514087c0c8f032401641175c84d902bc815e80af0055542f00177809ca04c3141d05134657a15c8379aa71d05bba16410a528cb702a201434325c15cc4e7c274b4ebd0a1e0ad0814a54e3a2e3e0a26876813ac814a50a1a1d9a0a268a3e138e82e3d39c285c102818136026e2076e028929cc10ee289de0f69076813a423b393a3470e916dc71460a2689f7051f01db80a24a730451b89c703b8c14490a268caf426a044310ec68a1e0ad084dcc2856852945c7a32dc4e549c760a26a6bc44fb828f81d9c27260ee304014289a102508aa9c560a248513433a09c704e3a1ce1432f014140a069a8a32ae32be195ea6f3137b0197539c28ccf02d8270a829c02bfd4e1c063842808138010fc20da172c85d305df015202aac2e594df88608030ea1b010d82867a067b8367c0cc286240a28a2bfd0bcc85a6195c8cb646cba56a90cf406c02b570caf43320199857f41005172c8caf422b0115409b00409422e89b48141c8cb7032f019900ccc137105c7a15f50b7815a1053782eb90bcc26d74289232b92b540cb642848f5e8657256a8196c949c0e759be98200a144d0c3005050a15a500d39c285c102210213c109c0af702aaa13a421e2064c34430618029c029bc087c060d025304c38236a144d38748529432f01434091813a503de814490ee2a3a8033a0172939ba8b970c362527134a49a9c3b8c76c526a610fa0a248674134da4d4c08a823a8076b27375299891980e862303c900410f808b09db10271a8ea0094a8baf39bb0ed7476b21658297070f208da85124239811d4496686720339819d0145c051a051b814700a3a056c0ea7299f03b8c11b508fc0481047fa5579266a94b84a7e25801315098d84ce2267213382981c3f2c981c79bc981c3eac11b108da85ca45cb232b94c0e0f6e43e403abc196c8d974366a36790cf4067d067f81a540d40067c069f835d80d1a04725327a18904c2608d742288114c08fc0fbf4f330315d320c11b50b948b96531f81f814452237612cf2113408a2047e04df27998127c0bae42f305d28200216f822a0a6380407a207c081812d6116e04404b4f04004203020380f0a103b47772365d0d9a867a033e81a801aec988608a408d746e721ba14c2686d306d703a3c0e3a980608da85ca45cb2513528f4862405db817490bcc0bae53098235d08a2047e3ccd0dce46e7a1ba10dd486d3036a836b80db40e8f03a6039781d1c97f64b7625f4046ba1ba11b5c071d479105134657a14080c629626172c8caf4f9381951175ca5020843081602936197608da8b9642268114408a408fe0229811f83ccc0bae42f303b38195c8caf52e4032d91b2e86cd433d019f40d400d3f06bb097554b9a86240858a7c9d1b5c19c3465b9c0d82e523cb80f6c07b847b7a802c0ba4853029eb040042e5226f909ba849628e305ca465721878187e062007bba3f593ff204dd4351a33fc0d64052e15dd046d45cb232bd4452237612cf2114408a408fe0229811f83ccc207505d7219143e4e9c704331032dc4002804208d88cae465b21b311b3c8cf7067f834780d1a573a0a268caf446ba37391b9e86e8437521b4c0daa0dae036d01b481bbe074c038e839781d1c13dc0294a96210b741f960cbb04014657a2e3d33868cdf0fc188b5431e2804208d885ca465723ffc0c0206020301819681d6e078203f1a30d90d8086c1433d033dc0d1606ae034201a840d5a06b80239295040fdca22912af214b80fd285b5022982dbc157c84384aaf055e42aea10e00b60255742290953c7bb4235d1b9e86e8436a836b81bbe0e5e09ee04828200211b5172c844d0228811f83ccc207505d727c9d0c4809be440f024dc43b416f80a7a15a208da85134657a1cc50e64a063036981b541b9c070e03968395c32dc235e0f040eee4a3d2502081dc2b784a368731439921ccd0e6886d3036a836b80db40dce0387039380e5a0e57037601b6411ae997911ad0513527a237391b9e86e84374a1ba932d086d3036a836b80db006da072b03a3c1bbe0712070f839780e300e8e1281014a54988845149f9046d4289a32bd0902050609100b8f8236a32bd11fc047e05c7a670d0cda2067343d046d45cb2235d11ac8451047f0114c08fc1e6605d7217f849c486d3038881c580e88053c0eea86558200a32bd0da40dd6072b065f408128428021489350171e85c4466f019b4efdc1cb91cbc86d506d701c481c5e053c0aab1c843f69040042e525214264605d2425a212d50952520e0802851345cb232bd147c066e032ea775c175c9f2742f9017f80c60066302aaa7760241418c432ec11b50a2485134657a8f1913ee0a3e023f012040a0405040283023fc39d408d746e72373d0dd086e9437521b4c0daa0dae036c01b681b7e06fe038c838f81cac0731074781d381c6e0722073f81c741cbc0718074701975199e240842a48921509a81d8e1ffe2481456b872103b6c32bd1ffe2468122b21f3148f28b8f43369968828923ffc0f340f8e03e621f380fa687b549ee027780ae607ca520b052e00f92862902cb06538289232bd1ffe07f943d6a3ddd27b80b8f42b983f7d0cda19680305090580ffc8fd644ef01658a6d432bd487493dc05c7a15cc0cda0cde1203065a00ed0241603b081db84750243e428923c3d1dfc877543bb23bb92b64129404ef14ae83b8a1d9547a0144a2b64752e1ffe0fef03c081e840fb40f5743dd214491ffe0aaf0ad90904c1fec89de0ea5a906d0b02241d02cf232b90c14061d436021b050cf40cf706cb8367c37f832da0d6a95b00d6d0fff02b981fb50b2c07e842bf22bf914de18e2172c86180cb421908175c908605ff019590bc8056402b80aae9202a4f70ea745664200c14491ffe057311e883fbc0ff20eb603c081e840f9807da03f6a3d5d0f7487e2426a015b8172c8fff11f3a2cbc0b2a0ff643f422bf90c640bae4321019550b8443c61ffe23d807fb22e590b84053d11eda2bf90c640bae48788190832ac3ffc2a001fa2177e195a0a2485ca44ef061b1172e18ac43049cdd91e41c848a5c02778ea5c1e780fc087ca07ef83bf8c52454945cb418600ab02b7e3f70a07d11d208ee8ea748ef80fe287e042cd0fcf91dd83f390b2a3f5e165e4d4a47708ea20b2c3b5a08a60b6f046ba37390dd086d306d7039581cbc1a1e3387075e43ac216583acc1ff10fdc85960fd30ed643b8a165876bc43e83284144d1ffe05811031888a445a68460023088dc446ec0529450781f09195ea37b42288235d1b9e86e8436a836b81bbe0722072f08dfd470c85ba05b7819750cdc8da60802848245c7a20bc163c058b02bf23698657a8bbd45aa066e0cbb0caf5058087cd0cba85ba443d0e1f5057236b808a206e811af071c438ea1b4c1b5c06d206eb01ba032fa235e0a2685ca49e822b7815ae2354450f882c1466a910c03b4010280b9c0b9f075b81e080b9805cd090321ec523444b32195e8618032ea87cd0b740451046ba37391b9e86e84374a1b4c0daa0dae036c01c041bbe073a073f81d301cbc0718026c81209171e8877090d8163842020c1e031c8cce8236a144d172c8caf4667832dc143e20b048860102808a208d746e72373d0dd086d3036a836b80df20e3e0392036d80df8073a0ce1a12e40b6004800ed8849313f1c0544054f82eb9106c8baf049b01da0461a07c44613046c4657213e013ec764e0ec20f5e484688bf946040f7f517d87c6875f011b123a6887f08e50cae465b246a4a05c18980c100512430ea1b010d82867a067b81a64234a8d9f0853096e8657a8b85196e20b042288235d0dd08dae0ea72670d16de077149b4076a862706618657a197543e68451046ba373d0dd086d506d70377c0e3a1d4e4e5e216e8924c144d195e8618046b237391b9e86e84374a1b4c0daa0dae036c01b481b6e0dbf06f701be40dfc0701038301c301c7c0724039e01d041bbe06f5038201c480e440e7f03a60387c0e3a0e5e038c014a5141e1d4e4e5e22b5c44e622a1032ea87cd0b7404510241210f045362b7e195e8cb7066f8670d0b228b6f0ae5040145cb232bd0cbaa1f342dd0102008a204430241220bc10ee082e025c08a040b24a10102aaa15c9175c858045ef017b018dc04d0026c1e0d85cb218600a880bae4617089d80a2284ad04eba13610c6c139a0a26850c025704d08200a2e59195e8618063b019b80cba865e02dd02e3d0b78058a02c68897908a20482421e020bc15be8555508094098200a102544b4854944490cae5115083a8418620ed111f2114844960639066721814220a2242430ea5264360414490a268b9642e98192d0a18224142698185439dc32ba0f608f5f42cd07b38289a2e590904a17f111a2174c0c96850c02740111442b42e590c300bae432481364094a04e2056fa18e40ac4333a08a656261d1e99384369811801b9c235a0b742208110f023591b9e949e44370401423002c78f9341005172c8dce46e7a1ba5397886d3036a81b6015bc06d2038901c6008128545108082eb90a7805ed0aab0fff02ba0114c0b3c88d746b7a373d0dd08cff036a836b81b2c0722072f02e3d0b140771457f2189018dc14d20ca104014657a859811ac8dce46e7a1ba10dd286d3036a836b80db006d206db81be40dfc0701038301c300e320724072b01cd80e780e8f06ef81c100e240e370391039fc0e98071d072f01ce00812865d432f087280ee28edf437305ca465723ffc0c02060207f7a72f143568ad702a4815140c32a06e4361215d00cfa06b60b3d0ece05cb23ffc42fa21ab03f1216680fd0845305bb08604175c8a8e02e1859385cb218600b741cbc45c7a867809048453103722a38175c911c10588adf8200a11b5172c8618023e885fc09702189103722a38109e042a05d7230b809a005114d13213610c6c0cce42f184e68ac4a162443021596463701601199c856314ed111c031a8580830c010f456fc3ffc0a92054510372164d0ae8045305bb01679090486b5435b219e80cfa0d970361032b9196c910510b405c385378bae8a85a2b5c9dc4100508da8caf47ff8118008c204094c9c01b490dac9924032ea1b4c1b5c065e06e701bd01bee0716039681ce41cfc074b046ba113408a408fe023e81f09172c8fff030c02e3d216885bc02c702b5c41f88549056f0534842020bae431c812980bcc149b488281814183c861d426121b010d8286c2425b019e819ee067d069f01ab80d720d97035081ad80d92059e459fa84284234211e03e1a11482e5232b90c3c0c3e0ca1046c4657213e009f407b5431484dd8200217294220892e285b05ca42e92313c1dde07b444d79fe9820021729195c8a57029603e381f6c07dc0a4b856885cb244700aaa8bbe02ef149b9061883a841da20f543ef23eb90b341f560a24a0f203d2a0f08289283bc09aa839e0f3a859a1e6f07fe47eb216683f2c1f4d0f92859a0f9105125062018e429368605030ea5ee00d8086c14361219e819ee067d105ca1a841a5c1ff7487b053484190a0cc07dfa3db90f548c4f0250013f04df416680efa07580a428f6f878781d781f9c94850f790baf418107fc43f1a16683f4c1729195ca0b9433d01b000c3886112e7305ca465721ae41b2e05d2465b218403aa81f1a0c1649d6195e866e4157040143872408870fc144d195ea099046b237390dd086d306d7038f80e480e1f072f014a519be059142b92753916de2e3e0802846d47ff8118008c204094369264900da6208946e701cb40b1c08d7447f02e3c3e1410050a268caf503721b4c1b9c070e046b214a508c00cdf103e040990291d4e836a236bd324806d5036c01c940e40492a08028744474721b4c0db406d20375101e8200a1b481c7c07240204a15c808c0164a172c86450f03881685d741cc50e6687344369836b80db40dce037601b64cdc4317c3cbc19520a268caf4374266711b5c066e218b0b964657a7ed115ae203a42288235d1b9c8dcf437421ba90da606d506d701b681cac073107478377c0e98071d072f03a383f2c7e1e0a268caf4f3308051196e1e4f432106ef038e0852942290287c19be08d746e72373d0dd086ea436981b541b5c06da037c81c041d1e06f5037e01c100e740e7f072f0670d1d1c04b90eea216e43ae610f8399f1fcd42dd0144909aa8026172c88d64f4a063646e744bc02e541ee10b2a3dbe3cf28caf4f4a21d84381a1f274fa901988ff5c10050c8a0460032aa10250bfc1ff74fec046d87eb216547efc10050c300adf438e21c790da606d80369039581cbe04094ab20b8f83b403af8ff4424f826f41d40ff2c1fb90b2a1fa60802846d476f81db81d9c0ed64fe3a2b780ed48595076ba1180081286d2436b21b4c1b5c0dce0388838d80e3408d7453b811f493ac32bd0cba9f2243a4a7ac51b5c407208028618032f07eec0ed48595076ba1180081286d2436981c7056fc17f8f4fc3b590b2a3b5e0a249dd24ea721354fd74144d392e1e3f4294a11443978235e0a269f7a42288235d1b9c8dcf437421ba90da606d506d701b681cac073107478377c0e980e1f038e839781d1c05294e5e27e25195e8cb70f27a19083386996802dc8186056fc100108d884360437876fc3aa42e59195e865d42dd07e0c3f022eba18be1086199d1a1e4322865a0924c2e590c8c065545ef09d78236a144d195e9e3f456b879983eae8cb70f27a190837781c704294a11480a1c0a1f046ba37391b9e86e8436981b541b5c06f9038081bd40df80704039d0670d097204d90240016e43b624b723cf285e60f4a211640ec27d420c6006343e45075002e5232b93e6e85d0061f030fc0f0a1f4203f2a17f8381a0655432307c48f9f83f7d08c21f120a7a0b0e4359a1ad10cf40cf70354033d8bce432bd3e5e901c4230836b80e580e5e03a4926e8f5887c890cbc07c307779f2982de9be983de81ef8f91c42b45cb41025171e90950da51eb33e390caf4efb2197508a60e8f4c6308d78200a11b50a248caf4f7b220dc08129e9b4369264900c8a06d30efb2650c1b9c06f406fb81d1011ae84a6032a2113408fa06240331013143df00fbf47b721ea9126e04fc0305073e537b6853339fb042e0e75986a8200a11b5195e9ea443228118038e08409436926490328606d306e701bd01bee0744046ba12980ca8847d0331013143da69ed74f4c032b93c1813230c35212d50c26497e1ede8f4e493a27830991c3db93d3004004200a11b50a248caf4322811800caa86544e38210250bfc0662036923db90da61e0c06e701bd01bee080f446ba129808fa04c503d5273ac087204fc030511e98289213b83da432bd08a408d746e72373d0da606d5038083a3c0e0804d9032ea18c427243b5d3d3c0f7e42ff070343bb21956080094f54f0612348200a102523261192080085ca449f01278814c1005195e88d646e721ba10dd486d306d701b680da40e3e0392039581d1e0e5e0747010250cba85ba05c7a17110c8a1e7b432a218c02b941914151c164a172c8bae4ef621cc50e648733439a216e80da606d506d701b681b9c072d072b81bb00db208d74dff08d685cb2174c3c9e1dec462f816e83cbc1c0d0ca91e0708430333924a6074b43a621d350da606d506d7037580e820dcf0dcd8782446bc11b50a268caf465b870650cdc066d0294a387d0e208dae036d01ba00e6008d7447f0b8f8200a11b50a268b964657a542c392e13500294a1025397808d7446b2114811fc04530213022fc08c010b442e4a36b80e5a872e437b01ccc0e800743036981b540df206fe038601bf03c3285d30c6fa19b8326c2e59195e8bae4858a129826d686620262832dc09701cc045ef9cb48d1305118657219f12e6e5e6211ac997d0c9b040143a223a390da606da036901d040dd40409446b21180117e19360bfc065542faa1d110da61cda172c8caf432ea77b11d1e874942e981b4c1b5c0e7e26d704014657a19751d1e874843a4a1b4c0daa0dae06e701d080dac101c0c6fa235931e21936172c99684eeb92aa863b1cf98417853c862f82ff832b417c82aac1391245813660a269d48046ba37391b9e86e8436981b541b5c073107478377c0e08072203a60387c0a529dbc49cb87718305018753ad82afa080085ca4ed9a1258125c079a03d181e9027ec1e960ee29dab3a9d0b964657a1860098884c2433293468289272f115ae04d503b403b7c3b1a846c4657213e013ec07ce0ec901209338694b80329a18903ac60cce43daa1399126c04c00a0607a88289a32bd0b74065d428707bd83b701729195e9d8442dd01975199e186c45cb9d1282412670d0870065e0e6ea46601ffe0c0e030ea1b0519ee15b2035681ae00ca68abf462785b58236a2e590c3005ba0240075ad268c130a235e1b0608da85134657a16e80900065d42622287c25cc1729172c86240314818a0199c87c94302816010c3a911c036022eb90cf405e6220705ca465721ae41b2e06d008b785d287ff876d8627018a0e6ec194d0ca4862837b7044d02290114cea244ebce6ec10010a2485ca43b8a74703a3e89de03b7074d03a2e8a56029683eb90c520653487d8aee828921729195c861e061f818801fac8653436421b2519ee067d035081ac40d8404dd4577215d90a300ab702ae061d87bb83dd80f6c745e080085ca424b024bc27aa1e760ad81d0a0e8407440220a0ebe0ded98f98289213543a188628310d0f6f462798868289227783b2c11b1195c84f8027d01f250f6a862928ed18a407dfa1f81272c40ca0bba89be435f219f8351411b1195c9ceb030e21b010cf4068b06cb81b4008e49c13196d061c4df484728360457f4657411b50a26847e02820235d09708dce436986f989b39c818657a39780e9210b5171f169731f10caf4e1287145387486630ca90caf46e7039380e5a0744046ba2e3d38e4195208da85134657a2e3d090208fe05b7816e80a529bf4031d21975094a050e2643060a0ec70401445f810a009a01446195e8dce43742410d0da60dae066f83a3c9f7c100508da8b964657a235d11ac84510229023f808a6040942e4a42d1117e072d46d701b4c0dcc074003a28637d1bac06fe038601955383a85ec0dfd832dc288c11b51c3e871046d701b680dd007302a1904014e42043512ac20dae037201ba038bc88d74df3010202ae6116208da847e024093458236a32bd08e890d44ab08375921d40dae032a21b4c0dd00e4e03968235d0b92866302be0b778236a718d1b5c19c3447f02dbc11ae8dcf437521b540db40e7f074714bd837401d000e8a08d74dd386548200a2e59195e86d6037401d000e8a18df4204a235d0ca885d3033219b68236a144d388e8dae0374023590912048a0294a4d745c7c11b50a268e1f072f014a509182e3e0dac06e8046b24ea808bc1ed20a2498f40ee3046d4289a42fc38528dae03740555c11ac84890294a38790e2086d5036d0393c0e600b77171f05134657a387c0e92508e08da851343a2a3a391b5c06da070f81ba8a86c2e593832865442e9863a8236a637d33380dae046ba23f8ce1c14490a146ff6195e865d4747a6f003a4411b50e888745474721b4c1b5c06da0369037581cac0e5e03750235d11ac88fe0cbe925485bf0cd6862b14828200a235d11ac997d0cda26fac084c134208da8dcf437421b541b5c06fc072f0131109002e3e0802842808c9061c466b248c0360411b511ae84e1032a21d110da606d206eb04ea823a4100537ae11b618ec19190ca683b78dd0422f808c0047446eb21bb10da60dae06e701b582578102608da88d646e721b4c1bac0e3e0392011d10ae405c00b2305c002c8a15e45c7c1b4c0daa072d072b92548200a11b50e1c8e1e470fa1b4c0daa0dae0369037581cfe06e803a28235d11ac86544cdb0102508ba047442290114c31d423591b9c86d3038081c188e8c24d82594144d35d88521029186bfcdccc235d36c6235a08da85134657a3ffc33061b8645af02d7c0fe49a7a033c03fb90f829875431e81fb108c208d64c6385918200a2e591ffe1b7a424c812680f44900a43a421b540f328e0e09d505134d9206d890cf0100a4747a1d250e9486d306d701b681b9c06d603770235d11ac997d0db186d943e344ea808a411d230ea863d0f811b2508db051247ff86cdc1fec87c24c3a21005172c8cae4657a3ffc0bcc063d063b81fb5196c8461032f023591b9c8dcf436981b540da407010383038f80e480731074781c1013ac84ec45d72197509b08cd702c8a164d0ae4842a063781158922c11b50a268caf47ff833b80cea065d4747a1d250e9486d306d701b681b9c06ee046ba23590f84997e203905ca47ff86c60363e0eb6354b0513433c02d5c0b520fce47eba6a64cc74172930ea8bce02f4818f40c389726036021b050cf40cf7035c81af4360c8b5702d281f810eb25e721ffe0eb603f6a16980b4407e24d4187e882892144d172c8caf47ff8188c0ff4867807ff21f1535e485a50d1387f08c3aa18f40fe08461046b2484c4eb41729172c8cae4657a3ffc355885d60311819700eba07fa4d5786b6c0ba486b9433d01b00c85411b108da851342e522f380bd4061c4360219e80d16069d0d5d8558c1ffc863d03e2a1fc108c208d646e721b4c1bac070604eb2283c0a1a050c023a21ec908ea04cb422084728200a11b50e888e8e436981b680da40dd603750235d11ac9a1b0f8b0b5702d6062903f3469cd0b948fff0cc186a041d6c1a9607fb216b4169c05aa03f121fb50fd09a9902e921ae50cf406a829e505ca45e7017a4bc9417291ffe187545e7017a40c7a061c4b9301fb50d8086c142d3016880cf40cf703f121fa10d7206bd02a7260b4be64144916ae05a502d60687d31481a270fc1051247ff81fc90b4a05ac03f62689c7f7411b5195e8fff0d2da16b816bc07a003f922e3d1cbc8dae0374023590f828461080901fb10f729a5d07f7266390bcc637e0a2489de31ef040145cb268910932049a03a981e6508d885124289a1729195c9a26423083cf93450198e45e7017a80c7c061c465b21b010d86865e033d019f80d16069d06a7068b809d48a0f051f0143023e6923f03cb211d41e5e84cb4239213f8090a04ee0a3d07064707a1b4c1b5c0dce0d0a88d78289213c0c7bc23592426275e1ffe19c40d10076d8617943c8d0c1a198c520fce8657a32dc936c42542e441178117e65ea30ea663a0bcc18a40d0807718657a1bb01c3e07490d04865d8657218f418ee0cb6432f0675d340667be08da8513422f0143808e8847e0a531a0043b32118476bc144d195e88d646e721ba10da60dae038081c181d1e0e1f032ea1d990a1c09d64294a26fc26c4144d195e88d746e721ba10da60dae06f701c180e480e8f032ea1d991dae850e023082dfc33b204ec4a1e212b5099a63b616fe05450b2704014289a32bd1efc87e04230823591b9c86d3038301c500e480e8f032ea2dfc0a1c05934276210a8547c1938cd6c144d195e8e1f072f01d240a5290c0171f0400421802a79082012d611ae997d11ad0455022a063a8200a11b508e88464422881b95297c1026331c85e60c6fa36b80dd819950cce0235d11ac84014cd086680204c22fc3b3411b508a20474422f076685cb237390dd486d3036d01cc41d1c6372172c86d2436ca1b4c0db40744039a18dc82e5232b90ba486b9435d219e819ee06c006c7018710cd031fa0b948cfe4bcc233fc179c4a5a08bc64a60802846d4230192b8c9484098200a11b50a268caf4ca2a2b7832c60409422e8118008e888fe023f02e3d0a528cdf0b891092196d06ea4cab21b680bfc0e8e0cab046d4289a32bd11ae88d6422a8114408e884890245014a5171e866616ef0b9646e721ba90da606da039883a38175c8bfe0cab05ca46cba1b350cf4067d0360035d82724187208da932031e10b96436921b650da606da03a201cd0257e19560e8a18df42ff06558200a11b51d1e874943a521b4c1b5c06da06e701b580ddc08d7446b21025117c045108e9046d46eb047d084f429f82a7411b50da486d64369836b81b9c06ec046ba235908a608be08e9051342e5232b909da09ee0279813d4320e05d2435ca35d90cf4067d036001b340c3a861c433418d782e522f380c3886c04361219e80cfa0d97036481f19195c8c770329a46303da456c8329462c0657418f40c7861b231e63bfa09e0194a0a842c3a27b814a608c0102611ae90b4447f10d48236a144d195e86ec03798387c1cbc0749032ea287c16fe10980294a4f7023a42e590e66074505d721955177c1952175c86d30e6311e4195d05d2435ca35d90cf4067d036001b342f3a187631883bbe0c680456032a2235d1d1c86da0dd5072443698dce885b0b8f85cb22f5d161c094e077f2323808c208d646e721ba90da606da038081c180e620e8e04eba2eb90ca8863309b1186c432c18ad85b70cce8b4805ca82e5218750d84867d0364819490bd2169b23fd04004236214490b94985d421b021b810de0eb703af219d0310a8b970c45018750d8286c2467b819f40d5a06c90278032b92d2e8653465f8abe865724e5c2d2e8cbe0ad906538289261d80c3a86c04361219e80cfa06ae0364813c0195c986c4329219a00cd215aa181c051242e5217490d72867a03600187109e01417292d167a2d0906cd196d040042e525c982f30061c454f215390d808a7e033d0203d0d7205320ba50400428921729195c983f4300818080c0607fc461b219d00d8086c14361219e819ee067d033c81ab40d541845054f2153914fc48d20800984242a516ff820021531081c57ee0a24977d0bdfa19d02f9c981c4c1aa1b350cfa067c2647182c42e5232b930568bce0308032d9197c608e2d92100230541798264705ca4657260890c0c05d8065b219a02d12327e0b9485d2435e233fc19fc4c8e270a4c8e0b9497530bfc05fc0301805d2435ca19e80d5006c003620363c0a9c861c4ba6a14f4be941729195c98030b93018710a9c86c14361217a4b9641729195c8bcf05e7018400a9c8cb646ab232f80cfc06ca193f0d974366a19e80cfa06a80360035d82b6a18720b948cae4bf2015390d508d564b93219e80cfc06b9036505f2c2e9410010b9497dc42a082f3c2e4c1798093f0a9e82e5217490d72867a035401b001b1e1286030e25f41195c86582ccb0512427814968bdc04c8cbb145f1c90fc1840179c0cb643130c9f8200217290a94041e0407a10342ed48c4f0bbb0fd74bd4214c02f600a9e460704c8d0cf2867c433d019f40d8013000c3b06cd035e1579835421aa92e4c867a033e81ae41b2e06c22af305ca4bc8a5e640ba486b946bb219e80cfa06c00366848cc2f3618722646153a195c8608292f053e2f2d06794b9f867c8304014b80a98966b2e4d1726243f05ca4bc3a48cd1b2e86cd433d019f40d800d76096f0c3682e5218750d8086c2433d019f40d7206aa02e9214f890fc17290ae8171f0baa05da42ee41233030ea47f90d80853e220305ca46cba1b350cf4067d0354035d80a9c853e0ba517634919a365d0cf406a8052f0a9e852f11b18200214490b948674030ea47f9236286c0433d019e40d72053e02e9214c891545cd4ba3417290c0c05d902ec02a792cac5c9a0a248cae465b252590cd009de062f0c9f82e521820181c05d24b9d81ae51aec867a033e81b000d9a5c820b948cae42e9235d90cfa06cd292f05ca465725cb90c200bcf02a72479835445c980a7c153a19ee067d036281b24193e94742c9906a84355219e80cfa0d970361048cc30e410010b9496710b4d85bf124668d97436621b350cf40cf7033e81aa00d5806c006af019f01aec170502e9218440a7c0c3642a621568081c57d608008c0e052f030d90a988566020f015790816203e080085ca465725ae02d96061d436021b050d84867a067b819f40cf20d3e035701ae41afc0d97035081ab40d7006bd036281aa8196c86130b6a8174914bc054c420f0203d0816040c020682afd0bba96870805862d8200232b90a7c054c42070203d0838041d056b219a45ebc10012d828611030e21b090cfa06aa029f01531081c58060b948cae4ad503038196c85d2435ca19e80d804ee22d3c0608020021729195c861d436021b050d84867a067b819f40cf206b9035681af40d5405d2452f01531083c080f420581034157e8cbf0bbb0611030e25308360414490ce8169648c2932388b214db82e5232b92cf41684432c05a340ba494960a0506b982e525a210bb006534a610d8f88ad9323823623ffc11ee16d60b948cae465b2505d0cf406b90a28817490ca690ff207105ca46cba1b350cf4067d03600363c1aec114d0c3b0512451b028dc0a2a0a2f09cb964b82e5232b9179e061002a6249c065b41729195c965a02e921ae91aec8cf7033e836380d9a06412c9b05ca430301760238e327e195c86a846ab219e80cfc0d970365032d90cd0327e225c327e197c317a080085ca4b0b2102c081c040d0b14818710d8086c14361219e819ee067d035c81b181b2e06d0035681af40d54054c429f014f40ba48c0e065721775214a8abf42b2832fc196c864019ad06110309858740c3a86c14361233dc0cfa06ad0355015310acc157a0b94961a060705d28657235d90cfa06cd23c916134354256c035541001272e160402a621078101e8679433e233f90cf4067d067f81b000d9a06bc2af5054a052f057cd195c860802ad057ed0c2206132b750400430e21b010cf4067903570203d083815a6080085ca430ea1b010d82867a067b819e40d1606ae035c835f80d8c0d97034701b141b3e080f42e921070083a061105eba11b1195c8569456b22ad80ab20669065b219850c5c89b6063fa11f00b7c11ca121e11ca0802851345cb2235d1b9c8dcf437421b4c0daa0dae036901cc41b6c0709070f81025175c8529488588368ad50cb682892277c0a2484f00f2905ca454f24a002a74363d0d92867a033e81ae41b2e06c22af506110c3905ca46cba1b350cf4067d0360035d886d418602b342e3e08da8b96430c017040916142b025c141382db0adf8268a267d109c110e08028b96430c01025175c84d80300056300a2284ac13af0957042b213382fac1005172c8afe42bf217902b00048244178158453b4144d195e86640281063882e92184030e418710b948cae430981844196c90380ba5046d4aab811d11bac86ee436981b680e5a074a02e4a559c2e44307c338453e4657c16d80a7415fa08c01712172c9551195f046d43a22553c86ac2e59195e8656432a217b40c44066d0c9b0401436b01ba011ac88d7422e902e83108188832a411b50e8a8e8e46d701b681cbc06ea02e42122846b4100508da8b964657a43511b5c06e4037401be00e80074509b60235911ae845d0245011780910045842e4210600e5a872e436981b540df206fe074781bf00cba84c3425ca54880ca8865545df063a8657a19080cd804ae09a5123309d78cb6832686548200a105808b085b6087d046d4289a37dd0df886d3036a837581b9e0e1e023a24d6846b4409046bc11b508fa0480046ba1725216c1ba22a06135b0f290513427a027b83c5414490a5c14f542a6219cc0d5490d629e70b6e02be019750cda19520a7a14f1278513af27851323250d12710a990a56052b854c8289a32b90d8086c2433d019f41b2e06c9065b2194d0ca48c4e0a6f214040f5214dc1ead07b603dc218f4a28c525830e414490b948cae430f030f80ffc8651433a119489ac85128200211b112fc84bc421b096f828923d390f5207ac03d681eb90ad80629033a052e0329c45f4991c12e00dfc073c282706d50da9063a0ca905134657a14300c88509e0b948d8f4364a19e80cfa06b90361018750c388c0e25bd05ca4a548194d0ca4862821fd14a50b9507e945a787e38a5107e082fc82fb82e9451603b9450f8169e3f3e0cfa068c227d06d50e99072d0b93063c0f8105134283142e833d0365c0c2632da0b948cae4a45832d91b2e86cd433d019f41b1e0d7609c9065282e5232b90c20066802e9251c832944c8c127c12d6093c203e0b6219860a248cae434e8365c196c8614028484ca8200211b1111c044809bb065349da04dd828922778329443e835cc11b1195c84fa135f046c4289212108b6c17290d149148467f82f381b2c194a095451220b948cae4687a1a210d14867a033e833fc0d7206c206cb051183294100108d8888e044788ce82e4217250b804b3e0b948cae435c8365ca17c100108d8888e022409b7884a8dd6828921354259419a018ee114c0c3505ca4657232f80c4a13920c3505a102d18fbf8657a3a3c0e9c5016265a85c023a105ca465721a310d1a867d067f835d81b3c112a0ba505ba199d14140a0787958289a32bd1c3e074909fb852983810383c09b013aa0cba85100a5310d50e1d0cae4345a1a350cf40cff03600363c1b3c11520c3913f5195d0652487f861c8a0805138268a26790be230ba0a181e62195c869d06cb93ad8305140786cba468830e417b45d744eb86cbc187523ce12f20ce019760c7832da0a268caf46e721ba10da60dae037883a3c1c3e048d4294a17040a0a1976220a4fc60d800d8f030ea32f8329c15b09f6c1d24242a42d2090214a609648cae434aa34b91a5e867a033e819f81b2e06c20365018710c3a86534329219a08974287c849411b50a268caf42408141824502e3e1b5c1bb20a24844d022903cb913bc4ede08028caf42d284cb408128451046ba4d151b9c904342dd01b4c16fe49020a0214a6195c853d02a621aa10d54867a033e8365c0d840cb64309861c83148194d09bc86c8467b86a18200a10a0084c134a0c1018760cf41a82196c8512430a10838200a235911ae845d2019048c0236a144d195e84890288023591b9c86e84369836b81d1e0e5e032ea2db85c7c13c028941b09271c867d031e121e85e705d2865b242802e9417805d7432b90d8086c2433d019f41b2e06c9087e8cb689bd040182e5219e519fc867a067f81aa00d8006bc02a6218750bb2174a0e908749436a836b80de406d60204a117408841236172c845e04eb213a50be6192a210c063a2163076a45978ed782cd0ed68236a144d21a88dae0374023590914048902e4214a50e6086da0e2104f30f8d04890a5304f00289213b83de42e590aa885ee155d133b08030fbf42cb07e08236a1b490dac86d306d7037380e5a06ec046ba4b6c2e4c178c306c235d21e442d208028b57046ba23590b9084190232216382aa410580830130a0a268caf46eb2375d0da606d5038701cb40e1a052942e42337c288c11b5195e86d648e8236b816fe06ec03a4842d1242a11d20800843025bb04d909c50dce437421ba90da60dae036d01cc41d1e0e5e074712c4830504be82f405d2838b238bd0e3086d306d701b600e620e8f072f01d18962417f42a6c1a2d0d18867a033e81a541aec12a9096b065e16ef067d0366923382e5219e50cf88cfe433d019f419fe0695036001b340d7804b54919817490bb418760cf2867c467f219e80cfa0cff036001b340d78123321b50602186d0b96436ca4b690db40bfe02ff01cd05d7418442e9410b8407c1294271423f823a41b490dac91d04369836b80e880749091210b48289a1d8d09ac1d9208e88b7f242b0cfe101f12b9080106b94953a19e8089c47f60840203e0b300b361f9f0b9645ab017250b90922442ff02ff85d7418cc5d7416b008a8235e0ada1daa0cf2120f101f068b4346219e80cfa0695033e012d1080085ca4254041c80ba49202101f0646175d05ca42fc1246823621ae51aec867a033e8343c0d184a2a080085ca421602178101e91d3467f217e017ec0cff035e05d2867f86bc865721ae51aec867a033e81b000d9a103508f510a4824e080f8239244f8116c233e13be144a08008a9e42a7249f50a620540205105d905e785d28298880f82e522a790a9c8530053f85d282e5217e817de174a155e15920a5c122f454f248cd22ca1aa20cf41a2e0cba85ba24a90bae4878865585cb218600c8c125c45d7218c40e6286564369839b85ffc12d1196c91650d2b11a20d170b964657a19100c8c065d45d721d251b5c1cce0b882e3e195e86d2436b21b4c1b5c074b03a491da85b7817140ae42c7e0c300482421e0adf85fb05d28204a12902734150c088010861b5c1d261d1e19760f108452046ba48e120e2373e0b580b560f1b040145cb212600934138a14be203e0a248cae4339106a833d06d082b7018280a5c46c60ca889cf09c90a7e101f0cde0b890b7f0cbb060a0c3b060a0361061d8657a19590caa86630336865d8297054c83648652836921b4c381c10050da807040204a20b8082c138a0b7419760920147a1b9c86d30e0d104311ad12070801040042e5232b90d3a06b902e9241a40c081190099505ca4657218040c04186a127e12d616de11d20c5004a0236b10dd0c3b0d0f08d1102d1b1f050d0231048d833d01a5425a41725212c19760b9085c008e9046d4289a32bd0a1a050e023a219750ddc86da0e950609196d097e430d240b034e419e81b2e0608196d05134381a1c110da606d506eb03a3c1c3c104823130cce0cbb04724284051e88a48110426541820330c462828f410012122203e09b0275a0da486d64369836b80e5a0749207b1165196d067d069704b58657232d90c8286cc467b8d8e86eb21bb10da60dae0390838fc881437590dd886d306d701c841c7e05730afd065342eea1b2119ee1af6153c90dc0c3b0cf70d5b08ae08e906150991068506c78453c329c32b90c28106948500cb6834e81ae420d2132a0cf41b021b1e8d96433d033fc0d16068a2333113a08a4044f823441729176c05d90329a43fc30ec1b510daa1b960cf4343e107c132208e88529485b8dd686270cb6887f865384c704b48805052986aba33fc0d3012d6195c8679433e219e80cfa0d8f08b521b34898c19e833cc172922e48bce03292363d1b2c867a067f81a2c0d1445c222741148089f08cf865b231dc66b4121828f4203d08b411ca0b9486c006c781869179c194a0cf4365e195c86c04361219e80cfa0d970364832d918ee194a195c8679433e219e80cfa06c006c781b340c34865243340cb684d784dd8627818a02284194d0bb0174a0c2a056d0c39097612dd0cae4687a1a210d14867a033e833fc1b2e06c206cb1132823621449123e091e08e50cae4345a1a350cf40cff03600363c1b3c061a43292194d18ee0cbe196d040042168217c407c189465b411b10a2485ca46878363c119e8653448f8313c08e485d24346219f46bb42e590bc444360bfa05fc1f9d05ca42cd02a790d508d56433d019f80d7206ca02e92313c329c179066744410289412900946283a0800867c0697041c8407c13542894134c3b241ae42e9415cc2bec17490cf41ae621ac1b260c7a174a0c4c194e15de90f90d91067a1b1f0cf70d630caf430c109483060cce833e834b825a41bb023a436b837442e590bda05ec0ce1101c046ba136409c611620a268caf46eb21bb90da606da038701cb40e94052942e4a17210b7043020a9c86c2433e86aa881905d2825aa18751a5c867d0d85102a08e9046d4289a32bd0dd80e1f072f01d242168847442e4212300b8205294333065d86d70387c294c153909688d57467f8698866f865d8236a144d195e85c10246019750a528e8f4369870e86d70e5e82e0865d872f01d2420141726172c873303a282eb90ca885ed0cad046c428921479090c119a15be172613fe198614bc157a0a248cae481a841a830ec35d90cfa1b3608da85134657a37580de20e8f20ef10750a27062e0cc30e8f4369872d8331060e82848cd6832f065d82e5232b90cf2908920cd05ca465721a2d20b4867a03008180880b42e590bbc05e10cad050909910512481a8187120e08a2e036621b3919ee067e034f034d8815c11d10cba88be0288048d8305096e84a784b4836a8704828921729195c8c36430e218040ce632da0b948cae43011049828921729195c8679433e233f90cf4067d067f81b000d9a06bc209d051242e5232b90d16868c4346a19e80cfa0cff0360035d81b3c1035065b219cc2070061c430905d28236a144d0924049408e906150c390dce437421b4c1b5c0e8f072f040282e4418c85d7411b1195c8470196d051243398181830ec14490ce406140c390c0e0c3b08d6446ba118008aa10260cf41ace19ee1b0612dc13220da6375a0ba4880f435e233fc67f430382aec23f82e4c303861b41b4c1b5c06d203740102508c0235a080286d6037401025117e235a0da61b4a0d8030da0a2484f002fe04b58200a1b580dd008d6446ba22fc08a81026135e26de0a269001195f0401436b01c080e0a0409426c81150271419d819de1976

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13507 17602 == pos 8 ||| neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13507 17602 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103)) (b8 : f 8 = false) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 41, 54, 77, 79, 90, 113, 144, 168, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b27 b38 b39 b45 b56 b72 b84 b103
