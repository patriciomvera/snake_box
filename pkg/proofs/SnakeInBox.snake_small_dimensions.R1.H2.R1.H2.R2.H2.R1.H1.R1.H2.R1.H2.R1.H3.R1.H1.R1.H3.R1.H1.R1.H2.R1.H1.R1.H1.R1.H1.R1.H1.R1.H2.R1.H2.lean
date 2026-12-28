import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 1089541) (leaf 20341569134595)) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 118482109776551452418818180) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (leaf 81605370723245044590043146))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521))) (.fork (.fork (leaf 114908697059469) (leaf 120900256599719085723451528)) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117110136316053)) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (leaf 100615582834823)))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 101715094446217))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (.fork (leaf 26) (leaf 2080612379)) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (.fork (leaf 3959676955) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (.fork (leaf 56628540203047) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 57727112241161) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926672416805) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130303739125901)) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 96218744414351) (leaf 131403384971407))) (.fork (.fork (leaf 105015105872015) (leaf 131403384938639)) (.fork (leaf 131404458745999) (leaf 129968307114532419996565670)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (.fork (leaf 1482805) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 132990990575935767857922200)) (.fork (leaf 67624059232283) (leaf 67623924883483))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362477601) (leaf 8657575969)))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953559225) (leaf 17248559293))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 117111478853765)) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (.fork (leaf 137220976660575446774595718) (leaf 137221566992414602499211398)) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 40136939708425)) (.fork (leaf 44535120453641) (.fork (leaf 57729259986953) (leaf 44535120437257))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 58829174317131))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (leaf 59928551710789))))) (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 51132727140421)) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (leaf 61028197556295))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 122609439662223)) (.fork (leaf 131405532684431) (leaf 131406606491791))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 1712209)) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 51132995624981) (leaf 64327672045589))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 134705007239381)) (.fork (leaf 121510599237781) (leaf 141452438435198677238186132)))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 123709622395033))) (.fork (.fork (leaf 142662397276985583665217688) (leaf 67626206978075)) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 1810525))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))) (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (leaf 15772475619)))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 57731139264549) (leaf 59930162520101))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 127008828350631))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 57731273269289) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807751488355205487591464)) (.fork (leaf 108807751488355205353373736) (leaf 132506789404873))) (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174052606756505026764)) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 149311194236051052899713198)))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192074449) (leaf 141303419347177))) (.fork (.fork (leaf 132507057856721) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005018599635)) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (.fork (leaf 2023543) (leaf 69826975162455)) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (.fork (leaf 65427854778423) (leaf 122)) (.fork (leaf 250) (leaf 8523833435))))) (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276487) (leaf 4227337)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (leaf 4292907))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4309293) (leaf 4358445)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (leaf 4358447))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4309321))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 4227409) (leaf 4292945))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4243797) (leaf 4211031)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4342103) (leaf 4243805))) (.fork (.fork (leaf 4325725) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (leaf 4211047))) (.fork (.fork (leaf 4227433) (leaf 4309353)) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211067) (leaf 4292987))) (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4424073) (leaf 4424077))) (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4505999)))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4407703))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4424105)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (leaf 4424109)))) (.fork (.fork (.fork (leaf 4440493) (leaf 4456879)) (.fork (leaf 4407731) (leaf 4522419))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (leaf 4555199))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4473287) (leaf 4538823)) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4407759)) (.fork (leaf 4456911) (leaf 4407763)))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (leaf 4424153))) (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (leaf 4522463))) (.fork (.fork (leaf 4538847) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (.fork (leaf 4522465) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (.fork (leaf 4440565) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 11543085067)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12214255627) (leaf 13422362635)) (.fork (leaf 13825064971) (leaf 1794059)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 1925131) (leaf 16107044875))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 12550537232) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (.fork (leaf 10201751576) (leaf 1335443)) (.fork (leaf 11275493416) (leaf 12080799796))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 1532051)) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (.fork (leaf 13825064979) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (.fork (leaf 876563) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (.fork (leaf 16107331696) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 92369177608216) (leaf 94568200896536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (leaf 131951596797976)))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (leaf 11677319203))) (.fork (.fork (leaf 483363) (leaf 1532067)) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1335387) (leaf 1794211))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (leaf 16107044899)))) (.fork (.fork (.fork (leaf 1990691) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 12550733864))) (.fork (.fork (leaf 11275034664) (leaf 123156577386536)) (.fork (leaf 15771959336) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 11543207980)) (.fork (leaf 11543470124) (leaf 123156845821996))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (.fork (leaf 11677425710) (leaf 11677687854)) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 12550848566)) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 136351656640566) (leaf 1531971)))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13825065019) (leaf 14227767355))) (.fork (.fork (leaf 1531995) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (leaf 1990715))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 14228676692))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 116561655005256)) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (.fork (leaf 136352864600136) (leaf 13825171534)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 14227955796) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 15034179680)) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (leaf 16643981419)))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb95061e82e4c54d21fe30bf18ae441d4608db06bd8339c192e0f491fb48aba41b4a36a905b7820bc13be0e1505968a7a41b5e0d630731897a613a639e98591826f253d30b950648832141b32082d0602833ac13e60e2a9574c2e4c74d20ebb05ed83d1c11ce0bdd062e828a461d309d30759820d27ed30c3d05c98219442d20f7d19c0826f416720c6306038274c13b60a3307b382f7262d308f30515485a610ca0f3906038276c15763a699c248354254d30c3d05c68360c5b523551050e839f42fba0d6705b38239c11b60adb05ed835ec198e0ebb07a482ed47b530e1106a84b6a617262ea906738fa4411b60e5306b38c58417b92ea993548daa610ea09de9354ccd241b4a0fa504328277c165a24a90bf6824fa49530801041e82e4c181a0dab05d5825cc16e60e730bf982dac14b617eb15a48236c1eb60d7b064b83d244b920ebb05ed8239c17ba0e9d062e8ee8413a60e35074682ccc6853080106c98333c13fe093f0417821bc16de0a530509839c412da0e310700822441e42085905e0497261802083d061e8364c171a0d510788838441a220c29041683c0417ba0dc307518364416ce0be3056d831f43fce0aa306e9827fc1b5e0fa305294ad2657223ea099a4c30f417262d8906a88e12411b6094706b38ae4417ba0be306148c58412660e0307a48394c106a0b7b058282b6c182e08e29c24c30041eb60d7b07a4837241c220c29078082f7410420f6707048f62613b60e7a96c4c3004187a0b9305c6822ec19760abb075d8236c15b609db05ed83eec1af6090705438325c13f6088706c387f9c112e0e7b07a38239c1e920bdd0614828a41f920c5d041a8382413a60eb3074a8325417c60eb904788391418fa090104de82a8c16260943057c82314153134098419835f415453809841083822501317ff1558839fa4013088d1ff8c220c14420af49bf8c3004187a17e304468220c14420f01057a8d24419b525f198f8825e273e30c0905e4820d263e332a104e5487c6117608c71538835426de30c011c388236c11760c7b046382f1c1aa23e7105208a9c451a20da51ab88242411620f4907bd8276c1db60ee707808b1045ae30a2106464d5c618020821047883c0410f60adb066d4f9c618020a8d07868b1041c8622909538c3004187a0b8d052083ed416fa0e7d0ff14e1c6187a0f5b06bd8339c1e922c410ff185f8c5b622bb185468323416fa088304de4b6c61802082706138276c17b60abb04bd835441c220dc907808208412112ab18600838742fba0d6707b38239c11b609db05ed83eec1af60e7b075d83d241aa20dc90784824241b4a3d318410823c25a630c01061e85ffc166a38311e688353c160208bd1aa88213c1e6a0f8f070e8eb442fba0af506b38236c158d38318600830f42ffe0935069a83e7c75a20c9f079a83a7c143a17dd06b382d9c11ce08db056d82f6c1af60aa7075d83d241aa20dc919284eb461c3a0f0d0bee88944104d3cd19a288e3446aa23c509268c37241aa138d18bff839fa51a30c01045d831ec1aa20f090584822c41082082119a8c3d241e020f7b04ed83b6a6aa30a1d0bee8359c16ce08db056d835ec1e4e0aa707a483eb411623251842e83db244a309db07b34f146127e0f3504ef4d1462ffe0e7f070e85f741ace0f67046d8276c19ce0827162082a3257230b9305c6822ec174e0d6706a882f742fba0c29051988646143a0a5c9f48c339c1dce08db04ed8359c70c20bdc9948c3c841c01229185738288415ea3491856d83b1a49230d1107a44e24617c617e3063e82a8a41230e01071e83bcc13e6089a9388c285c162e08db041d835ec13760f490614835424a230b9317608c582522308db064b4c4461b422c6107ad8336c1db608db056d8276c128e0ba7059d8305c1d2e0c3d05c982f742fba0a1d05048978413a638610519824cc3fc60be3041a8380c152a08e292f0c2e4c171a0e53052e82e2414520835074a829424dc30c3d05c982e3414ba0e53051987f8c17c60e0318704e386110a08049470c29641c0130e186bd8205c1e920f9104714dd86111217ef079f8362256c30c3d05c98208c18460be296b0c2c5c5442083b0614826ec1aa1316185c6822ec174e0d510614829724cc3088905ff8207c157e0d889130c3e744e413c61846d835ea58c30c0106d0829841e01386185c983dec1d2e2d409030c7f743fc617e3051982acc13a53ba186d582eac12e60b7305b5825ac139a094d07518e88253430b6b04b9839aa434309b3041a4fa8617c60ea30788820b24d43088905df88a8255430ee9043c4ca8612e6082a9150c2c7c1b113ca1854b82b6c18ce09a9056e4e28612e60daa9450c28cc13a530a187808226c1e820e0104f983bca4e430f491d90c337413a52b2185c9835441e221fe114e08373411f60b6b041d825cc132e0e6b04e983d3415663a21871182f8a54430a17046d835ec784309a907a44b08618020ce707738236c13b608bb063d83dec1aa217e114e08234419a2090899e0c339c1dce08db04ed822ec1ef639c186a88a7062fba1fdd04d4830a41e912ec1846d8325c13a526c18444820f459820d89059f826fc1c792cc1841e82fbc143e0e3c9c60c30f45e820cf505318340c2fc52f4185c6836344a820b9305ee824b412c6085116a0c274c18ba0f4892a0c2e4c1eba08dd04e983d243fca0c5d0fee820241ca20e289520c22241c3e0dbf06c44f10650820d509620c30f416860e4304de4e106165a0e0c9420c3004172208511fc0c3c041c220f489bc0c30041aa20c21062083c0267030c01061e83d6c19ce3a810780831041e320d5104de826ec1906083b058b85f8a75030c2106004aa061c5a09a91140c2acc15b93c818600830f411b20cd90780826f461030fdb041d8279a7e0308db045d4bc0612220f009b80c200411120bff040f8317c157e3d018700836246a030f731280c23cc1315390185c982ffc2ffe2201043f831fc14fe0def069f82ecc10e609d29100c2e4c17fe0fb30639829cc15fe0c1f075f835fc13a5) (ReplayFast.packedGroup 6 0xdbb063d8251c1aa20e090584826441d520841050e82c441e020ab1076d83b9413b628649126c30041af60f7b046d8276c11760c7b076d835441c1209911a2a4de36180226f51286896d4691a268d046d822ec1b760c7b123a8bf941aa20e09058482104143a0ab09346c2ffc192e39011e46835fc71e93c8d95b08a5546f69348d85ff85ffc10fe0c7f11ba83d2448ea08db064b8e4047eea203506a88281c1b920bdb04bd838224a1b0c3d05ff85ffc57ea39011dfa821fc18fe23751fba83d2452ea0f5b07ed8236c10761ffb04f38e4641e720b390ff185f8c1efa0c8304de4efd65dea307495fac265c62ea083b047d83d225beb0c0106bd83dec11b609db063d83b6c68aa0f08977ac29cc56c220f4937ac285c162e3c25046d820ec1eb60d7b04dd8a5d41e9138f5913a8c1d414e620f599ba8fdd611760abb1bbac236c13b60ce70603880d266eb36b506a848dd61ef6375504ed8d5d61dce391892bac3c241f921fdc94baca9d41801317586008325c1d2e08db04ed822ec1db62a7586a882084716922759e128a5544b6a37b5183a491d611760c7b16e24a1d652223900983ac2ffc1dfd20758584839ec13b62e989bdac29cc723226e51da287f8c2fc62b91046d8325c7ed125b5867383b9c11b609db045d831ec1ef63dc49b5ac3004104228b51c8c83b9c13ce09db041d83dec1fb63f809c5ac38441e0128b59baa89b941e920e111ab84bcd61dce09e704ed820ec1ef6333587ed8f102466b0b930598838441e120a1d131a85f8c55d20ab3076e8274c3fca2504931ac30f417262d89076e894143fca09d307ae82acc606a2698941ac26441e013035863e82f8a406b3919059c8ce041e7137d5846d8276c1eb60ce7060388f5618020c3d059c83ce419b208d904de83c641e0121d584e8837c27dab0b210438827c26dab0c0105c6838ec11761ffb04a38354416720f3907548de0418820edb05888276c16f228649baac35ec1ef608db04ed822ec3ff60edb16aac2ce46f020f3892aac23cc1e353955876e838a252ab379518aac30041aa20b91122a8d9561e920d7b07bd8236c13b60c7b076d8382468ab084107804915618020e1106e483c041c120f5b046d831ea6f2b0c01045d82aec11b609db07ad835ec1cf60f49070482cc4532b0b9107804c65618020b8d104a8236c1c7608bb06dd831ec3ff60d510584838241e72084105888287414320ab0904ac3004187a0f5b06738a85419760abb056d8276c17760e7b060382c241c120f39059c828741c820f01055882b64163209bc950ac30041aa2099107808210418820e09079c825ec17b60a06900ac20d413660adc97f2c3004171a0e3b045d831ec3ff60d5107048372410820f49058883dec143209db071c83b6c18420f009372cf394634a2065046d8287451a13ce58600830f41ee22565046d83d6c1af60ce7078083d241c220d51055d8276c180e0f39059c83c6419b209bc92b2c3004171a0e3b045d87fec128e0d51079c82ce418823c811bc08209412320edb05888276c10522865874b8e4041069206586008c69411b608bb06dd831ec3ff60d51070483ce416720dc9042082ac416323c8098d2c35ec4a4a0f490598838441c123aa586a8839ec654b09db055d48a9618020a17058b8f09411b6083b07b883d6c1af609bb07808f6a41e91272585ff88c941b0a0f8507e748c9617fe1fff065b82e14186d2525860083d6c1af60f0107a48236416720c0705038276c17b60abb04bd8b712784b0c01048b8276c1cf60e09046885f84142e0917058b8236c13b6083b06bd839ec13763dc587a48b71649a20e089ae2c300417261fe30bf182acc15ba3ca104338319c1cce09d3046d82b6c17b60e33045d831ec128e0b7b079d820d41aa20f4905828372470120a509da2c2e4c3fc617e3055982b747942086704b38274c11b6083b07198251c1c8e0835058283652748b092506d283e9410ca0cd5125c89814143a0e1d04ef82cb410ea0e5f066783dfc105e3b8585ca8364c13fe0b6f049f8f1441ce20e15178283a4c1326348506d582eac12e60b73073985fcc14b617eb1a148267414a534858400820f4181a0a0d07c1832841e4220909782c37b43fd60a1b04b9827cc1b560aab06068283417b20bc49282c354411760cbb046d82b6c1af60afb071483d224c0b273906a883c443fc20acf040083004172a083d061e82e4c171a36f11acc83d241af60b7b07bd8236c15b609db06b385f9c190e0c67076d83b9c3fba0add074e82ccc1ca60ab305f185f8c1c460d83063e82a8c137a09b90488835e41dfa0b03078083c141e8209df0596821d456420e35074688ae4116a0cb51e3c839a412d20d69054783a3c1a2a0c850bfc83f641056097306a54f1e610020b95041e82ffc3ffe0e010739835cc1ee60ef304b982dcc11e609f30605836ac18560f6b07cd83b2c11360d0d04168218c11720e3d075083454190a17f906cc835ba45730ccd0606825ac16e60baa925cc2fb44e720acf13ac82cb410ea0ccf07bf8d8e24e730c01045d82aec1d7608db04ed82f6c1f760d7b073d8239c1e921fdd07e48f4c412113639840083004187a0b9305c6835443fc20acf1acc89d641e9217ed06bd82dec1ef60e5f0417824fc11b60adb04ed8ad641ace17e7063383b6c3fba0add074e83e7415660be30bf18388c1b060c7d066682a8c1cd6096b0488825cc16e60f01073982eac1e820e010650838324eb336f104ef4ed66117217f895acc20041802083d061e82e4c171a0ef5045a832d413fe0acf1e288d6641e920d7b05bd83dec11b60adb04ed8359c2fce0c67076d83b9c3fba0add07ce82acc17c617e3063e826f415460efd04888c2841c79359986e4830a41c221fdd1ab883d9c7b120908974cc2aec1ece39c0934cc2e4c171a08bb065d83aec11b60adb05ed835ec10ce1fe707a383d2415ba0e530559826cc17c6083505f282a8a4633280916988257c4a3135199e3083d224a333e191c684e466187a094307a1826f242330a4105da4f866159e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce7064b8209c1a2e39529ee9c2e4c1ef608fb04ed820ec1dce099716208c34a7da70b9307a482dec1ef608fb056d8276c10760c6707738265c588217e3148e88a0261a728a10ff14834e18022f931e494bd4e18020d7b07bd8236c13b608bb05e383b6c1aa20a8d052083c0272a70c8d0bf18a474484521539a8c822ea7ca709bb041d82c5a6ca709730bf94994e10020b950542833a41fb20a39042c832841c022e9307398248c10fa0973064d4be4e19520f4905bd82b6c10f63d3099c9c20f41b2609c305e1828fc2fbe0f3505968253453420fcc9f49c35d41c792e938400820f410b20c5910484aa4e1c020c0b1149c25cc1ce53c938bff8333c105e09d706fb82c7c177e0e7f072f83dfc13fe086f05b78a98c6a2609df070e8a08c45453513840083004172a0b8d077a8bb8c49460f4906bd83dec11b609db071d822ec18f60d67050b83b6c1aa209090bee83c441da20841072e83c04567a0b1107a082e441b5e09b9061f8e914190a0d99050a8c28c4b460e009771c2224107a0d9305f6828745986093f1e288236c1af60f49049482144187e087518b6836ac1756097305b982a2c1a360e9b052d85fac1b120a3106ce825b414260e130529838f41d260c5904d18280a54c7083d06c188a8c69860bed070e8287411b609df1e28835ec1f060b8307a4838f410a20d1b061f825cc165a087506d58d2124b47088904f48ec8c19420811041c836244cba0d4a9351c30f42fc61fe307318e7a2454724a307a4835ec11b634c29251c26a4132225c29451cb104191930a386b983dcc16e608f3061583b2c76b13b2384f4832d4194208391ae1826025a470b7305f94d48e1c020cb5065082c3252470f211891c29d41a192123840082cb410ea316d1ece83432744709db07734a88e2fc61fe31111c228c1e462c2384e98318c13792423844182bd27047099107a44a08e1c3a2c4106738b0845f8708db06b34df0e1002083d061a828d4153e0b2d115c4f70e13020a391ae1cc7b417e525c3860085f741ace0f6704738236c13b60bdb07ad839ec1d760f010484821041aa12cc3845d8f50a69870b93050b85f8c3fc62b9104d482acc1c5a0f49056e82dec15b60c6699a1c2bd4110617e29ea1c333c4f06394310214950e11b60f5a9ca1c2e4c3ffe096506b28347c146e0ecf0432820d4548709471bba82d1a4487085118aa4f10e1ef608fb04ed820ec1dce09971c8c8a47240871fff0417837fc78fa0eb693c1c2e543ffe29831b01822941e3e0dff075b821bc68fa0d5094c1c2004107a1fff07c182e0c127e3c5104eb837dc1e3e0dff075b8397c1efe09ff06a88d1f41c7a0f110ff089ff410de0d1b058d8226c1b4a097305b9827cc16de0df30ff983bcc543a0e010790825d459f936039e288f00c61d93a0384a382e9c1ace3a6d041a4f00e1aa20f110ff083c7c1bfe347d049f821bc49fa0e5f04eb8eff24ffb28bd06004eff610020c0106fb830fc10ea316d06d582eac12e60b73073985fcc17e62a1d070083d041e422cfd05b7836944ada3654967ec216412e20bc0927ec3004172a085105c8831441e92315507bd8369413b60edb078082204122209d706fb8397c1e5e0daf05b78ce747cfb080106a58332c12e609f30739821ac783a0e009e3ec21946a592c7d9e30831ea68fb0c0105c982e341f4a256d07a489bd462aa25b506bd82dec11f608db056d820ec1c760c7b04a382e9c1ace0c6704cb8382410820b110772820d4797a0e5304d98bd32797b0b9304e982b74114633490ff14a2f64ada0f4906bd8236c1b760c7b07048210415612b3d860083e441b2233509e9ec2e24109208c9120e824941b4a0fa5043282f541bfe30ed06a8834445b3a0e110614820bc10de083d0bff89b7413ae0df7061f839fc1cbe0ccf07bf827fc143a0e1d1e288277c165a087507c182e0c53bb3485071e836ac12e60d1a976ec23cc13160d88936ec300474ba0d91078083d6c11b60d67050b8bd7249bb0c3d05c982e3415ba0e5305598e2425ebb08890bff8275c1bee0b1f05df830fc1cfe0a1d070e82f7478a209df072e8e91462da0d8906d58997612e60a8a9d2ec2e542ffe0c3f073f83cbc1b5e0b6f050e83874150a0ce906cc8f14413be0fd918b68ee76199609f304354ce76150a0ce91a0e4f676196a329096cec3004172a17ff06a88344417220c51179a87f841c220c29078083d6c1db608db04ed8359c142e0e97148e8360c1cfe082f0797836bc16de086f05ee838b41b3208e50542833a417c60fd9071189872523b0c3d05c987f8c2fc60a6304b1897a24c3b097914f682d2a543b0ca104f4838c413013c1d8790825d41219341d86cc83f62483b38d1053987ffc43da3155075b4ffb6187a0b931c8c87f8c2fc60a6304de82c8c1efa09d3079c8325c73db08db0ffd4a7b616e60dca98f6c2dcc169521ed85c9883b461da0d51123a83724105208db07048219c1cf60add04ed826cc168e08349876c7ffc1d6d20ed8fff83adc74d208db123a49db618020d7b046d822ec18f60d510584820845be9256d85c4832a478d9296d879a8c5b6165a087506064f9b6187a0b930ff1882b42fc53a6d85c982e342fba25cd05ee4f1b617fe224d077f82e4c171a38d1053989d3440ea0a1d046d83d6c799a09a906008214413220f0111568382410820d51065d83aec13760adb05ed820ec1f4e08e7058b8c2b2455b0a7b073d82b6c13b60fa707b38245c615b26e105ee482b61c6609d3040a8318c1e4609bc9d96c2e4c1b520ab3041a838cc13a52d2d85cc830e26a5b0bff0bff8de34171235cd043f831fc7b9a0d51065482644685a08db07ad8339c72322a149a16c300418f636d507048e464108209e717e6c3c0410760fda93e6c325c1d2e08db04ed8d5d46da93dcd845d8a1d47ee935cd86548e7324b9b093310c84e73617260b8d112689d3411b60ce7064b8e40440ea0a1d183a8dd34799b0d5315b08385c1a2e2a21056d82f6c1f4e08e717a6c297417b9374d9c8c8c6524e9b0c0105c6838ec1176) (ReplayFast.packedGroup 6 0x3aa7840e8323a554f0f81057c4ca9e1b220f009153c260c13793ca79c5383802594f0c8506cc830e2494f229307004e29e107a0e730779825cc13e60dab044d89c9e161a0d0d045a831d41c79232786738279c7f8e08db041d8368411760fdb14ba8f4f27c4f0c3d07018338c137a097d1c634a89e196a0b0c9913c265c107608fa9e13c30041eb60c9707808e4041c2217e31f29835427f8f0c0106738279c11b6083b045d83f6c1e022c611ed44b71e1af60c971f958e4041b4a3b3298e3c2e54190a2d2c9f63c30041e022c611363c24441aa13ac785d482ec413e132c785ca832141f320c389663c2cb417bd34c785b982a6a498f0b2d14914e31e17ca0bf89463c2004164208a107004fd1e172626a306b18274a4e8f2bb1061e4ed1e17520df095a3c30041f42096107804f51e13622d4785d4827c26a8f0c0105d0839841e012947841e8364c4d0e3a0707618370c19ee1fef045f8876c49760f6104708368458c20cdf07ad8336c1db608db056d8276c19f60d67050b83b1c164e0f7b049383a5c2fba1fdd1c60839744d760e9d042e83c446725268786c183c7c650d2a8786d288eca650f0b931f83832741aee0c490fee8876c6576335b04e28a2aa7e0f0b9305fb8876c49760f61163083d6c1db608db04ed8359c142e17dd0fee8ad842fc626bb055982e2470c126079ee582e4a740f0c011d9d893ec11a20cd105688352416920af706808292410ee0da50684831ec1cf608db04ed834ec170e0c9705a383d9c122e17dd0fee8ebec17260c25041a832cc4df7093304e94ebee172609b3078a8274c14a20a33071682f8a49f70c0105c98876c65763a7b04b28359418de0da5041a8251c168e0f47046d8276c17b60f5b073d83aec58c20d51078482c2410820f7107804e9ee49760f6104708368458c20f5b066d83b6c11b60adb04ed833ec128e0ba706b38285c16760ec7059383dec124e0e970fee8ad84718226bb05c48217470c225e106d282dba4d77339b056a836946d1532bb85c9832741cde1fdd06d28cd6a49773c7d1b9d8ce2c6e561fdd06d28bcee18522b9a9b9dcce6c1b4a36b29d9dc2004107a09c51ced830d4146a0e35053b83dbc133e085f10ed88eac1a4208e106d08b184113e0f5b066d83b6c11b60adb04ed833ec1ace0a17076382c9c1ef60927074b85f743fba38c1072e83a74153e0b2d1dd08e10273b7301b1a4d8ffac43b70b9305c683e9466b617dd0fee82a745cb6084907a98b9ac128e0d4705a38236c15b609db07ad83e9c1cf62c61052e832c41e11335b86008359c1ece08e7046d8276c17b60f5b073d83aec58c22caa972dc2e4c6736338b04f285f743fba0c29062e8ae6c58c20f5b076d8236c13b60947050b83a5c106a2b6104d98274a57373aa512ba4ce6e699617dd0fee8966c58c22f4a92cdc2e4c1eb60edb046d8276c128e0a1707bd83a5c56c20f49066e836a413a62c9b8499820d269370c0105c98234419a20ad106a482d2415ee0a4907db83e941a120c7b053d839ec11b60adb04ed8219c192e0d870ff382d1c1ece09170bee87f74483609d304d983d74106a0ee5126e4906e172609330619823126037094505fb8ffae17263a6b07b0823841b422c6107ad8336c1db608db056d8276c19f6094706b38285c1d8e0b2707bd8249c1d2e17dd0fee8ad84153a0e5d10b5821241192085d1c608333c13ae0df705df824fc13be3c510417830fc165a17ed18b6821d4770a0dab132e89a8242d728ab13958b9ae1726096506b2820d274d70c0105c988eac12ca0d650424839245156083505a383d1c13b60bdb073d83aec1e120b0906a8821046ae123ab96d5831246e552dab860082e4c5156276d1f95832743fba0d6707b38239c11b609db05ed83d6c1cf60ebb1655c3c2416120d5104208bcaa51570ad5043283efc6d153f2b92b683d225e57082107804dcae1712314a9395c2e4c44c2274a9595c3e747641332b87b08e50a46570c010468833441a920af7068083e2414920bb7043283d84784a0f09063d829ec1cf6097b046d82b6c13b60bdb069d8339c192e0a4705a38281c72323e6d148e820d41672090505284f72e18f60e7b046d8276c192e0f67048b881842fb93ecb861e82e343fba0b67056d8331c154e08ed07b6823f4176934cb86b38236c1eb60d7b163083d241952393297a5c95b44eda0f4893a5c2e4c171a0a61163083d6c11b60dbb05d382ac414ba093310854c52e67161fdd06148ae2a5c970b9307ad83b6c1fb608db04ed820ec1ace0a1704f385f743fba2c411c3082acc2fc53f8b99c587f7418522b8b1dc5c238413bd2b8b939c8354267170d6707b38239c11b609db05ed83d6c1cf60ebb16308a5d449a209089b45c2ffc47660a090ff883bfc187a0b930bff87ffc171a257310858204c18260b3d04a9829fc156e0a61163083d6c11b608c7065382e9c1ace0bb50fee833b414b9210b98768298458c20f5b066d83b6c1bb608db056d8276c17b60e3b077d83c1c118e0ca705d38359c2fce0a17078b8319c1ef608a715b08b7ca7be70d830ff14b7ce2ffe36f3073f497ce187a08a3069982f8c3fc60a7d0701826f26de717dd0fee82e4c171a3c2105b2839241ea60cd314798297271e708b5071e4a3ce187a0b8d07d682b747ae60e2d0bf182f8c18fa0aa3054c82be27ae70b8d05888f6cc73652573860082e4c2ffe1fff0470821841ac20a37079b822dc156e0f0107ad83b6c1fb608db04ed820ec1ace0a1707bd83a5c13ce17dd0fee83d2458820cdd186948ece1e3e36b29ed9c30f41e461fe304be83be273670c0105c683c4c42320cec9f59c2f046ca60d4a9b59c2e4c17fe17ff05c68eccc1afe0d53043f8ad841c2e0d17151082b6c17b60fa7047385f7443220bdc9d99c2ffc4a660efe9999c30041af62f53046d82f1c5ae1253386ff8b8ca72670d67046d835ec49460f489f19c94041e352e3390698c3b26c672c3307a4835ec11b60d67050b8fb4c2fb92c33861e82dc4155217dd06b383d9c11ce08db04ed82f6c158e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94706b383f6c13220ea904d482cb41e02083505ee824441eca0e9d062b83d3456ee0e789bbfc30f417fe17ff1d278bc7c1a5a351f067382b9c1dce09e7046d82b6c13b6083b061d831ec3ff60f0704a385f9c1676087b05fd8321c182e085707bd82c1c1d2e0fdb071c8e40413320b0317358b6fc1a7e0dad075f4b6fe18020bff1c68832b41b5a0cff077b83d3c103e0c5f055f825fc1afe083f13ef8d0fc12520f9104d78fcfc112a0ed904808bd9a7e7f083507b28300411120b95041e82ffc1842339f078082cbc110208851d4f825e414220d891b8082a2c13160a7504b9823cc1b560f1b1c7983032687f0f4904648df7c120a083505f282ae410ea21de9befc943c180127df8600831d446be0f4904648d77c17ca29de9aefc3004157221df14efc20d4120a250e90efc200418020b9505ff8235410520bc904f283ebc18420f0105288220416820f59068282cd412de3ee70606834941e1e0dab134b8929a46bf0b9506c982e4c17fe092907c883d8c135e0ba3078883aa41352083507b28ce7c165e088516cf825e413960973041583a6c14b60c05050182c5411260a5306d98374c13a5339f85c68b79c2fca0ca296cfc222414220d89054583a2c12e60b7306d583dac181a084d05e64ea7e1002083d04e58372c12e60b7307398346c17560e01071e829d4116a0c0c978fc8c7c3fc20d51045d8236c19ce351e918fce3bc535e391f1a8fc23fc17fe2eb69c8fc3004172a0ce707738279c465e08db04ed820ec11761ffb04a38359c1d2e0fdb06a8838e472020c21173583c0478fa2f35048889c3c1d5209a9041a82f741eca0e9d1be18333c1bee0c3f06d78323c1e5e0b2d0442821d455df097904e58372c12e60b73073982eac419d38ef860082e5417fe17ff043f831fc16ee094f06f782e7c1a7e26771ee68f1f419ce0ee704f388cbc1aa22f3505878236c13b6083b055782f7c4e1e0947074b83f6c165a099107548e4041e020835048883d941c5e088504bc8272c1b96097305b9839cc175625af94638c48c57cd29af85ff83afc736e0a7306738bf0c511d26af8600830f417fe232f04de8e46416060c1f071c8fd3c3ff60c07046d8276c1eb60d7b055d83d241aa20e11195348cbe18020ce707738279c11b609db041d822ec128e0f7b074b83f6c1aa2390107c8836445cd63f809e17c339c1dce08db04ed8359c1d2e390119e0480be187a0bff18e78236c1eb60d7b06738e6dc137a391905818307c1c723c4119528301a639f0c3d045d87fec128e0d6705f3838e4160609bd06618279c14e62375041d8b9ac511e33349867ce59c172920cf9463834327e9f0c3d05c98380c12060b03071c87fec180e08db04ed8325c1f2e0b4707b38e4041d5209a9041a82f741b6626fa9d27c30041726210f1c878fc3c791e0ce707738279c11b609db041d822ec3ff6094706b383dec1d2e0fdb06a8838e472020c2117358a23c1e0233c1070883d241d5209a9041a82f7412663161060e8277a791f0c3d05ff826f472320d43076f4a23e17260c9d054e82f727e1f0bff06bf8230c15bd270f86008339c15ce08db056d87fec16760e391287c308414a1390f85ff836b4135a0ede9087c2ffc2ffe0c7f04618237a4c1f0c0106a88384469cd320f8600830f417260b8d16bb8208c60ea09e31c8c8f7341dc60ce705738279c1aa208db056d820ec188208f9071d8251c2fce0c6707ed83c0416222e6b055182e4413220c49072985ffc76ee0e7e967bc36ac1cd60c0d15f382d341ae60ecd05b98bdde12960c2b06ac8301276ef0add1f484adde1ad609f307e548dde698e087c9ebbc3aa41e912d77919b8236c1eb60d7b04338339c192e39011cdb889dc4cef0bff0bff821fc72320c7e913bc300417fe21b7068c83c0417220991077f830f41726391906d68308c1da608d305f18345c4e220bdb0473896de15ba0bdc9cdbc2ffc197e3919075f486de17fe36b7175bce4641dfd36b78600830f417260bff061182b4c1da60d7f06d682f8c1c2e0b17056d820ec13f609bb06a8831041d320f0106888e08a466f0bff0bff838ec11760c4704a38359c142e3a3706bf821fc14e60dad15b04e8de2ffe359707248252417122437176b839fa486f0c3d05c9834645ece0cdb076d83f6c1d5209a9056d8276c10760857074b8279c720209bd041a8380c12060de506d98274a5daf20d71d6b8ce5c6aad3ad786008c35c1d2e09db076d83aa4106a09dd06a883104506930d79c808ed5a41af0c0114ab8d55c18822b571dabc3aa410692b5786008e4041d2e09db076d8a0d26aaf0bff06a88e55e1b5a0efe94abc3004187a0b93076a82354132209a906ee824cc102a0e1907808336c1db60fdb056d8276c10760857074b8279c13a609bd07018240c1b653397860082e3418820b7905884d65e612e307492cbc346c1136097304f9836ac1de62be6974bc2b6c152d36979273830024d2f0b95053a82c841a1a0dab07d5825cc15e60a8b06458f51c4cc1309785c985ffc12863919057383b9c13ce0adb04ed820ec182e0f7b074b83f6c72022e6b1d0b83d24193a0a9d069f836b417b93a17862485ffc582e0d511e0bc36b41cfd2c1786008310410520f01041a8ef9c17260eb305718f1041b2208e29df3c254417c52be7840083804518e2a269ef3c34441bf12de786008254413220f91078083ae41c3209f89f73c30041c120821052883c141eb208f09973c322c15e60faa9e73c2e2414a12ce785798322a69cf0c211273c3c0414a20cdb056d82cea41cf0c3d05c68dd9a5ecf283506004dd9e1eb60fdb046d820ec2fce0a1704f382a8c137a0c6306f14e59e12f20e790442832e242cf083d05ff838f410860d1b04b98266a54cf0b95054283ba414713c67879a821d450cd346784b983c2a48cf080106508ca4250cf29dd041e4c19e11120b9505508ee9c1b120db116a34ee9e10020b9507d4827c41be20fb104e8838024b4f0bad04f64e69e594e0b9494d3c2e54150a0a39061c83ba415d22e929353c876c4975) (ReplayFast.packedGroup 6 0xabf06d6834daaa63088906c990b44f7a20b1d078e822741f260ddf0596948c410ca09a50487829bc10ea0c71077687fac1036097305b9836ac1ae625aea918c273cf8627cd104875f0c617fe1fff05508e29cb1c20dab07d5821ac12e60af304f98282c16d60d1b05cd8322c199674912b8882a441b9a0fcd063a8218a8fa326c707805ef46d5a25ad10444830fc105e0b2d043a82e94134a086f05b7831c4c3a228c70686836ac1f560973057982a2c1916469106c45874611120b95073983dcc12e608f307858262c1b120fa906e882bc2b5a3204306475ab4613b252d13e688323aa5a30c3f3168c2cb4972142d184288c3b2f9a30fa5154357346196a0c1107e882fa41de264d184c08b48c111578d1bc289634688a230ecb468c20f41ce60ef304b9827cc1a96089b19639bd4654ce0e3ca7a8ccb1c1c7977518400820f41ce60d1b1f4983802b6a30831060882ba47b85735184008919c1c020cb504865f546187a17e305f1831f4fb0175519d1183a5aaaa3695133288236c1ace425105ee5a546171a0de536288236c19ce203504038301c15b609db07d383d9c5e9966518673880d472320807060382b6c13b60a47048b8f9b284a30b9304a38b26c62c16c5184a38359c106a0bdd06f28c58288a30851061f5e146159a0b2d35c88c1d290a30f39059c82c641a323c80a028c325c1d2e08db04ed87fec1db60ee711ea59e4612ba0f32a3c8c30f414fa0c7d06995ae4614e67710a5c8c200411120b95055082a94714e58e106d582eac1f56086b04b982dcc15e609f305458292c12d60c8b066592a441b117e9185e8837c2bd230d73067982dcc15e6081b05f58969a8d230b9507928ee9ab5230d671bea83d9a95230fa904f8837c413a20dd10764833241c0209c138485d24610020b95041e8c71c658e0c853b08838029123087107005c246172a083d061c820e4150a0c19045a83ef41999771185df98442ae23080105ca829d41b9a0ec10560830e4e6230b5504f854c46cc227a110739835cc714e097305b982a841cd60f6b04e78fdd41aa20f110ff0837341bea0d4cb088c7ffcf0c268e1075b836b41f0a4a10bb08c28e41bd20e3cb308c32d411420b0cbd08c2004518e312307005284618020b952af0827644f9a3f751ae68a90c1aa20c8f0754826a41f2209910ff0820d41b5e0f653a308236c1eb60ce7101a83c047232080706038220412220adb04ed83cbc148e0f67048b8221417ba3e6d074e8251410ea58811577557861002088905ca895b4105e0c8f05508e29cb1c20dab05d583eac10d6097305b982bcc13e60a8b0525825ac19160ccb06c483ea413e20df104e8837441d920cc9070083334138208b5041c91e84183158e194918af9ad1c30b950fff8355410aa0a55075b836b41f0a676112b6820bc154a0c8eb3b0c3004172a09d91fba8d73454860d51064783c441d520ca904d483e4413221fe1079283294106a0daf05b7821bc1dca746107978236c1eb60b8706738205c406a0f011c8c8301c110209db07b38245c17ba17e3074e83a8ce0c20a2504cc83014b10225f0ba30c38ec6daa339707a197702f0c30e23075487ffcff420eb6b830c30f4172608b307818238aff430dad07c2986841e5e092323d083e44e84147a1840082e54107a082f12b682a14191e0aa505508e29cb3425a210700838f452460a59043596c84187159a184008280415d22be71dce828e2c3430b95061e83e44ba420daf05f187f8c1c066b210417895b4191e0aa505508e29c85420991349050a8618020b9306a8832a413220911078083d6c19b60ddb046d82b6c17b6094707c38305c1d0e0835047183b9411660a45061282dbc42463b9d1cd356c8613e60ccab590c30047eea391906a88279c1322091117e65748618020a17058b8236c10760f5b04dd8354413222f00b490c3004187a08bb065d8236c15b60f5b04838339c110e0f01075c826f41222089904fc5688610020d1b044d825cc13e60dab07798380452460a75106785fdae84335cd2c1087f8c6daa3775048b5608672320943067382b9c11b60adb050b8305c17c608e305998364c1e5e0c8f043a8348c14a60a5b072d825cc11e60dab07b98833afb832597071e577061002083d05ff85ffcc8020e693ba08307c1d7e0d7f063f99b04135a351f061e8339c11b61ffb05f3838e416060cc2b360c30f417260b8d2fa09fd0417123f4f04de8339c1dce3c2f046d8276c128e0ba706b382f9c1d2e39010754826a4106a0bdd049982974183a0cc2bfa0d2e046a3d5f419a8f9bd0619ce3f01179a5dd062ffe08c3212091904b2824341043f837bc4cee3dcd179a92e0286836c4122a05f506142e0b17046d820ec1eb60d7b04dd8f1028a833919101792e02b2830e4920a08277ce602738105969e602828317ff043f8235c4cee08df1ee69ce049b022cc6a320c5ffc1a5a0dad0556821fc11ae08df39c09ee02848317ff069f836b4535d6c41860082e4c2ffe0ed3043f836b414e62b61050b8245c162e08db04ed820ec1eb60d7b0603826ec1e920e3906a88308471697b818bff8e464782e4b81919789c3ae7030e4904a482e24eb0238d0bec0c2e4c171a0e33055153606155a2f34bac0c36b414e63c7d24c09e606d302202f061f5a60610a21fdea4c0c2b3411fe0c0105c98e4647eea0ce704f38354411b6083b0ff0826441d5209a906238251c1ace0fdb0780820d417ba0881048883a74126637c3040a825141bee5881840091c04116a081906258292c12e60b73073982eac1c020a7506868a31c191d4701840088ae4199a0a751253839aae6030801060082224172a17ff07708378417c20f57046b82b5c1b5a0a731c8c89abc7eea202f06738279c14ae0d5105ab89c3c11b6083b04c883aa413520b2d04a38359c1fb60f01041a82f7412220f65074e8315c1e9a088515bb829e2c803080106008222417fe17ff1bbf83b841bc20be107ab8235c15ae0ed71c8c8230c1b5a0a7306738279c1aae26af1fba880bc11b6083b06a882d5c4e1e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b5079a829341c9a6e992e8c825cc18720e7305458346c1c020a59136051666d3320c3915339f262d3330d4b05a5825cc16e6775106e58248c55415e9987bf94462dd33090b07858272c1b560d0d0486839341e6a4719053c52a661112083d06c9839941f865118be4cc200411120b95041e8364c18060dc12604838041c7a2cc1073983dcc13860fc304b9823cc1e1609cb04c5965c41b120a11288451c66172a0955047283394e2314b19844482e54175209f1069482ca41b995d1985ca82d2c11960b7305798342c1b960c8b053c8255411ca71198698837c2a2335bf1234491fa4e9d20cb506508304415d2090d051c8352c1696097305b9831ac17e6096b070d82a6c13020889041e8364cd0320d1d044e8233412460e75071e5a066131a0889041e8364c2ffe0e753084838f41246087d046683b2417a60b9ca3f4c200411120b9506c98346c16360f1b2604825cc16e608f3079083c2c1a9609cb04258262c1d960e5b061c8c71c1b8209c10760832e4121a0d0d079a829341c9a0a7904aa83e5419ca0ae504f893624f9d20d89052982d7411517ce985ff87ffc149e0d9f3af85d3a6177e44e8aa74c21c412ea0eeca274d71a4a0127a6906908919c1ce60d7307b9825cc16e608f306a58272c1cd6084b04c5829ac131a0c8f056783efcc752083d05ff87ffc143a3c5126c4830fc12be0f1f05fb83adc11fe0eff060695f24de8248f1073a89bd4d2520e3d06bd8248c11b60b4d045d87f841aa17a69841e82c341a1a08b5071e9dd441806097306a5830e2b8d34f49069082a8448ce1ff505fa839cc1ae60f730679825cc16e608f305798352c13960b2b07358212c1856081b04c5829ac1a56098d2ae4976a4191e0acf31d4c257c3ffe5f49075b576a618020bff0fff8323c187e095f056783efc1e3e0bf7075b823fc1dfe48f137a095f244dea692906bd82dec1ef608fb046d82b6c13b6083b045d8261c2fce087b076d8265c1aa22243148e87f841e220c5105c883ac452ea0bf106d7823c41e0209c5062083114ae520be33e94977c457215729841e830f41d460e2d07018e80c137a0c1506de830141f320e3cbe94c2f8cfaa20e232f38823341d8a0c6d0536821bc19d20d44b494c2224172a0b9307a482324a7920d89046d822ec1df6098704a38359c2fce0d97123a835441d62317505f887f8418520e11041483c44523a0bdd041a839741eba0e2d060a822a413a60be304aa91e441c465e71064c825e41d8a0ce9043755f261b4a0fa505b7821bc19d2265307ec8384c5d2553c9860083d6c192e3c41055d8276c1cf6233514ca557269b127e8930e4517261ace08e7046d82f6c1eb60d7b075d8f102c3930c8f05678257c9712618922c4923c4187e0b930fff9d3242fba1fdd07ae821741f3a0f49047d97d24107608b704cb8274ae9930d6704738236c17b60f5b06bd83c9c1d760f4907d69262410ba08b11f6557d2617fe2947077f53d2610020889041e93224871208b5079a83134149a0e4d04fa838f4f0920d4b05a5825cc16e60e730bf982a2c159609eb0ff583a6c14b60d0b05c58372c18b60d5b070082eb414b25a4906c4829c417820f29077656926172a0d930672825e414f20ce9065c824c41a2609c907aa83f4c14a60c9306d18280af09308010444820f4187229a7052c8200c1c025e9106b9833cc16e60af305858206c17d60d7105d682ca415d94b8985ff87ffc126e2947071f50e26107a090d1f3e839d4dea14d89864782874127d5589ba3897cc2cb133d4705ca5162617fe1fff075f8a51c166d49898fff83adc14c23c40b0c4c7ffcd3e20bd6bf44c2ffc3ffe0d8f04778307c146e2947060751a261002083d06d5821ac12e609f307398346c199624673a7857226b2e20d88b644c2ea4be114c89840082224172a6f0906a58232c12e60af3073982a2c19160e012cb88fb54be130fa906c45bc261002088905ca820f454ce0c39071e829641cea0803196383804121a0e7307b983cd4149a0e4d04b9823ccbd2209cb04c583b2c17620cb906c49442619ca0a78b084c20f419420c1105748243414720e7506a582d2c1c7a097305b98248c18d60bf304b582a6c10fa098d04c0839b411994c0984008346c1136097304f98352c1de62467070082ba4147150098400820f415420b0d0686822d4eea2097306a5830e418060dc13ee056fc6b5e20aa11233839cc12e60dab04af82b3c8be15df1872e83bb2dbe32075163e82c22ebe30abf069b8e81c121d45f18fff83adc83e23074b4f8c2ffc13ee3a0704db547c63fba085d07a4507c6bde23a07064757bc6191e0a1d1e288c5b2ede366f1079755bc63ffa082cb378c2e54150a0c3f2d78c2004107a0b2d1c53963c41b56086b04b9827cc1a360ccb3a78ca99c18720a39071e82ba451c158f184008931c6a4548f1849482e24be6150f187d488752c1e32b612078c30f4171a3890afb8c2f8c1c061fe2a7b8c30041f820e51078091dc617020e28bdb8c2e4c15ba09d3174b8319ae6e30b93050b8345c11b60bdb043383d1c40294d7185458262c12e608f306a583c6ce92159719d6382e52d2e30f0b0645825cc15e60e73068d8232ce9215e71861e82e4c171a3408bb38c2ffc3ffe3901053983a5c196e0f0f04ed83b6c58c15271963083d6c11b609a91d01571c61b4a0fa504328da2ae8e358712c68551c611b60a3ab238c279c523944719aa38c20472315871844482e5417fe0b2d1c5398b444e4a25af06d582eac1f56097305b982bcc15160acb05c58292c1b960c8b06c491a441f5248b1049282954194a40b1077f8c3b410020b93047f82dbc10de082f044a8d51c1eb60edb07ed8236c13b6083b04a38359c142e0e9704f3820d4723209a906f283b943fc60bdd04e98839c1e5e0e23074e836f4142230cf04e482a04103148b18400837c413a260b19f6a8380281630bff053983bfabe6308ff3c688249413aa0bd52a9882ffc72ae30ecad98c2ffc3ffe6331065b822b41c6d633185ff836b4195a083eae98c2ffc3ffe) (ReplayFast.packedGroup 6 0x8853672822d41bea0e3d05d18357410596ce5841e8303418ea0e3d04918b3da89cb0d3105d882bc2b1cb09a505d282dbce1cb086f05df830fc52da0bad043a97192decb0b9505ff87ffc1b06080d0bfa8375c17ee0eb705df830fc1bfe0acf04af83bfc11fe40b106d69f994134a0ba505b7821bc82ca0ba906d882bc418620bad29325059618e261d0bf32dae14d28a17e3071183a8c1e220ccd041683a741cba0bdd06b38ddd41ecd526584d282e9416de086f2e32c31c41dda4c6586ae98742e8cb08bb065d83aec137608db056d82f6c10760d7b043387f9c11ce0b172bd283d22df4b1fe1050882efc8f4957a5842e99e9649ba0bdca3d2c2224172a0d89049482ea4105e0bff0bff87ffc1bae0f1f05fb83adc1bfe0e7f056783efc12be0eff047f836b41aa208bb1ee68236c15aa09a505d2835ec16de086f07a4836c415e20ed106188941410ba093ea952c37dc1efe42a584ff9f2961002083d05ff87ffc1e5e0eb7058f82efc187e0eff07c282cb4864a6b25041782e0c1f060e3d068d8226c12e609f306d583bcc1c020cb537fc5ac96100208893a928284418225704a192c2004714e5525070083044ea4b09d9329255496ede2082eb292c3cbc107a0d9305ff85ffc3ffe5e8504e18388c1a4609233f62823a417720db906eb827fc1e3e0bf7075b82c7c177e0c3f06ff839fc159e0fbf04af83bfc11fe40b10596836b4f3f20c7520129a5141b060f432238923c48a814025840082e54107a0d930fff82694174a0b6f043782fa41c020e7306b983dcc714e097305b9823cc2ffa09fd0785836ac1c160c2b07b58396c141a0a5307c68245496320bcd0ffc82a42fd8b0b1f276282cb4187d4ec58400989141c020e7306b983dcc1de6097305b9823cc13e60b2b06d58216c1956098b072d8226c61da5d4504d282e9411120b95041e8364c13fe0bbf061f82dbc10de0e3d05298e29c18ea09150549823942ffa0a0d05e283cd41b62091306c48374416895d4585ff85ffc1bae0bf7073f82b3c12be0eff053995912d28b1fe3050b8245c162e08db04ed820ec1eb60c0704dd8d51c5aa9564585ff827fc187e0dff077f823fc714e0dad35c28f7cac48b0bff0bff87ffc196a4d7906eb827fc1e3e0bf7075b82efc1bfe0e7f056783efc12be0eff047f902c41b5a6d8535c287f8c1b066785a23883d0c91e25b85990790d02d70b0a17048b9ce1611b609db07ad8339c180e3547101a5b616111209a505d282dbc10de5cd107e8836c413020d89132e837caa30b0c01061e82da41ed20938af42dc014163e0801041e8364c9c0a408505e183f0c10a617df05969c21413960dcb05e583f2c12e60b730579827cc1ce60a8b04458246c1ad6723907005c216172a0e79072a831e2810b0801044482efc187e0b2d258295c161c020e7307b9825cc11e60f0b3d7c52c16196a430504b9836acdff14305844482a2c15960d89328282dcc11165970b282c2e542ffe0bf306e5825ac1c36098118678333410620ae505ce5781613b60edb1aa35381610020b95041e8364c19ca740504bc839e4110a0fc3065c82b2c1d960973047983c2c1ee64804ba02c200413960dcb04b982dcc1ce6088b2402d31e41c017005844482e5493f20a89074483ea49ff16ff9843a828329ff30801041e827fc1efe0c3f05969e7e4147a0c7526fc825cc1ce60e01065a931e465ce0a0ca6fcc3c2c18964c7906f883744103179f98400820f4aaf256f8a4fcc2004107a5af904ff82c7c177e0f7f061f955e4165a56f987008e29c177a2166bd7cc262cb9115af9861f82cb418ea0b1f040082224172a083d05df99de4141a0d0d065a827f41c020e7306b983dcc12e60b73047983c2c1ed6098b06c482ea413e20b290694820b2cef30801044482e541b560fab04b982bcc1ce60a8b0645838041b120a811da3535e613a264d1263c555e61002088905ca820f415021fe9071e8346c1e360973047983c2c13164c7906f882ea41b11567985ca82a14bab146799c5082832f4f308a904b983e2ad4f30df1253cc20c41c017279afb8830f2a4f30b9304e98318cc1e17c79861e82c0c190617e2a63cd43c417297479861e83bec130e0f450462833f41931687984449aee480f25c88a83cc21bc1d4a0b6ea03cc2004107a0a8b04c5825cc11e60d4b07b983c6c18722a673d6c5aee610020b950508833941f5209f106f882f44187e79b906a5825cc1ce64890a2dccf28413a579b98400820f41b260c3914d3827041c020e7306b983dcc19e668d104b982dcc11e60af304e58252c10360ecb072d82fac16b20cb905d682dd410060a7905768348c12ba0a52a25cc200411120b9505ff85ffc3ffe0acd229c9e0e41a960b4b07a5825cc16e608f3073982a2c18d60dcb04d5825ac1dd60e0104c683cb4cb120d890508833948bb209230774825e28a730b9505ff85ffc3ffe0c110574828e41a960b4b07a5825cc16e608f30545831ac12d60e1b0775826341e5a50f1391cc200411120b950bff8362417520df10740820c4169a0d4d069182e72f0730801044482e54107a0c39153391f641c020a5904e0996241c7a09f1078d83ea45db947d9844482ffc2ffe1fff073983dcc12e608f30755839ac15d6098b053583cb4131a5c8922ecc2224172a0a1107d4837c41d920bd104da8353283b30801041e83c2c191609730579839cc1a3608cb3a785eb6651c20e3cad6cc3004187a0b930fff82e341aee0cbf062482d4c166e0f5f14478359c16ce0f6704738236c15b609db05ed83d6c158e0ce7049d87f9c104e0ebb068b8ad1c588260f106a887f8c16220aa3048082904127a43598446828b415e95d59877a837dc1cbe08010444820f413fe4a590734835a4131e0c4f051c8352c169608cb04b982dcc15e60a8b06e58322cb9120b950508833941f714a598444820f41b264a99242c9816418220ae9051c82d2c16e60dcb063c83ee413860a65288c521661b260c53059f94462c0b3080104448364cbd320a6505f782a2413124689280491664121a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb95041e82d54e62a0a8b04b98352c1b560c3904868296471e5482d873983dcc12e608f307858262cbf9b73151f6a5bf3611120b930fff83adcfa9a09d93c0690b341ce60f730779825cc11e609f307858352c1316089b2cb89cc541b1262d106f8827c411920c3f06e8831c4ab12086f05b783d241dca0d7b047d8236c1076094705f38285c132e083537fa83254832a580ca166c20041c0268cd073a9cd441b560fab04b982bcc15160c8b36a65a336172a083d2da69b5341516098b04b9823cc1a960f1b071e837a49a9a0a3906389cc42b69b0c8b34b882bcc1b5e0fab109183144187d7d4d841799e14a0996d4dad26822229a9b088920a6931e4b2e20d89054583a2c9ae2097305b98352c1296664ca0a6c3c2c1916697104b982bcc1c9608cb3326c2d641071464d86c191e34d4995a4da63c97222d49b0801044487ffc1d6e504d041792a341a360f1b044d90a5412e608f304f982ec41e16098b0779920141b11504d861e82e4cd70a69450bf199634f94a0f2304519da34f0a9478d840087ffc14020eb704ba821c4852a7e952546820bcd70a458d2c4682cb4187e658dab8a99f528b1b08b5079a8859ca9aa0bad04b995a541e16081b1f6a82dcc1d167314a746c5f841801768d9aa383b6c1fb609db041d83a5c13ce2c22a546c20f417060f83071e58a3610020d1b078d8226c12e608f304f983c2c13160ef3398a9a9e2b11b08890506836ac1f560973057982a2c1916731506f899624862a0d89056498fd417060f8314335ac361112093f1e28828341b560fab04b982bcc15160c8b398a837c4cb120bd106c45e4361ace738507b35a4364b2e0dab07d5821ac19120ba904b982bcc13e6677905458392c16d60c8b0665820e460ce09f13a4882d6416520d29063a95bc2b81b0b2d1c5382cb4b1c262d107d58b39ccb11780dab3c83cbab01b083d393c82f8c15860b6306de93d441b5d7ff586738325c52396ff5861e82e4c3fc617e3045183c8c12c60a6304e99d544137973f5a2389bd04723163f58bff96ad4dd6a0d213b5a820bc1742354734a29ae141eb60cdb076d8376c1fb60e230bf18236c15b609db05ed820ec1d461ffb04c38311c128e0ba706b382cec1d2e0e8704f38a4747e8e0e7f061e82e4c171a0a51049482e24765a17dd05ee82fb4146609d3052e8265418c6086d06b682db4106a09bd1f36836f41e460b190662824e41c8a09990788827141bee09d7223a971d410e2083d06c9905d4178617df0596821d4179a0bc1291a823aa82eb0b9505df959d418aa09f11a3395352aceb0b95041e90a54fd2a0e3d05d683cbc1b5e569504428301462d20c1aae3ac2e541aaa0855061f836bc10ea5a34a23ac2e54a54a0d55042a83cbc1efe0bbf061f836bce4aa0b2d043a83014a86a082b065a919e28f6b0d7b05bd83dec11f608db056d8276c10760a17059d83b9c132e17e3148e8fd1cf94a0f4105285e6d61d16098b05b9823cc1956092b042283712836b0f010570951c41eb56eb585df99ad4ed6b082f05d2821bacd6b082f3c2a90ad41e5d5ab5861e82e4c10460bcf05d782e94d28942b584eb83dfc1bee082f2b9a82284518e0e7307b9825cc11e60c4b04e583b2c8daa086f05d29a5147eea0e2306a887f84619d573585ca820f42ffe703504928355410aa0f2511ba9a5147eea6b8533ea82dbc1cfe0e2306a885f8c187e40512d4887f841e220ea3059695e5453820daf05f6821d4c46a08b5065a8859ca86a17fd2d1ac21c4180a0bc10515948d611e6080ab11ac28341b560bab04b982dcc16d6096b3f32550d61002083d0700835ccd22a0b73051e8bddae06b086f05d29a5147eea0e2306a887f84cfaa3aa723ea90a92cfab6f41268a51f5610020a013aea825cc15160acb398a8fb5411160b7305258372c8daa30cebaeac2e541e160c4b04e591b5412f20b551f6a52756ee2a0c8eb8eac20041c0272550640825e2fdab099b06cd825cc15e60a8b06459cc5415e146d5841e82ef410315ad5840087ffc552609a0b96ac20f417fe0a43051e8310af9ab0add059c8e7b410cd4cd5850b8f18481a954d5841e827ac3fd60d1b071e82eb4ad2948d5850882e541f520bd13e2a50356ba422490bfaac30f4172608bb04dd8236c10765454b3aac2e4c142e0e17068b82c5c11b60adb05ed820ec1eb60d3b06bd83e9c1e8e08e704dd8ad1c7882083506a8820a41e922a2104c882f744bc2093312885795619c23f7511ba8a90c1aa2083504149e9561e9227cd04d483aa4c629725584008222418220a111e805f1561b3a0df104e48222c16e60b8aaa2ac339c192e0b1715115e156d28a3f7511ba8a90c1aa20cf906888f5dc10697f9585ca82214ef2a31f1053c5de5671c20b94abcac8cbc7e8d67958559894428f2b0b93060e9ea5410ba0f9d374a99654568e0f5b076d8236c13b60d67074b8ec842fb9659585c98f0bcc92a08510bee833748b7171958ff185f8c765a24dca0cac228c13a57e9584f5972541bd56e95972583d24568e3332ab4ac20f41bfa0bfd04f65ea563fba0d67046d83d6c19ce2b47324a58a56183a093ea14ac346c1e365c9584b9823cc1e16098b398a827c2c92b0c01061e8359c1ece08e722e48236c13b60bdb05638209c1a2e28a31ff885f8aee2b0f611e3e55c566a8e0edb07ed8276c10766b15874b991c2962b265d398ac2224d9120b94b18ad5544106943158400839cc15166515070053456d70a17e304b18ffb2ca2b088932c4837c41ba20d88b48ac39cc1ee6097304798312c13960ecb040c8c33adc2b6fa51c68820bcdeca30750fff8375c1d6e6a158539836b41bfe0bf7044482e54b1ca6be537f29d794e1ca0945078f830fc159e0fbf04af923c446ea0f490464836241752296d22725bf9611120d93068e82c74113a0a4f06cf94c441bbd6be5861e82e4c157a0ebd041182b4c1da60d3d247896e14d28975e584af82224172a083d078f830fc159e0fbf05b788dd47eea2a43247883d241aa208c9041483c441b120835060a83c541b5e) (ReplayFast.packedGroup 6 0xe17048b8345c162e7d41046d82b6c13b60bdb041d83d6c1af60ac706638209c11ce09bb06a88a704183a5d03078083ed41442088cae81c300412020a41347e5d40e18020c3d05c985ffc3ffe09d904619a00c1d7a0823061182b4c1da60af7069e83cf410fe08b715b0829a419c20a17048b96ad4d28a08db04ed82514134a0f5b06bd837ec180e36b7069c830841db20f912efe5a00ee0060f1f3efe5c00e180217ff0fff835dc1c9e0d3f059b829a419c2288f2d6c8359c11ce08db05ed83d6c1d76445d06a882e445e017dfda47e8e342bbfb17e3050b8236c1af63c2707a4597f6187a088328fe822ecbbda49fd846d82b1c15e951fd86a883844145a0f49057a8d24416f54efdbfaa89b1aedfb09db041d8da5c1d2e09e71fa356bf6171a0f4906bd83dec11f608db04ed820ec1c7608bb050b83b9c132e0d510ff185f8ca8ba0b10b47ec2bd4111948fd8600830f43ffe717d05b483da41b6e0b01045e820dc14d20ce1069c87fec100e0c0707038236c15b609db041d835ec158e0c97066382aec1ece0917051397ef41aa217e3153890d62e2fb0bf7393e821a418d20dd507a4835ec1ef608db04ed87fec142e0edb077387f8cfe3a639cb93ec7ffcb53a587d067083adaf8fb0a33052e571f617260b8d05519f6041466083505ee836a449b9587d8fff9367488ba729d075b96674134a0ba525de57ef6183a51f105c9830743fba2b2b0bee51ef61002088906e883f447a014bbda3ca8323cd47a0a17058b8236c10760f5b06bd826ec1aa21fe114e09335417da42bd058f8333c13ae0bbf06fb83dfc13fe0b6f0638824fc1cbe086f06189fb54172a0f2f061f836bce5aa08e5365e50af618020d9107c88fe02d97b0b95041e8364c142a0885286e934f412460d23319e825cc1e160af107aa9cc541d16098b06c582dcc11e609f305ad83c6c12b60e3d05298264c17466790b19ec20f411560d1b071e8264cfab94d3d841e99d7413265e3d04b982a2c1a367315071e82bc41c260ab50bf488ddc11155e3d841e83c2c13960af104bc9cc542fd27a3d84c5895541c796a3d85c987f8c2fc60e230751990f411b67bdd05f687f742fba0a3333ca590f618020c3d045d87fec178e21f106a8822346fe20c4105108220c1a720af5068283b641b8e083b0bfd5ef7610020b9506738325c7e8e545d2d2e827fc1bee0b1f06678397c1efe0bbf043782dbc1e5e0c3f049f836bc11ca0c310442831c4142a50dd33ae83a4c13264cdd04b983c2c13960af105d49cc54c3a271d507458330411820b7306158301299bb083d061e8364c17260d1b052d838f414a60dbd06e98b08aa1bb0889246a83bc48dda0d8907859cc541aba0c913d3c59d76107a5d5d057883c2cc2ba09730709822ac1a360e3d3eaec256417895d5d840082e541752731530e882a2c1d16097305b98272c195671d5066082f12c2bb080107858222c12e60b73045583cac178a0b45066082fa4b5a95a5d840082224172a0ee104f08378418ae0e5704ab8295c11ca0a153fca55176187a222305c95117618020c3d06b382d9c1ece08e7046d82b6c13b60bdb05638339c198e0827075d8345c3fc617e313a38307461da0d51153888022c73b0c3d059c83ce4f8f20f7d04de536763ffe092522ce9e4341d6d459d8fff83adcb33b0b9335c28a90c46ea3f7523ca85f8c1aa27a552f2a83acc160a0ea906148983cf9aa0bdcad4ed77b4afda7f1d314e5ca761c3a26073e4e58a76e93a7d4118765f27610ca0e1d12ba8d8cc1611749d8fff970741d6d649d861e82e34118e0bc7050b82234191a1fe305be830741f697f1d860082d8418c20f00a78ec2e4c171a0e2706938325c1b1a09d304b1824b2963b09f136a692242a63b0801068d83c6c1136429504b9823cc13e6087107858262c1de66d4d07005a476cbda0c0105fb9dfb412026c1d0bf18258cb83a521d072f83cbc105e0df7058f8333c1efe0bbf2b768277aa43b09611e20838b47ba60bdcae0ecf10ca5596c1d850b8385cfa8208db056d8ad1c1af60c97057d821441e927fed0514961b4db597fed85c99fdb417ba1fe52bb65dfb6532a0c00abf6c3d6c1db60fdb046d8276c10760a17358a5cfb61ace08e7046d82f6c1a2e7ff4aef6c22ec137608db041d82c5cffe965edbfaa9bfd4142e0e17046d82b6c1eb60d7b04838221c9d1a085105fb83d24c9da3c40ab76df2b499da5678a376c20041516098b04b9823cc1e160f730778830c4106279b5072c8380299db09ff25465d3b6187a0f7d064c593b618020be5068882e4418a20f01075c8aa9aa1db7aad37b68c3b281db0a21067a5fdb618020d8123b85bdb6a15a0ad532b6830faaedb0f5d04e959db618020d5105c8824441a223350a5b6c2e4c1eb60d7b064b8f1041e9209d3065d831744be60adb05cb595b6e4da616d34b69cfd4105d696da166821c4852a7e952ed6585b611120e7307b9825cc11e60f0b04c5965c4e62a0d8906f8827c41ba20c71283c5c9b6b0da7c6d046d82e44db597c6d87538359c142e17e337fa91ed41e920e2d3c36d0eb417b9586d84b183d742fc60a17070b8245c1a2e0b17046d82b6c13b60bdb041d83d6c1af60afb04d38239c13760f491e2093dc4875b17dd3ed6c217412395dad84ba9e4b2db5b0c0105c983d6c1af60c973ffa83c041e9209d3070b82c5c1c220c5d056d820ec15f609bb071482e04788156ad84b983c2cb2e146ad846d8285af55b092905c495622d55b5679069752ab611b60f5b1aa354ab66a8e3c40b156dcc547c667c2cbe56c346c1e36089b04b9823cc13e60f0b04c583bccb15b73153456dc2b4100148ad84ff942b2e15b6d4d3058542b61e3e40acb056cd51c548540ada74682efc8c9a6fcd0fff83adc12ea0871214a9fa54905a792d04179ae148a5a0c3f0596896bc1b560fab04b982bcc15160c8b2fe6514b6e7ea658cbc96c2224107a1fff2e069f0b47daa0f0b06459a5c412e60af30bf98282c3fd60fab0486822d41e6a0e3d05d682964a9d20bc1079483a42f85b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cad251992a3462da50ecbbd9c2e4c17120c5d051488684f6e15bb3853493a3417ee59b2b9d9c352c119609730579839cc15160c8b26d9c37c417a25e12aad9d4c7494660875254683432b3670b9521e995acc17da7eb3055282074e8657eb386478876c650e0b953b59c229410dd56b3a699837dcd5660f7f3c199af4ad5670b95049282294164a0bbf06479ef4c163e0f7f04ef92f4c187e086f05b78876c143a5e932f78836ac12e60a8b31998b1841eb60cdb076d8236c15b609db04a38359c2fce0a17063383a5ce32a3110b199c95b4d02622a504649a64c4d414d33840082224172a083d067882a94e8660aa123099a8cc16a20f51047b825dc1de20b2d07858322c12e60af3068d83eac951a2726b519c3dfc98654a3386d583eac12e60af3073982a2c19166c33b98a9a84a98670b1f35e95d0ce19de0e7705af8337c93a5783385ca8203c97a60c2f05429ef4c15de6fd3067782384a0256fd3877a8ca1c143a5e93077791a2452d97bd3abf68b184ffc56bd385df9274a97a75fe3163094f4e1eb646ad2d4950f4ea026479515a383d6cafda08db05d38359c142e1fe30bf198c4ca92549d3afc98285c1c2e0917068b82c5c11b60adb04ed82f6c10760f5b069d835ec158e086706738379c192e0afb04438269c11ce09bb3d29833c4d1a67d4132298348417da4612b469da54c3fba17dd16b083484568e575304d483d2410ba67532c0955d4e13527b52b3a9c20743fda0d5ebda9c3004187a0b9307a48344417ca0add0559832cc1f820f01047a829441f025e53057c83c8c140a22a6b4a9c2fb4eca60d2115a39604c90a6651304ef5794e18020d8107c082fe2eca75fe328098277c15426fe2bd29d514cbfc6501306a89f50453820bed3a2991a4c4dea0f490bf88f4f2e8a7605307075514e58c20c8eb229c2e4c3fba17dd046e83d745a81485387a482f94fb5a4f70b029c2e543fee0a85214957e4e3fc617e33d49833c4528e0bed070e828748b262c6107ad8336cafda5a93046d82b6c174e0d670bf38319cc62624dd18885164ebfc666e328c98277ad3270d5d118c8e9146b89519385ca97a4c83270f2f054294462bd270b8307c1830fc78a2087505968a19a8d270b8938f15ea4ed1260c8ead49c3b6c1fb609db041d83a5c13ce69e2a149c283c165a511905c183e0c78ce4d88aa49cad1c12c20fa1076d9dbf41fb56893b60983484ba262b4704b083e841eb60edb07ed95fb48f2a08db04ed820ec174e0d67074b8279c7e8e36973189c2e4c171a0b8921115744ef02609df32899184cfc266fe2b289d3f8cf55945138444839cc1ee60973047983c2c131673153f4883622fc275de325095784e10020889398a836241be26589253c5184ebbda73ed2bf69a472d4274b1d04005284e18020f49068882f941f8277e307c09f78ad8275fe333719404c88260aa104ef5104eb0267813840e8277ab0276fe304ef5a04e180251e3048096bf2a0270c01336182404f1c57fe3bea099b8abfc74efd2de15bf8eede24fe3a98e92a32efc717e331f18236c1e0e0af90702829441d720b3b056d8341ac7c70ce7064b9a78afbc741b506005778e1af60f7b047d8236c13b6083b050b83b9c132e69e38ff1951742fc571e3b971895b2a3c75dfd07a4835ec11b60a17337194b8a9dc7081d3e5692a34c5a166e3aef695fb49b023c4119138a47295c709253971c2b54b8e152e387a482dec1ef608fb056d8276c10760b3b07738265c89c73f4705285e38e187a75a324b187f8c2fc6088321b182124cec60c1d06da82a34178e0a2d24fe59d8e145a0af505638271c11b609db05d38359c14ce73a2a1b1d1e54cbfa0b8905c982e34145a09a9057a82b1c11b60ba706b39f08a92c70c01061e82e4c171a0a17070b8245c1a2e0b17046d82b6c13b60bdb041d83d6c1af60a8705c382b1c10ce0d8707d38211c104e08e704dd835441c220a41042083104151a0e1d060e9ce8c78820f4915109740c1d520ca905ee83a0c15066755052e96a0c15aa0c3323415ce8e17260b8d072483d4c19a60a5d05ee830b415b975a386009068c3fc60917058b8276c1076082704dd8223414820d50a0d1c3004187a0b9305c69e08cf24608bb065d82aec1d7609bb046d82b6c13b60bdb041d82a1c170e086706738325c110e0d870ff38211c104e0f47047382c5c191a088d0bf18387414820b7d06a082504137a0a633e3c83c0ca646096505b283d4c15f20aa2a991c2e4c9dfa52792f389f604b8fa0a33066a82f744a0a0aa933415e48e18020b9305c6835441c220a41048882234178e0fc704138236c15b609db06bd8219c1f4e1fe707b38245c2fc65c2307a49088e13527c23be3e82f72b8470b9305c6839241ea60a5d05ee838b449b9782385c983074191a0bc704138236c13b6086707b38245c2fba2a810bf15df0e18020f012efe83d6c8d5a5dc2ade1dfd541aa24cd5068887f8c2fc65dc304c896bf2bb870c0105c683c041eb60cdb076d83f6cafda08db056d8276c10760e3b045d82cec1d2e09e706a8951747e8e3ce7058859b0e18020c3d23ca9330c1e020f5b066d95fb411b60adb050b992741d8e3342a661d690c11760cbb055d83aec13767f552ef68236c15b609db05ed820ec150e0b8704338339c102e0c9704fd8361c3fce0847041383d1c11ce0b170ff185f8ce9da5e711fa389d1ce0c20e1d04c883004187a0b9305c696bf449ba0bdd0514828cc1f9209d3055183acc16fa083504468388412426682ad21c30041aa2099105c88288410420c212d7e9927410520d1106e4830a411b67a95054382e1c10ce0ce7070e99e0c111a0fc7041382b6c13b61fe707b38245ccf496783861e9760c3fc617e3153882df4198e09bd056d8318c16ce25b6aec1c30f417260b8d070b8245c1a2e0adb04ed82f6c1b0e0cc704238239c1f6a0bdd047e82bf415ba73710659826cccd075a832341c3a941c8a0ac4ad41c3194148a0e24a541c3004187a0b930bff82e3415a60ed3057b834f41e7a087f15b0829a4142e) (ReplayFast.packedGroup 6 0x347cb36dc3cc41a222327128283b7466914adb85ca9686c8b927d4137a09a56c124a08a50592895b410de0b6f10ed82874e1b6676d322d8854ae1b77b5b3c8d9196c13ca0f3107ad820d44a0a08db0708891d41f8a7478bdadc3004171a0f4906bd823ec11b6083b071d822ec130e0ba704cb8354462aa4e5b058882fc41882551ab4add1a4c4d4e0bed332d83d241af608db045d99db484b54e5b85c982e3414ba4d1ab32dd916c84b5465b8614831741aa22511065d8258c15b61fe720785096e13ae0f7f04ff8397c1bee0ccf058f93e6ac8b70c01061e82e4cceda0be5045d8236c158e4b6d072983d749e3a0d03207653e6e83260b94bbcdc368458c20f5b066d83b6c11b60adb04ed833ec128e0d670bf38285c1d8e0b27063383dec124e0e97183a82e54718231112b4d82494114a5d1b3bd9821bc17120f3104f2962ac1c51569bbd4d82e24e5c65d1abd4dc2e4c1e9224dd056e82f9413660835050482c7c528d5c9b90ed9b26eed6624baa64dc2e4c17fe1fff304d83c3c111e0a0f07eb829cc1d5a74eb21e95826e3ffe0eb71c878c1d414e67d1b2d8d824941b4a72e305c48fe2ab637335b0fee8ee2cdbe2276d06548bcec1e917d1b870e8277aba370f4906d4949c29a3709d307ae82f72aa370de5041a83f141e89791b861e82e4c4dea461b046d835ec10ce53c919a482b7415660be3063e89a6452ea21eca30dc22ec52ea2474ad0dc251c1e8e08db05ed83d6c1af60ebb16308f102b8370b950bff833c4154a781b073f9106e14d230ecbc0dd3a3413ae38d107df8257c1e3e0acf05fb8c3b417fe71eb06968e43cba625b3106d682a8419fe0ef707a78207c18be097f040e956cafbd7088905ca835cc1ee60b7304798212c1316731506c4838541b6208a8b8f5d02c4ec9672eb3c7582fb41bfe09df047f989ac17fe5aeb15a3958ac1dfd5aeb85ff8f0bce4560efeb975c2e4c17fe0b4f07a78233c171e0f8535359d3aeac56722b07218ad1c91d578eba535834841bfe776aa475c339c15ce0ee71e179bd0411b60adb04ed83074d2d5776bb5b58277c60ea0f851e17823fce4556b6b847f8277c17260c1d183a83e14e4566a6b067382b9c1dce6f4107218236c15b609db34b5c22ec1ace17e7050b8319c182e0f7b06a8962ac13520f9105ee8c5841ca60a33047182f8ad4d70f852e35529aea8d60d832135989ae1f0a3074a135cc1d41bfe5c6bb43982b7c9506562b15a3551ae60ea0f8506fb8397c13fe522b04ef8200418020dff2b158ad1ca35670ab059f83cfce4560ce7057383b9cde8208db056d8276c11760d670bf38285c18ce0f7b06a8962ac13220f910780832bc1102091107009a344145d51ab84008300417de17ef39158339c15ce0ee737a08236c15b609db045d8359c2fce0a17063383dec1aa258ab04c883e441e0208af0440824441c0268d10617562ae1e920d11061499e92e1570801060082e54f2560ec339158339c1dce3c2f046d8276c183a08bb07bd828fc1aa2698b0700822041d6a0f0106c8826441d5e0f49064283444b6a2092ebc95c2004180208ff39158f0bcc52a527331469a62c1c02749104408ca9c1b5d562b87ad83f6c11b6083b050b8279c56c2722b96209a1caa457080107a082804a596542b22158387c16fe434aaa15c33bc19be434aa215c30049b9617ef34398b10419ce0ee704f38236c13b6083b045d83dec1fb60f0115a39bd041aa20f110577838441eea0f49043883e44115e31c705cc8faca9b970c0121a583b0cd0e62c41067383b9c13ce08db04ed820ec11760d6707bd83a5c1fb65fbd07808ad1c147e0d51293983844638e0f4907c883abaa5970c0104448364c163a0f1d079f836fc16be687316208339c1dce09e7046d8276c107608bb07bd83f6c1e022b4737a0835441bbe0e1107ba83d2410e20eed07c887fac195e097306a58c71a86970dff36a59e52c13bd6d4b85ca82a1483b20b950542912e4d0f1794b847f83004d0e62c4107978339c13ce08db041d822ec1fb62b4723e85d92e17fe0ef505509612c130a0e8507c2833fc1dee0f4f040f8317c157e097f0597826bc103a4fe334b89a3449ae26c32ac25c333cac160e5f04ff83dfc1bee558b06c192a341a360f1b044d825cc11e609f307858262c1de6081d044482e54b2e24d8b054483a241f5268aca6c5cdd8454825bb2aac5c2c7c177e788b05f6837fce315698b873995ab48a25718b861e82e4cf55a728b04118288c56c20a17070b8236c15b60d7b044383d24d55a0be51ef35ca2e1002088905ca820f4bc1650ed0500832d4165a62d105868e29cd219788bb58582204196a608b06ff8ea9cff65608b86008ad84142e0d17046d82f6c1eb608e7078087f742fba0fc116b05ac2e187a0b93040e9f82c197a082305118ad84f55a0a17070b8345c11b60adb05ed835ec110e08e707a487f7414523de735565f82e1bfe5e0ba87682004165a5c0d1e535582e17fe0cff077b8207c18be0abf04bf903cc103a4fe304009a7cc1bb25e7304b983c2c18960dab0735977cca0120b2d300583704c55a3ed4b005c20041112083d070083dcc1de608f304f98262c14d6089b398a8263413e20df105d891ef4991271731b80577ce1002083d065a82a041bd2090d06f88300cf47a7314b4f9c2004107a0bff257982804196a4a3318b682434107e0c032d79905349a9a350136a656bce17fe0d99393952bce10025cf304e083704852a7e953c96573ce10020b9505ff838041ce6097307858352c14720c8504d7965c49dc60c51041f503ce84e6081d2f39825cc1e160c4b06a5839ac9fc60801044482e54107a0c39054282d541be20a811f6a838041ee608f304c5829acb2e24ee306c491ef4131a7173876483324183208b507de82332bce70e7305458346ce62a4a8d05ff928ccd15a212334b8820fce4e70c5104d7549ce1a964b1539d9509ce103a531d2546820e41a9608cb04b982bcc1ce60a8b0645962b2d0e70e5f06678275cc0e5507385969bfe2c0e709ff2dd98c3b2ff67))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4a47847f8257c9d1a0bf7056782074c88e17ff0fff839fcf0f60eb6b223d3a34dbf60dff047f830f43ffe658706c183d0c128638d105fb8257c159e09ff075b826f488e20ce7057383b9c91e208db056d8276c11760d670bf38285c18ce0f7b2c5583542cb0f17ff0fff9381c174a09a5061f82fdc12be0e7f0567827fc1d6e093f043782dbc165a087506389fc1c3fc64c8706908d51c8df64a3306869fa54a7a6458d29525321ebfc6710734099d19411920d51078883844ef860f4129528a31c98ca7deabf83c285c122e0d17058b8236c13b60bdb041d83d6c1a760d7b04d38239c1376354706a897f8c1e2242bd388383d2414a208c93c3683d041cba52a53ef58a31ae20f0929247898744518e52a5237d9fa548b194e0784af82fdc71a273fb0ff185f8c159e72070690922b2e40f7c07046d8251c1ace65fabe03d8f8c13fe0c3f0797902b4165a28c7045082c841ce60d7307b9833cc1de6097305b9823cc15e609f3048583c2c1b560e6b07b58206c13160beb044d9b852e7f71fff048b8276c180e518535c283adadbf71fff0436981eccdf60eb6b2fdc30f417261ffb0bf383ce4c73a0f7d057383b9c15b609db063383a5cb8fa08a307bc8c3a2cdf70bf73d7d51bee94665072bd7dc5ffc1bfe08ff04af839fc159e09ff061f82cb4e2f60d8322388e46491e20ce7057383b9c13ce08db056d8276c107608bb059d83dec1fb60d5107a490af414a21fe1068883d04ea4a0f2f1463822841ce60d7307b9833cc12e60b73047982bcc12160f0b06d583dac1036098b05f59a852e2f74c7b2ff183cbcc8f628c7045082c841ce60d7307b9833cc12e60b73047982bcc12160f0b06d5839ac1ed6081b04c582facdc294c7b86908d51ca7a6647ba152829d4d619787bb9fa977b48c2657ed06909f504b839607b868d83c6c113609730479827cc1e16098b07799cc54518e4db2adddc20bcb83663bb06475ceee1dea7502a9ddd706c105d63bb86ff93a3417fe1fff275d82f5472020a73064b8265c13ee0c1f075f832dc11b6083b3b38895b457ea08fb123a8fcaa9d770fbf078f8c3b417ee4c9b077a9de6c60ea687306c192b6c8276613b05f682874fe760fa512b689bd491760ee711938276c1ef63f2aa45dd54ec66923f2b06bd9a4ec16f57f3b85ca974eced66469339718b71c1e9226f5046d82dec1ef617e7056d8276c18ce0ee7126e8cd22ba770b891193954ec124a425aaa9dc9bd4f236334907ad8336cd27708db056d85f9c18ce24dcb09dd726c1729413b85ca9376c9c760a1d364d538ee187a0b9323ed82e2417ca0d1106a8822ec19760ebb04dd8236c15b60bdb041d8339c192e0f97057d8221c1e8e0b171f1382f8c18fa08a304de8274c12066fdb134c8b622dfb70925066a89a9c73e2395506d951f6e95c60c011f95835ec1ef608db04ed822ec1db60d511f63820844ff94ddb860083e9443b60ee512b689bd417da0a1d336d83d241af60f7b046d8276c11760edb06a88fb1c1042) (ReplayFast.packedGroup 4 0x5aa7a95390f1ad54f0acf1c688257cb77552a7877a82c7c1cbe0df705678275cb77609d9066791c9c17da60a705a49c29c103a09b6b853cd26c128a232ab053c2074ae4e086507b08ccacf21a288f1a9655c9e181e0d0f24ea51c9e172a0fbf3a93831dc13de091f19958303c898e0925052a832941e4a7626ba93c2efc17ee7715349382494a98e49d4b493c2e54d70a790d3c6392754898e0f25052a8329413fe7a26bb13dae14f21a78c73d239e89e8a5a0b6f043783dfc187e0b2d3613821d4b04e086d3ee35b09e1b06391907a1911c4641e232f247889c3ab04f69450bf19391cc7ea57c7069083434f55a0dab07a4825cc119261c6abe3c35445486485132fd923c4100e08db056d8219c3fce58aaa1e3dceec13bd7dc7bae3911c4d28a76c70bf15d71e46ea0d5114e0824741d4e0da7046d82f6c19ce0a07101a5871e11120a8b04f587fac1b120bad26635db1e6a8e0ba107ad8336c1db60fdb046d82b6c13b6083b05d382cec1d2e09e731899138a998f0d5d05d883bb2a98f0a6906d69131e1efe68c6bc63c22ec955a3dccb463c2ffc2ffe414705ea83f5472020c97074b8236c13b608bb0ffd83b6c1dce73473ea383e7c14e60a5eb9a3c2ffc2ffe0aff0539829fafa8f17ff0fff9c51c14e60cd707bb8353c1e6e69472e0d8373ad28f3547133b8b552e28f0bff0bff902c418fd4147983a94eec13b20b852b235391e1ef65e051baa5591e1f7e0dff078f9291af48f2e6b04a38950cc159)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7da7220d8e342fb4f6aa704af93a34f34e38d11876837fcb54e3074bcd3c5ffc3ffe0bd51c809cd1c192e0e97046d8276c11761ffb076d83b9c81620f7706a79a51c1e6d) (ReplayFast.packedGroup 0 0xe34461da307507c2836b411fe)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩, ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩, ⟨(m.upC 12 1 [8, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.sepC 26 (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.upC 36 0 [37, 38, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩, ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [62, 50, 26] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩, ⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 52] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩, ⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 2 0 2 (by decide)), (m.bitC 3 0 0 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 6 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 4 (by decide))⟩, ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩, ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 22 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 26 0 4 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 2 (by decide)), (m.bitC 38 0 4 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩, ⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 45 0 3 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩, ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩, ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 1 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 4 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩, ⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩, ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 43 1 2 (by decide)), (m.bitC 43 1 3 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩, ⟨(m.bitC 46 1 2 (by decide)), (m.bitC 46 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 46 1 4 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 50 1 0 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩, ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 59 0 (by decide)), (m.pairC 4 1 59 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 7 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 59 0 (by decide))⟩, ⟨(m.pairC 8 1 59 0 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩, ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 11 0 59 0 (by decide))⟩, ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 0 59 0 (by decide))⟩, ⟨(m.pairC 16 1 59 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 59 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 59 0 (by decide))⟩, ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 59 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩, ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 59 0 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 28 0 59 0 (by decide)), (m.pairC 28 1 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩, ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 59 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩, ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 35 0 59 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 59 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 41 0 59 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩, ⟨(m.pairC 44 0 59 0 (by decide)), (m.pairC 44 1 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 47 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩, ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 0 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 52 1 59 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩, ⟨(m.pairC 55 0 56 1 (by decide)), (m.pairC 55 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 56 0 59 0 (by decide)), (m.pairC 56 1 59 0 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 143, 155, 193, 214, 248] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 248).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h87, h120, h143, h155, h193, h214, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : assign p 124 = false := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b38 b43 b60 b71 b77 b96 b107 b124
