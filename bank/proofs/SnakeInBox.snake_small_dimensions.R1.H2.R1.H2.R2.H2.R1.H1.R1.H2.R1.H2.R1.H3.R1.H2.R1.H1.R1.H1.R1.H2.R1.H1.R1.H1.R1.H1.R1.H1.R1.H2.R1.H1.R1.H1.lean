import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 20342374506501))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 21442020368391)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 25840603750407))) (.fork (leaf 43433863667727) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44533509398543))))) (.fork (.fork (.fork (leaf 44531361882121) (leaf 44533509398541)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83418980840616371454885892) (leaf 99516339626117))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 13745439023113)) (.fork (leaf 31337759301653) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57727112241189)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739076749))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 132504104607919)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 119310502109321))) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132458639373) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 52232104501263) (leaf 100949364644900102929465414)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 53331750395921) (leaf 53331750363153))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 51132995625029) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007239381)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 52232641470535)) (.fork (leaf 52232641470487) (.fork (leaf 47834326425623) (leaf 52232641372183)))) (.fork (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 142661511833270045606740120)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 70925010313297)))) (.fork (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 136904835670185)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 1957999)) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 132507192107185) (leaf 141303419363561)) (.fork (leaf 132507192074417) (.fork (leaf 141303419347177) (leaf 132507057856689)))) (.fork (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729341059218685667492022))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 17114816747)))))) (.fork (.fork (.fork (.fork (leaf 17114816699) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4276487) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4538783) (leaf 4424097))))) (.fork (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4407743))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4456921)))))) (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4506087)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495)))))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 11677687854)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 12214689846))) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 116561923440716) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f298bc4828cc14ca16651f704eca610f61d969594c264c13e53329853282652465316cb1e94c2e2c2ad52d29853d87a5c13e52529840085d6c29b6158b04258262c139609b10ad88564412c215809914c5e2414660aa50b528265268530919059a490a63fda1ded0fdf4a0a63fda30298ae682afa40531e730b4982e7413e537c98fce827ca4f931f8b04154ef262c3209d895e4c24642b0133c98532876443d713dc98be68b72669920a3c9ae4c20b44fe125c98519823cc2ee609b898e4c272c109614da9f64c2004197616bb0ac587e2c1596178b04d8876c42da229489a64c3034101a0ab51464c59d412f930c98b138549c10f6097b0b8b82c5c60413b498400858ac1256158b0fc582b2c2f1615b11ca4c2584529308e10ac04c52645020b1690a4c3004182217e105a04d926123609949324c2b2c3d96158b0fc5858ac10562f909624c5e241466095d1af08be242b16162b065d8d6425f131789051985f2c2ab61d3b0ec482e2412da0b291a3087b4a4b131789051982a742d3a2c890b648fc242c560bf30ac585f2c3a760b890b9687b4a591317890519821a42eba1d8905d98c4842f953f098bc48a42414653709853d8791a4e130b4d043d8329a5613246111f8828e2461317910602876c25a130b910ed84d426681217e69284c799429e53909865a82d0252130a9d0b4e8fb82421316270493821ec3cf617170bf38a02254130c0d1930888262d6a0b409e04c562c2f952c0984848560268131e7b05c34902617aa1f2c9c04c30142b61280984718c6043ec5200986028e0427fe316150f748554410e127f18f9a8303277e30a33058585c2c176523f18600828f415320c9904be85564168129f18600828443fc20b409f78c7e242c2a16330a6e856943b4a15c905e4827a43ea92cf1840e8d04269e308010ed8856c4198217210ac0483c6159617cb1a484bdc6187a0a33059e85cf417652b718400830f43c4a0a0512d88b6c42b16098b1a38820ac18561f8b042587b2c10d615b10ed885f643fb21f2105608a2c268e308010bc4830f417121d8912a8821a43d9616c90fc587dc43f5617d905f4832842b012db1856585f2c4aa125b18400830f42c56092b0ac587e2c159617cb05d585e2c2b621db105c4876242fb21fd90f508770451630be90ac04c2c610020c3d0ade85b5c16ee155f0a6f8540439d229911b184f4c619361e9b0ac58212c2c560c2b17c84c4c618022301060885f8450013631921887f747463175b046d8536c2b161f8b0425858ac5aa1243193a8858ac12561d2b0ac587e2c14961d4b05658572c2f9616eb0bad82bac5ba309bb041e85e243c4a0a0505c4876243b620b291af08257418a22ad1851982ecc11e61d73054e854242be217050f0c8261261a30c0105a0878445ea31fbb043d85dea4ea321511da8c20f411b614db0fc58212c5aa3082b04e5895463c4a0b890ec482814562121518f12828145f2238111328ca08410553a51864d85a6c3d36158b0fc58212c2c561ecb046d830ac107a2f910f8a8e0425f23178905c48762416522b91843485b2267231789051982d743aba35918b6485674176539918fe689a0253230a33058585c2c192a169505d989a46197609bb0ac58292c159617cb0e958d24617122b110ec44e2463f76167b0abd821ec3cf61d7b0ef38225c3ece26809588c5e242b621db10bd4854a42d9135118ea18790c12f9391184e8876442d9131118b1682eb242231d5d1cf04f8462f9a26809708c326c2d3626118ac587e2c2c5632118f658236c7823083d1608ce0443fb934118abd8d804402138118bc4856c457c21db09008c7eec2cf6087b0f3d8245c112e302095f0c29a42e5216c891f0c562c3cb60b6c96f0c294c3ed935e18aae8257473c317890519826743d3a3ee18b6482ecc3a560a4b04dd4eb8614a21e289570c5e241466175b0fad8562c1716162b065d85e6c2d920bb30ace874325ec317cd0ecf4dd862bc208f5064d85a6c3d36158b0fc58212c197608db0f9d820f43fba216185198249442420a4304e98e9863ae62a6185f982eca64c30a3d04068303412ea38209a30c75cc3b3924618b0a8541418712861843d8779a60c31e5d1ed08aa043fb92fa18ef385f9c10f61e7b0ab385c5c3a2e25c09ed0c797418992da18bc4828cc1936169b0ac587e2c2c560cbb046d8b284107a1fdd1550c5a74153a22a18b6485d7417652ca18bc4823a429d216c89c50c236c107928a18600820b42ac61de70bf3821ec3cf61fbb049382d04196a0c0c9e90c3274107a1d0d16c087d6a72430c9b05d98c4862b160cba9090c249414861f750ae987a6c7443084b0f9d4a8861536322185c58596a44431f8b046d4f08610f617169610c5c4c13e534218f3982c4c12f93821855a825f250431f8b0f654c086147a16330619820cc2e2608931de0ced043ce52bc1851e830cc106608931c604b706132a16e50b6449706558216329ce0c58cc3bce17e7043d879ec2ace17170e8b8a3027583152304be4ab0610663cc11160c302c3ce53cc1851e830cc10660b131c60c220c12f928c186198fd0439e61e729fa0c28f4186608330afe8ed062aa6097c95a0c301c2c0e087b0f3d8779c16ce3c8104714e50614661e5b065d875b47c83095d05d94b90612fa08b50ffa499063f1216150b1982e8c3f461e7305918238c3bce1fe7043d825ec180e1dc70413878a4142a08e50faa4ae061716165b045648e06153a0bb29ec0c562c2eb52d8185c585e6a6b03158b0565496063b62179b14c0c2e2c2d953181851e858cc2a460b231f004da062aba16c89340c238c79021f629540c5d6c2b16085a9140c25ec2a4d3c818ad1828f42c66097d049182e8c3ce5308185d182c8c3ce53f0184328786413713701851e8238c3ec61d231980c768c12f92301851e82d0c1286097c9a80c28f42c6608e30fb18748c2e463e0184be8268c3ce536018ebd87d9a4c0315810b6485e2c64031f8b0495488062c3a0c7f1600c58542c660c8b0b45879ca50030b410fb3875ec2af5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d83170a82bd42dea08351b0a4b856574a0a329b0ac2004187a0c750a8185604442b09d31e0ac262c2b161d3a9a0ac2004187a3ae517088af943b7a1d8317f2c2bd42dea0c75041a8560257cb1fd50fc185bd247cb0c3d0ede8760c3f6a0c53057a8326c2d36158b0fc58afa411b61e9d041e4eb961316178b1972c562c3f160acb0bad824ac782124e58400830f419aa0ad51bb0483963faa2fa49fb2c20042f120881058885c442c020a490f5b85ac42a4a16cb0f6582e2c3f161dcb041589ee27ccb0a3d0b19857f439e61d929d32c5e2414660adb0f6d8562c3f16175b049585aec50cb083d0fee826743d3a22a097d2c28cc3e161f830b7a8ae961936169b0f4d8562c3f16084b065d8236c3e76083d0fee8274c3d3a2a609b52c5fb44d4b1fed0f1f4ea967ab2097c9552cbb642b0132a58fff82eac2bb609d90bec82c642c8538a5985c83002514b0c3d065d85aec2b161f8b05d587b6c3b7a2b2586218f012664b15cd0a9f48c967fb21de69e92c7c2c2d2a099f05ff85bfc72b12925840089e143b6215911712c56041316178b0ac587e2c12562db09112c28f42e2e0897043d879ec3bce0b67198087d8a404b167b1fe2cfc6458012fc58a8a85c542d2a3bc59df88cc64197609bb0ac58292c2f961d2b13624e7162eb608db0ac587e2c13162ec58b158db16105626c5840085e2417121d890a7882bc455f12cc59aa282c2c2e1615150b8a8325477e20cbb04dd8562c14960acb0be5874ac3b62287905c88efe26a8b083d0bad8e9144a52158b05688b1627c8b16130f8c4b9162bfa097c9b22c99441711264598cc820aa748b17890bad8536c39b6158b04258292c2c5609cb0e8d876c4172216c90f128c8a26f0b2a05061e49e1613963d9904258ec62670b08010bc482b6c3db609db0ac587e2c14960acb04958312c2b6216c9056885602750b0c01051e85f342fea17a1186887f042cea162d04be857f43f59208585d58576c75b216430fec49c16194217d89d82c76f42c860adb0ac58576a7a0b0c650478826543d121e8504a285c12620b1fcb05c587baa7c0b0865055c4b8162d920bb304b28e81613ca09949502cb9e416693205857e87f62440b27d905d54f01616321fd89602c2c647ff209d90f2285c12500b161504528b3c453e13ff9861e82c64130a0b7d0fec4efe610021789051982ecc66320cbb04dd856042b160a4b0565874ac607215b0977cc20042f121cf104788abe62b020c090b6448be6187a3bd90fec4b3e6100217890ac0857c419421d29107cc54a43d72207897bcc79dc13de32290b0d8246c2a36158b0fc58212c1316082b04e58a5e6171234f10ec4485e63fda0abe9f3cc7fb43d6d2e79857e85df43fb126798b9d87b4a74f30c450522874943e092279843d8559c2e2e3e109a3cc2004187a0be91edc4a1e610021e0112a8481e6187a17d904ec87df43e3127b98af882e2277731fc105a04aee62ea6097c99dcc56c43da23cd89edcc2004187a1de904ec496e63f460bcd05b14a6e62e8e0a7b0f8b486e63ce6097d18748225a6d733e590ac649ae610f61fba9d5cc7e8c41b12ab98b0a85e8c102a1d630faa87f9c12f608269c5cc2f342f1928b98fb2879ca61730ba10ad085be27e730b23104c4bce615ca16c89b9cc58cc2a461d630bd1880a26673179d0ed448ce610f6156710844b4e6147a163305e185f0c2b7e173f1ae4820b4124e346905b1498e612721ef89d1cc7f943c512a398b13821ec2ace171716008842268732d2905f3490e63ac614f90bdc4a0e62e461e72981cc2b442d9120398fdd82d027fb3087b05a34bf6610f61ec69becc5b244fb3158b0b154ef6675b22dd895ecce86473b133d98ed88c8643fb13dd9910c85f625bb308430ede4d7663fda17ce92ecc7fb43dbd39d99ca48200253b31f050fc24c7661002096104ec8bb663e4215b09b6cc562c15b61dbc9d6cc30f43fb2160304ec48b662d763bf09e6cc20042f121db10ad885644172215d1130048366180215a105d0877e26eb316150b1982e8c3ce60b9d0fb28aca27ab3087b0ab34b5663cea28a09aaccf084580125598bd48262272b30c9513488efc262b3095d0fee485662f1a3e59847185c9c6cb30a7b05f3499663fba0989152cc9f2411b532598aae87f7244b31e7305d185d8a58b3080104c5832ec2b023bf10ac8820f463921db097cccf084122d37998ed8856c42b22286895ccc562c19763bf091ccc7e8c5d513d9984e589924109614db0fee4e6663cd209e505d94c6664442083c90cccd6043ed53e99851e858cc112617131f004ea663f1216150554856a43ea93c998b19830cc10662bc10b898302c16ce20998f398fc663cf60896978cc2f04171239690b254ec6629b6083c958cc58ac2d91331984c585e2c2b161f8b0b0d85aec51d139198f9185ee252330c010afc87e843df13e198b82826125c3309951b0cc562c2c3526198ac08e8662b16098a950cc754c3ce532198f65888663f161faa9e0cc27cc3ce52c19865d8fb242b16159105658a1a42b6120198b8b8225c10f61e7b048b82d9c6b512be9861e8316c15b60a2d0ede87ed4728125e985d98c4842eb529e98ab3821ec122e3f689f74c58b43f592ee98bcc8739475d126e98f5a85ff275d308650f0c8276445d30bab0fd58562c3f160cbb048d8a3a677e209949874c79ec16cd20e985f082d027ed30a9306194bda61002091904dc82dac2ed6084b052587cac3f3608a904e08323272d30b8b0fe54a5a610021d610e70856027cd317990e7285d126cd31ee10ec4899442b612a698ac087e643af122698fee82d7448d12c698421882a268d31e7b0bf3491a6107a21110fee4a1a61002178904e885b442b02098b0bc58562c3f160acb0495876c4172216c89ad4c28f4106636a906194a6a62bd60ac498d4c2e2c2e5608a89f54caf043ec52ea98be687d8a6d53089305a9825f2755315f30f394aaa616121e689954c779c2fce087b0f3d85c5c3a2e30209c54c25ec162d28a98a8b8c2a614f60ac69054c2e0c3b79) (ReplayFast.packedGroup 6 0x83514818c9f43e2a382d127685604105608a10fc585ac411b6150d041e4a40e10020acb0b6587b2c139627850ac582e2c3f16084b05128262c3b96082b0a6d85604107a0aa104ce857c413112ffd84008f1f445fa0acb0f658272c4f0a158b0fc58212c3e2a098b04158536c3fba3afd0ac089f74154209889d7ec2004138232fd8f368262245fb0801193e87c54180a1ff91c168af3449da158b0fe5820ac3e960b8b0fc582d2c2e3608db041e87f7470da3e7d050085b042d62155d0be84f9f6100215810b9a822842d3a0c510b584c9f610023ae517de4f1f61002162b04958562c3f160acb15e685e2c3e2a2fbd8ad88e0743b6127bd8400830f414661de905f485fa43e9e09cf048085c043a7a08bd1bce8d1743e2a09150e8a85494104a0a2516ae8ecf42c561d2b0ac58292c1636175b04dd85cd45e7b083d1b9ec2a7462b20bb29d9ec5e2414661fff1aee82a244fba175b0fad8536c2b160b8b04258796c12760b4b0ab585c6c107609cb1a06856c43b6214f10e96831442d920ab905348288c3c6609530bb649f76107a1fdd05968e04447bb17350b6582e2c2e3535dd84c48a7743cda1fdc94eec5e2414661fff0bad87d6c29b6158b05c58212c3e961f6b061d85c6c2cb6163b04e585cd42b6217a90b6485a743b6a166d0be8832b416f209130f1985a8a5abb17890bea8ac542eb61f5b0a6d8562c1716084b0b158772c139615b10ed882e442d9215f112ac4d1764f0a0b890ec48ba7446120c0515e68be764fb22b109bcec5e242f961fcb04158562c17161f8b0b1585c6c11b6083d0fee8ac542e6a3e9d8b4e8da025d3b0b890ec48ec743c1a2bcd0ac5858ac793b249d05c587d6c7999249d8bc482d2c2e3617350a7885b2418a217a90b5849c76112617fc9d8ec293c562a175b0ac5858ac53992d1d8ee68f8744a3b098b0bc58562c3f16092b10784f8761002281d0415830ac3f16084b0f6587a6c2b621db1057a85bd4703b08a11fd64a07617121d891a7887b2c3f16169b1c7649fb63faa16f49df6c779c17ce17e7043d829ec3cf61f4705638745c3f0a0bd305a987c127ddb0b290b644bbb63f1216150b19856543fca08150f14879cc2f3a2c209a76c8db412f924ed98768e3b615ea226d0b7a4c3b61936169b0ac587e2c2c5608db1e664edb62d320c7895b6c78c42eb21df891b6c559c16ce087b0f3d8779c112e2c010bb14c5b62c2a1ec70e9282f125cdb16990ba8831e24cdb1e3105a04e9b62b021f711936c58242d91226d840082e243b1209c11236c2a842b01386d8400821342f6a16b11fd6c5b042b012fad840085e242c6a1fd50ac082a8411421d890b5887f2c10560b8b0fc582d2c11b60c511756c5ca4107936ad860087e242ea21f5105a0878a43c6215690466831843bf138ad857885602515b1f890b0a858cc3eaa2ab90ff2879cc3c52085d0589827ca465b0c3d0ae98274c3a0615031ffa8584c7919312d843d884b6198e0a449f16c5854147a1de705f3821ec14f61f470ab382b1c12fa1e990ac98e9e2705b098b0bc58c0b62b161f8b04958cb325f9b169b1d2887e2c11b61fdc95e6c5f2c16360c9b0bad82e242dea083d05968d032539b2b7112a88873654b21fdc9f66c75443e460c789b66c7e242c2a0c071d1c8b332659b17cb0bad8f3364cea083c9666c30043f761f8705a382d04127229189066c21ec7e9b1f8705a38dd36127215f893a6c7e242c2a16e90f74878a2469b0c070f03821ec12f6164705238a5362a72087898a6c300416822f510a884b9363ee216c89b26c2004139a2fe49d26c58543df615fb043d825ec2e2e0827154649136132a1d2905c44a136147a0ac304be8f56413cd2f8d8fb8878242b01278d8ac585f2c17112b8d8fe6828c43f4617631192877e26b1b08050f0c8eb62731b0bab04358562c1096098b0b15830ac7819268d8a9c87ee2751b0bed13524aa3658021f549946c562c15b5228d8ece82f72791b3f0d045d8292c145608010bc482e2414e22e0c9f86c30f4146609d30ae98740c2a061793040982ecc1976158b05d582c6c19360bd90e7a874642e692e0d8e9d822ec2b160a4b04c5858ac14563c0d85c48bbe43b11340d8400827042e69380d8b6682ed415e9300d86358292c13353ff5840087f2c18560b8b042587aac10d61e9b0bec82f6439ea08050ae087c6253eb0c010b0a857143b8a1de505d0853624deb16150eb282fc4148932f58b198b00444b13cf5840085f2c2d560bab05c485f6417b21ec11b3a4fdd610020cbb0b5d826ec2b161f8b052585f2c2d560bab0bc5874ac17121d890bec82f643d822ef91b3ac20143e31267597c887f7274eb1d3b139a85cea64eb09d30ae98f1d62f262c758ff182eca68eb0ac70bc2491d610f61717143acb0044d013075851e858cc178617c305b14ded62d362e1516d087e2c2c4a08db041e87f743d3a0a33064d82a6c3d36158b05c58212c1976163b0f9d82ecc3a263734915ac3004102220e8965ac7eec2cf6157b043d879ec3af61de7044b87d9c6a01373585f985b4a4e6b158b0fc58236c107a1fdd04ce87a746a6b17890519858ac197622a0989ac564c148921358bc4876c42b620b91053485b22746b08010bc4830f414661fff12aa8fe54130215b70b80822f4562a2e950bad87d6c11b614db0ac582e2c3f16084b0fa5858ac18b61e5b061d832ec3b76082b04e5889542a4a0b890ec48ac442c120b150ffc85b24133a0b910a7885ac4145a17d10eda823d415ea1d6d0fc982b4c17661ea30a798243460c125558400830f411020c8105408ba546b2a2be50ede88f943b0617d50b7a489562f121e5d0aae85b2417221db10b5887fe42fa120558a7982eca7f2b0801061e892543d022e9515f28d6543b7a1d8316cac7ed415e93595851982b6c3db6158b0fc585d6c2d763c94974ac28cc1936169b1d4ac562c3f160cbb046d8f256107a1fdd0f4e8f902492b3a65118a82004187a0cd5056a823d42d361f8b046d8ac56107a35e10fee48c56187a34150f8a883943b7a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f49e2dc5854147a163313158d6ac2caa269b05e18208c2a6e080f0e8f8757c18fe083f05f6822642f721e47053d8761c17ce0a39183a85984199a0ae91d9949a6e4f561f23124d8c26c17da163f0ff785f7c6e35249b85f78257c2dbe371a984dcec6c3d7e161f0bdf8dc6e1132236b16004ec6e18021f890b198ffac174a17a5056b875dc3d3e08990bdc8591c3c8e0947043d829ec3cf61fbb0ab387dec3b0e16c71584820e4170a22b505d085fc412213feb93f58226473d632ea93f5c30043f120c910548828a42d6e08791600897ae784216469cf5c30043f1215710eb8820a4161e2c0105c285c5c10f60cc69975c3004147a163316b587b8c3bc61785056385b1c49660a7b0f3d87dec3b0e0947041c8f8ac1471236b8b8b821ec6f552d6b9bd5821ec2e2e2c011100828dc3bee1e1f0b2f85f7c39d2347314f9828e43b0e0b8715d9829ec3cf61e470bf3831e416c617510ed18e5ca6f57352b060049eae17ae153f057b8577c2f3e081f05f68eeca6b570a3d0b198baac17861f230b768e0ac127d2eab9e5585bb44556382b049f8587c7e5522ab9c158317a79571615051e858cc2f8608230eb1855941132388a9f95cc42c2dda089918658287c10be16bf0f7b87f5c67e61dde9a95c5dec2b0e1647041c828e47d9a3e2b863c82e842ea209109315c30042c2a0a3d0ff4820641832164f041c87c8c4515382b8fc4858cc6b9615a50bd282b5c3aee0bef0f4f8307c11321f230bdc8812c591535cb8600858545296354b0f918c32c10821e410ab28226474960be70bf3829ec3cf61e47047d82e1c7d9a0911051c4c32e18021f890b0a828f4729615710eb885f2410521565044c8812c6115354b8fcf85bdc72972a4b10a54a52e197e1f2318854852e6496089918f98892a6c97087b0ef38e92e179a08e29525c812c64971f231125c2f5c2a7e0af70aef85e7c103e3bb29425c311c2a71304b9d948779a40970c010fc4858542c661565044c8da2c14f608470f23831e42f720c910bd2854e43b4609590eb18d4241071368b851e8761c17ce083905418758a4517156514458761a591720f31cb9821ec2c8d388b85f38a22e6e1217b89845c2e14198e0ac70b63821ec14f61e7b0fc38559c2e2e0be704a38265c12fa17b91b9c854e262171615051e858cc3dc61de30b5b8559411321785066382b1c2d8e087b053d879ec3f0e1d8705f38251c107217b9121c854e277e7087b0ef38238a67e71ce91a398238c2fce29f30f3d82e1c147129f38b3089cca63e70c010fc4858542aca20f313b98324418820c790f23829ec3ef61d8705f3828e411c60c2d0488483ce147a17510bf88e1cc18f1277386008e5cc10f6177b0ac38591c10720a391f668a90a72e70c01051e87eec2ace0b4104be87ad42b2617fd0a73829ec3b0e083905d0828e268e70ccd04f08ecca70e7164704a3821ec3cf615670b638dece626a097c93d9c2e7456513bb38e748dcca576715870ec3821ec14f61f870f23854e42f7139b3861e82e242f960c2b05158562c10960a4b056d87a6c11761dbd0ec182bd42a0609d29259c331c158e087b053d87eec3b0e22b5051c4dcce13c227338ee68ecce5f9a2a329599c7c8c105a08e29199c58542e5e1ebf0fbf874fc3d16293384168c4ce3e6a1f2310ac4f8ce187a0a330f618570c2e193a338f4885b22546708010bc48a10c7f4608f519c9828047ca63dd30f658272c3f16084b04158536c3fba1e6d0aae8b93413113dd3840085e244da61f150ad8876c419821e910b6485ea414d226589369ccb342b161f4b1a6985ac46aa6275313224d34e10021789066087a44171216c9041587e2c11b6325893a9cd54c10561f8b046d88f8c3fba1ff910a94d54e2f120b890ec487dc42f5216c890a9cc04c2f113e53840085e242c561e2b0ac582e2c159617cb0bad8232c3fba27930f8a87fe417121d890660821a4402616b093c9c20043b620cc1197e4ce4e4dc6351312c98ed425b2717890a94831424b2708010bc4878947c2627851c168cb3414f227e30ac587d3c139e17010fa5832ec5fc627130b5885ca418a20b4b05c587f2c3eb626749389c5e2468260849059485f441712339110e64d44e2c56158b0be585d6c3fba1e251ff14f84e2f121e2513c28e0b44fc60a8f0ffc856c43b6217291a09c5e245a4616c9053487f7260270a691009c21342fa13fe38f36876225fc72009169187f724fc708010ac08b78c1142380891f1c7b2c11b62c1096f1c20042f122e630ac087f2c11420b8b0b5882d2c2e520c509371cd10c2f123a630be5820ac2b161f8b0b158236c107a1fdd04ce8da0241c7161519b1821ec2c8e1de7063c859543ac533638fc485854180e17170f148b0042eca1d63063c8858e6e120be69f31c22842b012e6384008e0b448da1d889d31c20043c4a382d0ec482a842b021f4f04e78ac542eb6158b0b15895427f470c3d0bbe8d10c414608351691820042f12083d0fee85434133a1db10b5887c543ff20a691c1685b242c561e2b0ac582e2c2f9608cb0ec485c842b0217d10fa78273c44d120a39ba18848c180a2d23041e87f747022162b0ac58789457852d238bad8236c2b161f8b0b15820ac4aa121238f1282004705a2bc30ac5858ac4b8615810fa78273c4f861fcb041582e2c3f16171b046d85cd45f87083d122187f724f870b891e4e87622578717cb058d85d6c171217350596820f24b8708010bc48eb0c17121d89060485c842d9215290b584eb0e2f121fcb041582e2c3f160b4b0b8d8236c2e6a083d0b4e85b2418a20ad10b584dd0e100217890500827042d821db10b5887c543ff20b890be5820ac2b161f8b0fa58236c3fba0a690fc685f4254870ba104884c90e187a0a330e7182b8c3da534438f1289e124887169d054e8d4d2508708010bc482bd42dea27bd18418bff4186a16351a4182b2c2d961ecb04e589e142b160b8b0fc58212c144a098b0ee5820ac29b61581041e82a8413122c838594857c26907327d0f8a83014705a2fac9841c20042faa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15670b8b8765c3c8e17270a7387a5c190e27b30f3982e8c4b9e0c010fc485374579e09e90554832a42f1a0879063c824842a722b6d05a04af3e3f120a3d04b4855a4119a16830a854973e12fa1e990ac989ba2639f1dcd1b678b93c124a39769b67c20042f120a3d0b4087a0414e20b490efb87fdc121e150f049282814148615e1163b8591c3c8e15471cd9821ec14f6097b0abe8559c2e2e0be70acb825f43ac609a314bb4b93e666e2a4e9b27c54e412fa1e990bdc4a93e10021789061e828cc124a0a05052185784678e3d070f0e8297c107a1f5b046d8536c17161f8b042585c6c2d3609cb0b7a876c415fa16c10b9a4863e18e20c570abb82fdc444e1cf69d47c7b5c2eee15ef0f2f8889c173d2c8f8b7687e242c2a163311bb85fbc2bae0bdf0a7b858fc2fbe1ddf04928281415d21ee11c078333411c6390f8ef382f9c3fce087b053d825ec180e17170f4b8209c4f661f550f398305463ee1f510f144e03e4f0a1db10b488c7dc4bee177105c485f2c1056158b0fc5858ac11b623e313a8857724bef163319bb89bdc3ce531f7955c8c59c14f608470f238a5324def0a3d04c989ecc51ce16970f4b8565c3d32087b053d825ec3f0e156705f38551c12fa1d63043c8768c2a7133779b2585c5a46ef3e771d254f5de2e2e1e7296bbc7b2c3f16173b0ae94e5de140a3a7694bbc58cc2a1e33b70f7b4f9de17ce0a7b0f2387734476d3a778bc4828cc1592164905998c11a58ef08010bc485a043c020c491bfd8f4ec3fb20c510bd582e2c16953bb78f1483054676f27b30f3948ede2a4a0ae9199b85e2414660a43125b8f2dc718e1e1d0aa78297c140a083d0af08f874456f3a190bad4f2de131e0a050af08bde2496f08010bc485a0414e216710f0085624140a15e106158dfec6a7533378af08fd92466f1e570edb8763c169e222706274e4de18021615051e8d0dc6fae1fe9060c8593c3e461d5106168559411c6216305dc4d0de18020a3d04ea877543f3e1f230ea8830b46d7137d78b0a8a65c3ed20a55106d8549445ae1f23065f874fc2dee274d06038581c120e087b0f3d875ec3bce0b67054b8e64245af0c0110ab85e04148216f70ea8830b411c61de705f385f9c102e087b053d879ec3af61f870f23823ec3bf608790a88854e414620bb090abc815c17ae153f057b8293c117e1d3f0aef85e7c103e217913a68290c78f60c0706668efca40af1f890b1987544185a08e30ef382f9c10f60a7b060385c9c4e9a1d1d0f8e87632532f1615158b87c8c3aa20c2d04718779c17ce1fe7040b821ec14f6097b0ebd87e1c3c8e08270efd85ec42aca1615106d821e46dce1f54958bc7e242c2a0bd70a9f82bdc149e08bf065f874fc2e7e16f70aef85e7c103e09250ab282fb414863a670e748f1ec199a08e30ef382f9c3fce0817043d829ec12f61d7b060387e1c3a4e0ca70f238209c3bf6160d0faa89b9c3c520951043c85ec46dcf1cf90a9c49b9e18021f89061882da42f621fb105a6859442f42314c9c73c5b842b0128e7852285854198e0ac70b63821ec14f61e7b0fc385f1c17ce09470faa8758c2f720af90a9c4a59e17ca1e2898b3c58542c6617c705f387d543c161d629d33c58cc3a4617231053879cc50ce2cb506668f49a70cf3a2104354a19e39d20c0112d385a643b720b411e3d83334174608310fb18f69e2f6208170ebd877ea4b4f3d27051e8333417461f630ef382f9c102e087b053d875ec180e1f870e938329c2ace1e470efd85834684e097c9053c28f42e2e0897043d879ec3bce0b6704be8b49c7a4f1ce91e3d4b49e199a15a30fb14949e2c2a16550b458322c41b623c71713c7c8c6c4f0bd70a9f82bdc2bbe081f1113c249417da0a4319e34d09e604e17b105dc828c42a713027860087e2412a216510f1482d04186215750ba64cf1e15d238c691e3ccdec6d8e0ca5046b825dc123e1fef05f68290c124a1ce91c634db1e15d220c705eb854fc15ee15df040f8249417da0a431c63c28143b9a15e1177d4831e2c66214705cf8313c2c7e17df0e7b879cc2e2e0c97043d825ec2c8e1de7052389a94670d214785f68e91a7c8f0c01051e827543baa158c9d23c5e241466092505218d61c159216490599828143b9a304799148786c3a360b8b05258756c39b61d9d041e4ce1e7b0e16191ebd4f61e2f722d8792dc854e26b0f0801061e828143b9a15e11b038f41c3bd216191a438bbec146e0cb70b008b0044bd637fa9a43c5e2414661e1d0abf88804107a17170a6d821ec1096164704e5831e42d221db09e83c20042f120a331e9d87f6416221fab177d87e2c3c3a38a09b03c20042d020c710edb85ddc3bee150f0f008b0042e2e087b0b238dfec7a763e7b0b48831e26ff70c3d0b0c831e42d221db10b6587b2c17161f8b0f5585a6c2e761f190b7a853f42ba52efb8400830f45c220af50b7a82b5471f61de90ae082bf447ba327c9c7dc2004187a3d3b0fec8baec2d8217ab0e9e82e2c2e36173499bdc7e24185227ea9ebdcf9ec194a08d704bb8563c3bde091f18dd87fba7cf724bb065b8543c2b9e0a9f0e6f855fc6376163e9e3dc30f414661de11c16893b43f96082b0615828ac17161f8b04258292c2c7608db0f4d822ec107a16f50ae9875cc29fa1d1298ddc290c124a0ae9175dc28143b9a15e10fec8b8443f560af50b7a87e2c3d96327c925dc28f42d321e9919ed821ec164e1de71b1d8b004112e1e7b05b3884ec12f93d3b8ee68e4ea5a771dcd12724d4ee3fb2253b8425821aa727715e105218281467b1213b85e68568c16c52e3b8fa88cce26c771f890b19858743a3a1f1d051b877dc3c3e17df04928290c15d21dcd05028578467b22e110b4885bd417aa0b8c99edc30043f76171705a08b00444021521051b877dc3a9e1e1f0b2f85f7c124a0a43040082ba43b9a0a050af08cf6475ca2e110ac085b042de920db851e858cc178617c3041185cfc107e0925052182f3416c60be7053d8791c2f7208790b0c85a4415d21dcd05028578467b12a5b970882bd464fa) (ReplayFast.packedGroup 6 0x1615051e858cc9cc214e30f718278c3bc60b0f0ae78737c39fe087d057492d843d161f950baa85ffc3dda15252bb082d8c95c2087b066395b863f0a17850bb885864140a1ee136c052b8618021f890fdd8301c3a0e0b4137c0878a43c8e09470ea3879d414f61e7b0ebd8789c2d8e08a71aff87fd43f0a1da10ad0826b42ed2094d0f4655d863bce0be7043d829ec3f761e4737c052d8618022b330ef382f9c2fce087b053d879ec140a1e250f7087eec158e09270e8b82d043f0a178505e98d7fc2ee216190bff853b4db014e61860087e242c6645a10ef382f9c3fce087b053d825ec3f760c0704c387e1c194e15670e7385c5c3c8e0ac70f4b8321c104e2c0113d9879ccbf420b410f149b00473bd5fa1860087e24147a14dd0ab8875c414821dc905c287a641132097d04d1827a42c2a16330faa8aae42c1617e5046c859d4130545a1959982d8c58021717044b8325c10f61e7b04bd8591c16ce0a47104f53a8612fa0c830bfa55a8612be0b7f176f51a863f1216150b19932843a3a17f704af82dfc626623330f4585554d2014ca1860087e248f8268210ab8875c4161e1781052094484ee4260a18b238791cfe43087b053d85c5c17ce365ebb90c31e43d325321043d8331c3bce1f8505b18264c7f3d5321851e87e1c2ace1717105f825f458020b6314998842417ce0a7b0b3a82b1c2fea1ead0fc2544862c2a0a3d04aa855542e4a2b330ef382f9c2fce0817043d829ec3cf61d7b0fc38559c3c8e08fb0493877ec10f20c790a9c87a6412fa16750ffa87844146217b0b410c30042c2a72c131e08555456661de705f3821ec14f61fbb0f238edb4168147c18600828f43baa16df1f238dae46ab20b26b1e0c3004b3820c790b4c82d043f76167b043d879ec3bce0c47177f5670618020a3d0b198591c3c8e0947043d829ec3cf61fbb0b8b82f9c2d8e0b41159985fc42d322c010f7182912e5830c010f2094d04be82375f159982f9c6e1216150ef3821ec3f760c070fc38329c2ace17170ecb8b00453fe1795320057d062c2a15550eca8accc596a1de705f3821ec14f61f870ab38791c940153418b0a828f42c661ee30ef19d9042aaa1d9515998779c17ce17e7043d829ec3cf61f8705a38791c124e08790f3a854e475721ff4bb20d9104e882087b0fc3971043f0a2eff0f238751c14f61d7b0f138229cff015c418b638bbfc3cf60946ba20c331cc0821f84b220c2f9c2fce0a7b0f3d82b1c2e4e09273fc087e12c083162705939fe066bfe09ad0bc65be061802175105a0936043f0e087b06638589c3f0a17850f3a85dc42c321ff50b3082814db03548105c45360691024e81050287b843cea25b90ffa854e43c4e17b9053d85864158e54810fc285dc417114e818600859843b420ba10502896e42a7217b90b0c9520417121d890bb8854243f0a16ef06638bf643b8954818be5830ac2b16084b056d821ac45f1488186008779c17ce17e7043d829ec3cf6098705a387b1c158e09270f3a87e142f0a1ff50bb8822642b7216610ed08a7d4714a0b890b77825bc2f960a530a849e40639ca1799185f5a4062c2a2edf1b7f85d542f2a2b33165a8779c17ce087b053d8301c3f0e0ca70ab38791ce4024a01905f8e07ae4030c010fc485d443ea20b410f149b00612d21569104f950063cea08ccb200c30043f120a3d0b19821e418f229330a9c82e742f3a1e730f1487e8c3eba096904668af3c3cea097d04cc82d026bff0c011ae485e842fe929ff8b198a4cc63ee0b9d0f394bbfe5b0e08789b7fcfcfc6afe1f351baf830042c662b33165a8779c17ce17e7043d829ec3cf617170f4b8249c4f6635c90bfa879cc2f4231f70ba882d026aff0c010b0a854946ebe2b330ef382f9c2fce1fe7043d829ec3cf6097b060387e1c3e8e17170bfd8541c3c8e0ac7053387a5c124e08270faa853946b7e203f1b1f832d43f820c0c9adfc7e24437e1e29129f877c4727d21bf8b0a82f943fca08ef0a9c821bc2f7216190ffc87b842f3209d905d58294c2a1230bf8ac58a6a2417f373f051e4fcfe73be375f199f4dcfe10f20c790a9c87a646601333f8a6e8accc2fce2d3f8f3d8219c1439253f8fa8876a2727f16330ff887d4418f231f70ec28f0626c7f3ddf0ff8880fa747f1fc10ff84a8fe18021f891c5c85d443ea20b410f148827c2c620b690466480fe3f1216150b19853747bbe1e29062e82f9415e629d89eefc58cc3ea2085d18fb879ca73bf1f890b0a858cc6ebe390f15994bb7e3f1216330e8e87c743d7e1f35116fc7a34164e17270453821ec14f61d7b0fc38559c17ce1d4714af4dd7e58021717044b8325c10f61e7b04bd8591c3bce0b6705238a57e413e0b6298afc21ec3cf617170bf38d97e58022b32932fcc8043db53a5f8f4c8a97e2b2617fc992fc585455de17c504aa855543b2a08551d468b89c61de3b9e9fcfc28f42c660ba30ad1886e2773f0c3d1bf78c27c3b3e17ef0aeb82f7c29ee0a3f042787f7c173e0c4f041f858fc2fbe1ddf0e7b8577c15d21ee105028debc18021f891b8f858ca613f23771b134827e147a15a30fd18d93a6e3f0ccd04718b2d43bce0be7043d829ec180e1d070fc38329c2e2e1e470f4b89ecc3ce60ba31c0f85d443ea20b410f1487d742c621769043082332703f0c01043c831e46b5e15390b4c899b26fdf0c010fc48744419220a91052b8255c19ae09d70b1b82adc3bae08790f23829ec14860be71e938333411c52aef9e2d8949c61de276f0e888295c19ae163711138775a61df0ca5046b825dc123e22270ff749dbe2c2a3937119b8ea3c431e36270f91855942c2a20db164787da42f2a3a8d061e8c73c3b3e17ef0aeb82f7c29ee0a3f042787f7c2c7e17df0eef82494140a1ee118578debe4f0a2daf042182e0c3b7a23af856d8c0b43db52daf92d88a7326b5f0c01051e8758c3bce0be7043d829ec3f761f8705a38559c3c8e0879063c854e43d3216990efc825f42eb20b409857c28f42c660ccd04718b2d43bce0be70ff3821ec14f6097b0fc382d1c194e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb893c548efc4186e38ad0b5f5e2a62f120a3304d282ae4185d70a9840095ca4187960a98fff8821281530801061e82b6c19765b290ede95ca615aa1ed504f78297c72815b298bc4828cc75b21fab0fc58246c11b6322905ee8247412ba2f70ba94d14a419261f84b294d07c43f1145298ecc937c2f2531fa304fc564a62b460b5304c1524a63e2609f2b894c79e42d71512984c58312c2b160a4b05d58276c92614e29860085e043f0273c9047182f9c14f617272224830042c2a163339e48238c3bce0be70bf387f9c10f60a7b0f3d825ec3e8e15670b8b82b1c14ce0927041390c243fea17c10fe08e2e4170a0a450f829a54415e63a9925e4c5f943ce573c98b0a853743d162c010b8b821ec2c4e17a72c985d726180275490bc09fd24580208e30ef382f9c2fce1fe7043d829ec3cf6097b0fa38559c158e172705338539c124e0867041392b2618021615051e858cc29ba16752184825f42ffa0c930f49828743ce60c0d0be087f0471720b8534a887c142fca3a98bfa4c28f42e2e0897043d879ec164e0c6704738779c16ce0b630641825f42b3217fd0b2687e243d1a158d04d49a542ea930c010b0a9d9243d162c010b8b8225c10f61e7b06638589c2f4e167b05b39722484920b40bb24c300411c61de705f3821ec14f61fbb0ab382b1c849262498f3a82d0284930c010fc4828f42ae21d7105c287e143bfa28c8a224c30042c2a17c504aa855543b2a1d250b9287c9411c624290ef382f9c2fce087b053d879ec3f76080706038741c130e1f470ab38585c2e2e1d97056385c9c14ce14e7050b823ec124e0867214485e0414821f0f0b3b873a4c51214dd0b3a8287439b20c0d0a848294c2cc21e110ec48ae342f967901053b58a2629ba5930a144c7c148a627488ae44c300429ba17a130385d22618021f8905a096c24e1120b510f149a544ea117089851e858cc29ba38b91b5c82bcc3ce61d9305d182ef4b2620a4d0fa98542ab6130c01051e90c24188a17fd0fe09342286130c01051e8566410424d09b308825f2ea130c010f4685e342f821ff50f2696fc2d2130c010fc485854147a14dd0ff4828642f6e1f810b2087ef49be209550aaa876543a4a17250f928238c3bce0be70bf3821ec14f61e7b04038301c3a0e0afb0bfd82b1c2e4e0a67050b823ec124e086725f887fc43c520c4534a887a342f1a08d10618964c4b7e30a4d044485da297e31f893ef887aa410ba1d9306225f7c629ba178d0aa8941c29be31f893778821ec2e2e2c01047182f9c14f617fb056385c9c170a41f18ff885aa43d5238b8b778c5854198e1de7060b85e14b76208e2bd78c30042c2a0a3d0e9c824142aca54f10ff4830642e9e0acf05e7982842f7154f18fc4858cca4a251513078874743e3a095f05bf88b7ac1e30c01051e9acc4cce215d50eea823dc2dbe084123e0946c43aa21f513e48985c410f6171716008accc17ce17e7053d879ec2ff617270533823ec124e5d510ffa878443fe24690b0b8c585429ba0b2706338779c3d1a2b330b4583172cce30c010fc48585429ba41b10ab8875c4161e178104e4946c480e215550b9287c94a2422b330ea885f9c3cf608fb04938219ca0e31e113038c2874181940718b0a87e14170a1e99044c92ec410f61de7060b8acccb7631e8b0b458764a97630a3d0ab385c5c12fa2c0115998842417ce17e7053d879ec2e4e0a67047d9a5442f1a16750ea89e242a3630cc73f9082b1a83630c010b0a828f42c666f31159987a2c2aaa24291baf8538c3dc61de30ae78737c39fe17ff3ce8992c4198e71d1043d85d44407164b18600982c42f0a169905a087fc43f76087b05fd582c6147a16330f718778c3f096f3186008779c17ce087b053d87eec3c8e2e6d05a05acc6180216150520879043b0271310aaa87c94566617e70f3d8249c10ce45318a6e9e4c63cea5931850e85fd2d2630a051a3c524c6140a22f8b898c58549da22b3305b187a2c3f2a17550b45928c458021717043d8589c3cea3f3f0bfa528c6147a16330a7187b8c3bc615cf0e6f873fc2f7e17ff0af69e74415d250310f93957443cf616c70fc2540c618021f890a6e93744198e0ac70b63821ec14f61e7b06038741c3c4e16670f14831743d1a1e750b18825343fea1da10bb453746124a56e0bae8c25342ed155d18f93879ec3ff61ff0bce8c7d44e3a215250e7495b82e3a30cc72e20821ec3f0d41d18fc285e142ee2161936c053b463f120a3d0b198779c17ce17e70ff3821ec14f61e7b04bd87eec180e1f870fa38329c2ace17170bfd8791c158e172705338249c104e4f510f718778c3f0a1ff10fa887aa42f194f51860085854580265510bca879d43fea15a125a8c7e24413e35af046687d442ad21e28aea8c58cc29ba158d0f4687d44e2a165518b0a87d546c7e1e75151f5a5462c6614dd38a8c2bcc18b95151851e858cc29ba1fc30411831cc2f66307505f3829ec3c8e17270533821e43d1a1f51062e5494618021f89051e858cc3c5a5b91063e85f0c3f86082306398283c60ea1de705f3821ec14f61fbb06038329c3c8e08790ba887d4416821e290f3a858c42e995b918600828f48d421d510ba887d44ad4258910aea877542dbe1e413e48966442c4e315f0493566463fea17f53d48821ec2e2e2c01159982f9c2fce0a7b0f3d82b1c2e4e08fb254851a4611320a44bd48c5dec198e0b272548c78443d1a08990f56826b414897c918b0a855542e4a2b330bf3879ec11f609273c48c78443fe95891860087e242c2a4be10be2825542aaa1d950e9285c943e4a2b3305748779c17ce17e7043d829ec3cf61fbb06038741c2ace1ce70b8b8539c3d2e08fb049389ecc74be6111058785ffc16821e290ff695042c2230c01051e858cc3ce6097d2308829043c2266118b3a87fd28c230c010fc482d043c520c010b198268c12ea1ff50ed0856841742176905058260aa8230c010a718543c39be157f0b7785ffc3cea1509052987b843fea1d890ed0856842f9617690ac58597418b61e5b051685db297c3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb40a222c58543f320c5905378779439dd704585d18542aa08b16a11eec581163f5617d8a022c246413221fd90b5c93e167a5217aabbc2c773454b5578586038a184fb094785840085e242d92169d0ec8820f415621ecd0f9085f42fb0b16070483879ec3af60b67054b9ca12cb0b15cd1184516162c2a1e0505379286414ca1d910f5c855ac171616cb0bd58786c156217d90abc82652cd0b0ab104e88294c3cb15a85864e8273410794a858ee68eb92e50b2301140454a163f0e0b47131c50a162f120bdd0aae85b24990b1d9105585d21610021789061e828cccc0a1fd90bec82464d20a158b0b0d85d6c3a76324304e98574c3b7a1fe30b6d87b6c13b60b8b0fc58292c1956092b0b5d8312c176615810bf982fcc19421f2104ca82f743cd21f290b645a41610020c3d05198262c3cb60adb0ac0876f42d420ca1057185b8c3ed96605861e82eac10d6158b042582b6c3e7632430ede58816182615190ae98e19c3fb16c058bc4830f4146656f90ac585f2c1756161b1e7a87624171263f90e818240c29e21d8b0bc582e2c3f1617bb049585aec2d921fa9043482654101653f98b3282ecac7f372f9040050fe610020c3d0be582eac79ea57790ec482e243fb21dbd065087b0493f309db0ac08292c189561f985d5821ac2b16084b04c593be62c560c2b136255be61002098b0b1589b141856084b04359cbe63fb217d9048c90be62cb21580be7cc30f42a3e0c9f19148586c123664f98ac587e2c15b61fab0b9d876f4f6f217d8a87cc304c2ba640f98e9d822ec2b160a4b04c5858ace8315779861e874ec79ea7b798e818274ab6f30bdd0ede92de6651a175ab9bcc30f4df72158b0be5874ec64861dbd0f6d8276c3f160a4b203c515e6187a1fff1d82565e6100246790ac58262c2c561f6b0ac089b142da2082b0bbc87e2c2e7266798f6582ac28cf30801056585f2c171214f12a3c856044d8a16d10f1582ac4171617393a3cc23ac2ef154798bc48762c2f160b8b0fc5823ac125616c904e885b9411f1407984958312c4d895fb9bb2497fa2df730c3d04c5858ac15b626c50ede828ac64860a4b045d52ee6180214dd0ef385f9c10f61e7b0fdd8249c10ce793105a0556e615e22f18b2dcc30f4c152158b04c5858ac15b626c50ede830ac4a763ad8bf5cc2f3417461562b75cc58543a161e8b0fca8555416aa168b0f12962e4147a1633059387c9c10f61e7b0b8b87a1c2d8e2c010f718778c2f7a1d990bc2562e6b9b2158304b18318ca2720b4304a191ce4196e150f0ae782a7c39be53d93d9c51ce669da0a3cbd9cc28f42c6640390b0c8e7aca8721ee304f18778c2d5e178504028331c2fb2087b05cc87b1c599a09c504b785e642ddd5139851e968e413fa1d99054385a1c10f60a7b0b8b8579c5802087d0561568e6147a16331cf5950e43dc61de30bde821f42f0a0ac30563829ec2bcd5439851e8b0042e2e087b05fd8331c182e6529052285bf43b2540398fec82f64100a17f905cc85abc105e2c010f8b8325c14f6097b0ba38291c4c7153d98bc4828cc17561fab04358562c3f16084b04c5858ac11b60c2b0f9d82e242ee27ed9136287874123a0bdcbf6cc28f42f7e1fbf16008574c2e2e0be3043d82a1c198e0a4504fe87662e5b3353505ee54b6614be155f0a6f8b4ec3dbd5cd98600828f42c666d590a7187b8c3bc60cb70a8782c3c2b9e0a9f0e6f855fc39fe16af0bff8201483a20cc70563821ec14f61fbb0f1387e9c168243590b1f8290c5a3943598a6e820b4b9125930b6acc2004180214dd160085c5c112e087b0f3d82fec150e0cc70b1385e9c182e167b340c82d04ca521521050282874ef326f990f1f824bc3b3e15d70a7b828fc109e1fdf0eef9706410020c3d0b0c8546412320a450ac082f8c13160c4b0ac58292c3a7609db10548574adf33082d350c85fd2ef3308010bc4830f4f93241990ef485864148a0be30ec9855f4ab320b110b8887adc15620a4316bb55666bd321dcd0bc4828cced321e1d048e8297c2fba22b72d4c5066686326e992f4cc7734796d6e998ee69ec629d33164d2a0c5da66705a5a990aaf8537c49ca1edead4cc20042b0209190f6087cbc155e39b30f575f26610021789061e85a043d020a7105a485d243e921ff7048787edc2e1e0b89052185f2c145654810ac58292c2a320adb045d88cb43b797b1984009d4641302154f0fa78273c9a321e4ea18cc20042f120b111e9d87ada9a332da115195d466e2320a5f043f825fc2efe54810521944a45039711993c29786414861edf3f0ccb84454655e198fec82eac10d6158b0425858ac18562550bd0cc5604782a15d2b50cc20b4ea914a198bc4858ac3ed616c90b72827443ef15c19aa40944a4715a0b88ba0cc28ac4d8954198fc4853743d1a158d04d483172d0330c010fc4828f42ae21d711cf59bba43f095fe984718779c17ce17e70ff3821ec14f61e7b04bd87eec180e1f8705a387d1c194e15670e7385c5c15f617fb0b4382b1c2e4e0a670a7387a5c124e08670e8b8209c3fea17f50b3093ba2ddd31dfd0ecc53ba618021f89051e9a424889209393a74855c43ae209c90fc282e14d2a21dfd0bc6876642c2208d0ba74c30043f121615051e858cc29ba0b4114f885484174215a1050e8334cf25265293a9487c14b252097d0abe8324c17a617fd05c985b143aa616190faa879cc12e609f3044e82aa43c520ba90ab48233419460a050f12945a2e2d31f8b0bc5545a610021789061e828ccc152158b04c5858ac3ed60cbb3c3494ea43d7a09bd0b5987acc116e090f05df82abc2b0216c913628264415e20a652234cc6a43f957869840085e24187a0a33055e85af43d861dc304d9856cc126e1ff704df87cbc2b0216c913628264414ca1fcb1e9487ae2a7537da90f3b8263cc3517da98400830f4146669a905f485fa42a9e0a8f05bc87b94176569a98bc4902a4c3521f491df8586a610020c3d0fff982a42b16098b056d832ec815217153854876f475b217ab043582e2c1096156b041d830ac1446) (ReplayFast.packedGroup 6 0x7ef5861e85e645dd209d9058287df43e8a0c030ede5ebd6100217890ec482e243ee215290ac085c8415617cf59570820f2b9eb081d100c5b3d6147a1717044b821ec3cf61de705b38eb0411c568f5840085e2416221f110f5c583d614661e1b059d97dd6a6aa0994b7bac54643fb14f75861e827bc2a7a6c74b3bac30f414661d730bf196de2d6eb08010bc4874ec1176158b05258262c2c560a2b0b6482e243b1265758fb88b0228aeb0c3d051982eac10d6158b042582b6c19761f3b05d98574c13a617e30629876f2aceb17890e9d85cec2b161f8b0b1587b2c123608db0b64826542b3a157921425b1d614660bb3065d8562c14761d3b3c3ac744c2ba558758fec8546410020c3d0fec85f64123208590fcc9f6d2df6b178b0fd587b6c3fb21519385a51ed6103a3020bddac2004187a1fd90bec824642a320a59062c9f6d693f21dbcaedac5e24146615490424986d42cca0995048d87e2c2e7615d30eb98557417b961b5b55a826543c36091b05c587e2c2c761fab0b9d87f642ba61e19365a5aad610ca4cb50ac582eac14761d3b0fec8574cd96b15190e89532d614660adb065d8d4d417660bdd305a82cecba6a173ab85ac30f4c7f21dbcb05ac30f413a615d30bc992cd42a7a1d130b1d878ec17161f8b0b6582d6caa694b35861e876f42a321fd90bd587eacba6b0b8b0fc58756c3d965535b2c287672ca6b15a304c1514d614665ae5310293b94cc6a347905d5821ac2b16084b065d87cec9c6b09d30ae987f8cb3a96635840085e24187a54d50f40859c412e20b49058082524d3aa4bd50ac587d2c10360adb065d82eec3b7a6e450fec85f643a060a5904818216413a6173b0fc587b2c1236099537f2822e410161d5d0be882ac297ab0c3d051982eac2c361d3b0bec8265413a616650e81876f43db61f8b0b5d967563f260bb2b4eac30f414666ad50ac582eac3a7617d904e98574c3a0617f30ff199b563b7a0bb30f6d87e2c2d756ad5861e8796c15b61dbd372285f6416061d030fb65b356187a175b327c8236aa9ab0801061e828cc882a0cd50f6a85b5c3e021f3d3c8a87f8c2c266e95282a99954c6aa0bdd0bad8236c2b161f8b065d85cec176653558bf98274ac6ab1789051987fcc17660cbb055d826ec2b160b8b052582b2c17560a5b0e9d876ac3a5617d904568274c2d920b450a9487964acab15790558599561466545505ee9095413a60bf305d98fca45c320cbaa12ac74ec2e76158b0fc58d4d412363328aa2ac5e242eb61cdb0ac58292c2c561d1b199485b22a0ab1789051982124a32a49950ac5856ac3ed60cbb1a9a82ecc17ba08db0e6d87e2c1496082b0fd585cec3a361fd90bec8274c132a1df3042982ce43b121e590bd487de2932b175b164482f72a32b17890519859a413ca25e905ee5ba561466169d3c4a82ecc7e120cbb055d8562c17160acb05d58586c3a761dab0fec85f6413a6649505a285b943cb1649584ca822e4cd097895b44a87e4c13a568958bc4874ec2e761f3b0ac587e2c1096162b0ad5873ac2bd61ecb048d821ac2d920b050fec85f6413ca0995059c822e4ea2a0853046285ea415617515851987964e1521df3250c5e4562f120a330ae9874ec1676173b0f9d822ec2b160b8b0fc58212c1496162b065d8596c3d96091b0435828ac3e5a1fd90b4e82a742d920bb304f287624132a17a9045c82ac2882b08010bc4830f4cfca6e450bec919143a060b110b889be9413a56fe5851982ecc2bca166504ca59f9610021789061e828cccc0a1dbd0bec82b6c2db61edb0ac582e2c3f161d3b0ed5823ac2d7609d30ae987f8c176617f30ef98214ce90a17110f8887404ddcb1f790f2c53b96187a1ebd04de822dc121e173d3a4256b9610020c3d051995494c6ca1ebd0e7185b8c116e090f049e85cf4648666050e9d82cec2e761fd90bec8562c17161f8b04c5858ac16961eab0b2d87b2c123608db26629f3142d3a0c9d0ac0831443e420ab0b1b2c20042f120c3d0519921943d020a710f38825c43c0257a50e9d82cec3e76158b05c58212c15b60cbb05dd87aac3dd6171b0b2d821ac3d361fd90bec9de94155a0cad057e82a74193a1dbd0f8c82ecc3a6a0b030e818240c2b0a0af50f0a8737410154865840085e248f4a0b110b8885804af4a6fa58b9d87e2cccf177a586098f912af4b15d3060996f128f4b0c3d2d129f6942b160bab0e9d85f6413a61d0330625f6961466098b0b1582b6c197658a52cd28574c9a4a2c74acd2c2004187a0b3b0b9d87cec17161f8b042582d2c2cb61ecb046d821ac17ba1fd90bec932942b0216590f909b5143b7a0c13057e85ab45b260ab0a652c200414661ec10ae085ab43fc63e40ac52c20042f120c3d051985a74153a16c905d9827949a4a0b3b0b9d87cec17161f8b042585fac1236086b04ca87f642fb20965058c974963a3242f90ede5349613a61793306255496146609cf1a3c82eac2f561fab04358562c17161f8b0425832ec2fd6091b046d87cec13a615d30ff18584ccd895a25840085e24187a0a33066a87b5429be15010a9e96f143a760b3b0b9d87cec2b160b8b0fc58212c2c560cbb0f558596c1236086b0fec87c642c260aad0f9682ca4150a0a9d3ea256f16146609d30ae987f8c2c2649c50f8c87f64175617ab0fd58562c17161f8b065d85fac123608db336252716146616ab0f55826ac2b160b8b0fc5832ec3c361f5b0ff599b16176617f305f98265417ba169d04b25cb1615fa17190e7a90b162d421580be62c20043d8215c10556533161002178905ee832b43e5a09c10f8c827c4150a16c90b3482652c18b1789061e828cc2ba67545060987f8c2c26169d0ede82b6c3db6158b0fc582fac2c36092b0b5d8b812fa8b16c91d0282ecada8b0c9d207c9d516187a0a3304e98574c18261fe30ede82b6c3db6158b0fc585d6c2d762a6105ee5b91610d64a45042587f8c3e7615d2a322c30f42fb263f90e8188852948b0a3305d5821ac2b16084b065d87cec1766179304e95d116179a0b3eaa22c79443fa2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc510484876c4156216dd0f90822842fb2174504768300c12a55edd84008207c2c1a0c9d0ae6877743b6215b10b2e8564419a215810fa685b443f4609aebe6ec7d8c11c675f5040f99614d7ea0c2eb26ed5e14943a1efb0efd821ec3af615670b8b8205c501140dd861e828cc3ffe7fed35ce832f42d7a1ec30ee1878f4167a09bf2ace8e714893a419d0b2185f2c3f96082b06158562c17161f8b0425858ac11561e5b049d82d2c2ad6165b0b1d87b2c10d6765cb72ec7cbc9cbb1f233d785d9762fb21fd93dce820043c1a605d2c2e92976b8ba15810ae08746415e209130b565717610020c59065087c842d4209530ad885b7411d9585d840085a743dba1db1056083142c0bb08010bc487ae412321d910ac085b2419421f21266651e763f321580bdced15b4167d5b9d864e92072d73b0c3d051994274137a1ce3057185b8c127a173d05df9d676e33a559d8bc48262c2f16158b0fc585f2c12567b1cb8cec7ffc893a1643274e5067610020b890ec482bc458114e9d84009d2742f961fcb06158562c1716084b0f2d8596c10d617d90fec9f3142b0209090b5087db2e93b26c505c49c5343b11449d8aed85f6c2b16084b277c5227618025d1d0fc4542762f1233191df8832ec1376158b052585f2c3a56731d0f279ec7617121d890b04853c42d91731d840085e24c63b0b890ec48242474d95d1d93a6821c43f62083106188eb841681451d903c8546413b1591d866882ac2d23b08b50a918324ca039511d84c8826e2c23b1f890b0a858cc3e4615650faa8d8fc727e3bed129f87c4c3c520c150f395287618021f8913a68ffc410e21fb12a22878a2d83b1fbb0b3d821ec3cf61de7044b8a022f03b1567043d9a0763bce45eca40ec2b343cba1ddca80ec55f42ffa401d8b0c982a2ffdb08010bc4829c4d7d94fed840085e24b9da63ed3ef6829c42e926bed8ffb8243c77e2278d065d58fb62c2a1f250f5b5f7b6dbda748d04cf5b7b68cda161532f687c942dfd65edba469fbb28bdb1f633afa8238ab3db0c01051e8779c2fce087b0f3d87eecb5d97eed85ff8cc6477e20cbb04dd8562c149617cb0e959aa32b5db1567049383034101a08b5065a825f412ea0b40ae76d23b43f7e099f0f5b85c3c2f9e0bff0b7f8ef12b1db1f6318408238a91db526d34b6943b688da1632b076c2c8c458140edb5b69fdb611c61de70bf38be8410f61e7b11b685c5c3a2e4facadb6ce8cc2b016b6d9ce08548c16463f9f0fb158db6aada1db0a1b6c585456661f230ab282f9c6e120878aab6c26443b223bf8a2b6c32742b9a21350eee5a5b6bcda09170e8b821ec3cf617170bf38f842bcdb0c3304199c9b43bce087b0b8b93eb28cdb1f4f04e788ba468f16a6d8a848762294db31050ac25c9b6e8da0a3ca936c329411ae09770ac782c7c2d3e3bc50b0f5d1b63ec608e304418b91288db156705b3821ec3cf61de7048b8225cc0db1f630471830cc10661cf3116053eb6147a16330619820cc19261f131de056eb6147a16330ea982d4c684153ad8b0a87ffc3c5a68ad04ff85cdc2c1e1e0f0b6787c7c3ebe1e7f047f877fc77e23319040e832ec1376158b052585f2c3a565bcd0f9287ffc41e20b890ae685dc43e7e0a930f9a830cc122e1517043d829ec3d4e0ba71f74552b6500a4bcd043d8559c6192448cb456d6cb413de1def0b2f87b7c103a1ee10b0a87c94a3ea30b10fb18238c2b9a75f50bcf56cb62f120a332b1683294134a1e1f04cf820743dc2748d2696d47d43ec608e31e4c8308c122e087b0ab385c5c50123501040f830bc2f226585119487ae29c5b0c030b0187d12ac5b782d058f829fccf1a16fead16c20042fb21fd9062c874642b01622d84b5855ac2b160b8b04c5858ac3f963c0caa16c7d8cd7ea08e2a216c562c3ed5782d840085e24df9a0a710b388243c77e20cbb0ac585f2c2b116fcdba6685984db9a1eb70be782ffc66325bcd840087984d9994bcd86008561c2c4e0c3906068203418c22208b6e6c2074939a0a370ea7875fc859945cd8fdd8559c57823149224652736100217893966874442e221f11062b8235c116e7ccd1df8832ec1576158b05c5825ac11d6758cb966d1e342b1e169f2166ccc6473b17ccd8ef389ae4bd196ccd8fb085602999b155d0f345d33618021f890b0a9b5342ae20b710fe4820a413921f0f040e87c942c6614dd28fa87d8c11c63c99048b8545c10f60a7b0ab385c5c174e0a6714048fa642f5a16f3052e5b536f89a0ab70b4f875fc17fe081d0b0a87c94a3ea5a4d0fb15c53610021fff0b15824ac2b161f8b05d58576cc152178b0b2187b044e0a1580ad26c58543e4a2cf11e4c8245c10f615672c465f13677e222e9198c832ec157616bb0f5d826ec2b160b8b0fc58212c14960acb0be5825ac16360b9b0475879ac3b361d2b21c659e36103a478dba469ee36a3ea5b8d8fb18f264122e087b0ab385c5c4d01438d840085e248d1a0b110b8882ac2eb1b16330fb18238c19460c230fbc9a3d416ae15570bd185c8c3a4622250f3957a363bce17e7043d879ec2ace0927224651a36a91a748d0be79aa36100217890b0a8762417121d250f778782414122e4d0ac05d2363e4a1614aa46dec34c91b16090ec45123654120c00bc46c55742ed9588d8fb18af04122e1d17058b821ec3cf6097b0b8b8221c3f8e152716e4885247de22680bd86c5e242d92690d0ea787dfc103a4e0d0fb18238c53d22bc1058b825ec2a4e6ff50e9f8e7842b9a2cc4b486c7e242c665bf5040e95fd43b4a0ba50ac7998349c1b17e70f3d8745c7ed1660d8fb18238c19460c2314f48af04122e0b17043d825ec3d8e152737fa8307c73c20a3d39fa828bc2c721d231b80825f42b5e0883054182de4138a17990eb75bfd6147a1f350a9193a82afeb51f50fb18f26444f20916adfac5f3cf5e96bf58b918748c7f3d73f5861e9e7d4df6a08510506826e4111a1f7d1a145d7d6164615231fcf597d6164627b2a2fac5e6416f179f59cf082144159a0c8d17b48de12a3eb39c119548be8446d9) (ReplayFast.packedGroup 6 0x7785170887b2cc4060af50fc585a8418ea1fab3989c76f415fa1dd8b189c5e2414660ac9065282a942d4a1ea504d28335c3cee157704c7827bc3c3e151f0e8f8327c153e16490ea482ccc19666a830f0687894a4254613853c854e2f427080105658326c942715b1045082bd2a4271615061e9a28cf346099f0f459b98c3caa1e050482826bc185e0bcd32b185fbc8fc6098b0ec58562c17160bab04b5823acfb7a45790b019cff28fc70801061e87ffc96c61ecd24718265413ba16dd397182804d07a091904c8825ac2ad61d6b0ac582e2c3f161f1b062d8796c127617ab0eed8792c13b23ad90bcc8590c14ea09530bbe82f0415e20a2d0eb65cb8e10020c3d0ac087e642da21d790fb5853ac2b161f8b2ee18552c8af20a0304848268291c70801061e8586c3c36091b0ac582e2c3f161f6b0ab587eacd07a7dbd0ac0915e43f3273fca5b1c2004dac61581341e826442ad629810ed85b58e3f3216d10ad8886643af1656384009720c3b9a0adb04ed8562c14960acb04b58312c2b62683d2d415b98e3ffe43a32e418310c15b609db0ac58292c159617cb04b587f6c18960a2305e682bb4e91a506332318287aa8c720cd0ef35918e10021d8905c482bc42b0217210ee6856c2a0c708010b0a87624171209090bb8856043d8278a90f9185594152608e31df68f8b2974751f5287687d8ca4062808a1d1c5fbc105a79230f769da8ce91a45a328d18287a8b47081d26965e68e3e164a8304ca8d86415b571a3919c8589aa347437d20ce820ac3f16091b04ca955f49fd976a38b0a830f413161d8b06258562c17160a4b05658586c11d609db04ca92a0c3a16099f3a469770c8af21603040182de4da4568a38b0a830f43dda7f4304cf87a2ce91a6b430bf7820b4d046692304c58312c2b160a4b056582eac2c3609db0bec826543b7a08593691c26bc3c0a53ad24768287caafa79238abd8d804d8396923b91194b0cbc460adb0ac585f2c2c364cc2af11c30f4147a1dbd385a87ff4185e1f2315999ebc43bce08b51d525c88e100216150f0282414135e0c2f37da87e2c3ad614eb341e856043f3216d10ebc5a08e2c2a0c3d0fff858f483865dc30ac58262c3ed60c3b256187814120a09af061787b34df6a15190b5187e2c3ef21d6b0598832e2bb871615056582eac12d6161b3ede82654185e09050f918b2d4a75a7f6d2abe8287a8387598325618262c2b161d4b056582eac12d61fd93ede85c6418a21db0a561d930c3fb252c38fd5821ac3f16084b048d830ac9987099529d690674143d64c38400858542e3215190ac0830bc2aca15210f919bcc456657f438f85826542c36091b0ac587e2c15b61fab0b9d9ca0c45f16b438ee69550a96871d8905c4832843d821580a1a1c21ac18d6084b0525830ac133638ecaaa1c2004b88672430ac58262cac861fab063587e2c14961ecb04cd856c42dea0af50b1a8f98aac870801061e87f642fb20afd0b8c9880c55497243861e82eac193642438fec82bf42de95c43861e97e0c13161d8b06258562c17160a4b056582eac1936448304658276c2b6250830ede57e0e10026b830ac582b2c175644830ed887f64b7070ac10ac05ae0e10020c3d056d876f4cb061fd90bec859642b020ac10ae09880c3b61658386358292c13364d02acc1c20042c2a1e050482826bc185e6fb52c3a87e2c17561ecb0eb58562c2b62683d04c596a0e2da21580b541d520c103d4a839634830f2e5070c3d3e7c873f42ba54283ae4185bd2f907380d0ede5720ec8060c3cb641d38b418794c838bad975f411b554838ae687894be054483840082b2c175668838ad887c842fb17083864e87cb2a10717831c0685f6410b217d0af81de00c2fde0aed2881876c42b6215913a81830f413160c4b0ac58292c193609db3e81d340c3b7a0c4313f65340e2f062d94ba81c20042b021721061e876247c3a17cb062185e0c6db15103861e82b2c3d9662030ac587e2c3faa098b056d85a6c3b7a17831b265680ea1da51f50fb18d404a4072f991e4c5880e187a0acb0f658562c3f160adb0b4d85bd4c8070c430bc1876f2f0070b752afe82b2c2d961ecb04e58562c17161f8b04258262c2ad6082b0a8d826543a161f0b0f7685f3486fa53fcb9fec200c16f153fd840085854143e5b2d0482830bc3b12683d1604557f62c2a65850ed8856c4185e16910ac883344120a17cd0f7694bf41316158b0b0d826543a161f0b29d68b2d4133e0a1f27f69d234aaf952fd8400856042a4216d104d787e8ca9fa1d0b17bc553f618021615051e858cc596a239905a08779c17ce087b053d8749c194e15670b8b8791c2c1a174d0fa6859d412fa1d2304cc8838c18f21f5d145c50df615961ecb2ebec562c3f16098b041590672aafb0c3d2b5e8262c3b16178b06258562c17161f8b05258752c2f9616ab05d5825ac17360a5b0bad8232c2b3609db05c4876242de20af1040482424bf7a081f064e99614b73a15cd103c828343bba15b1053685f4410b21dbd0f1a8743411fa1f2cafdec30f43c1a75bd3ede876f43ffa45ed3ddec28f43bce0be7043d829ec2ace14e7348e825f2fb7b0c3d0a8c87f643afa0ab8badec5854185e207916c987c8c5666156505cc82ac4f5e21de73798833443bea1ef5043d82dec14c156bda0ce85f2c3f96082b06158562c17161f8b0425857ac3cb60adb049d82d2c2ad6083b046d821acf9ba1de705f385f9c3fce087b053d879ec12f60c070fc387d1c3a4e0ca70ab385c5c2ff615070f2382b1c14ce14e70f4b8249c104e5edd0f06918f43bea653d272e830baca7b080106009a0f42b02152105a082084fc7a3ad92e2e82762fc7b0c3d051e854643b7a1ffd2b1ec25f42a46583ca31ec200418020a3d0fff9c0f4d07a15810a9082d04196a1ff50b3a825f42afa1523051182ae42c32583d864985ff2d07b091904c8832e2e07b0c010b0a830f4147a0c2f0f91937742e820b410f3a87fd417aa08b504be87ff42b461dbd0b8c956e4c23a15650b4885e54703d4ddd8400830f42b02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c330bad8236c29b6158b0fc58212c1316169b04e59284c2b01406ba6d982002ff5745b32cc9970cc2eb6328d275955eae187a0a330b6187b0c138615c30ee1826cc3a6e0c0f058f829fc3c7a0b3d0a9987ccc925608012c9597aac2eb6158b04c5858ac2b0217891294952ac60715eab840085e24b15628692255952ac2d92162b0f158562c17160acb0be58326c119633b90ed885f44114217212dc9552ae88a60b9112c0512ae10020ad11712562aea15616ff0f859c2ae950a5432a855c20042f120cd31da4856c4159616cb0ac582e2c1316094b04558796c1276179b0ac09114c2d9208750aae8742411da1e6904d082d1412a5652b86048d9a28a5717d538415e4ae3c323e04ac95c56444b0245d2a495c3004167e768b0ba09462cf246662b05a05b8ae3e461d51102b8f69c11c5662b8f129df4c148616ff1d1882004a39679cb0ac5858ac1156682b0f48876c43d961f8b041585a6c11ea09c105c45a0ae2f124a190b64829bc17521fa30fb18779c17ce087b053d8309c2e4e73cb23c585e2414d26b4b0eee5cf2e2f121e2d051a823d42d361f8b0f65876c42b626f4b0534822743bb979cb840082b2c19361db10b60823d2a39708010ada85dd48a96434b2d65858ac2b1656cb856585f2c3b620cc105c456b2e2f1216c905d48274414d20a6f0eee87e8c113a1f630ef382f9c10f60a7b061385c9cd6961e2d37a5876c415961ecb0ac587e2c131636c4b7a5c28f42d2209910f9787c8c66c6178d05fe826d2d6971d9d0ead82e2c2d961fcb12a850d2e3d221db1056587b2c2b161f8b0b15820ac6aa5454b8bc48ed242b620acb0b658562c171608ab0fb58592c2cb6478b049487a44b31609bf2125829bc3ef217790a8a87b64107a0b2905e05092e3f1216150b1987e8c3c621f630ef382f9c10f60a7b06038329c2e2e36cd0f4b878a4119a1f230b2e87d743bba1e73044e87d945841478b8bc4858542d924a190aae829bc3fba1fa30f18854543ec62aa90ef3873bc10f61de50eac82d1c3bf1598b8b4e87bc43bba0c6d04565462e2c2a09050f978246413221db1119485ae2ed1708010b0a9a22c3c0a0905053787cbcb91615810fcc85b442ef221990ad85722e2f12098b0bc58562c3f160acb0495876c4722215b0b445de48cfe15488b840087eac2d3617d90b5082bd2fe1708013605858ac1256158b0fc58752c15960b1b064d85d6c2f1615810a90820043f1216150b19876c42b6216d10b488334411420a6f047a87e8c17aa17350fb1997cc3bce0be70628821ec14f61d39060387e1c168e17170b93824e42bf208150ff2879cc3c527c0b8591821742f196c0b84009602c2b02098b0ac58b6c288171f870f2389a32b0170c010a9082d043c4a61730ac58796c10ea57f3046d87e2c10566bb2abf9c5e24e5e615b10b6587b2c17161f8b0b8d85a6c11ea173532f985b242aba1d090eee824b416d965f38fc485854147a09290b4e87774107a165d0a8a9b58c14de1fa30fb18779c10f60c0705a38289c194e1e29049887f94a0e572f3840085e243f1216150a6e833442e420ad10b6885b2414de09290fd187d8c3bce0be7043d829ec180e1f8705a38791c2e4e0a670f1487f942bf209390f9185d443b121fcb0415830ac17161f8b042585c6c3d96086b0f4d8c76411ea161905ea85cd418f2178d0f1687d9418b961738bc485854147a0acb05d585d6c63b21db10ad8858642d220cd1056885b442d920a6f0ec885ca43f461f2f0eee87d8c3e46165d0ef38838c10f61fe505a38289c194e50738efc823343d061d74bfd9c20042c56092b0ac587e2c17560c9b0bc585f64858a0af4b5d9c24243b114bb3840082494148616f50ae087f62fb671ce522fa576ce100269d326d9d554c2b02178b285992a128b6748b32e4193acca366162b3f59954caa36778b32959832ecfd6708350ac58326c2de94eb3861e85d6c11b6158b0fc58262c2d36364d0b7a9cace3faa1dbca959c2004f1660cbb0b5d8562c3f160bab058d8326c2f167f330ac05e2ce2f120a331df88a19291671edb1d32942ce3f1622d8b059c5e2455420a32bf99c20042f120c3d051985bd415ea0c750b5085f643bb20c95057e87f74107a1dbd0f6d8e9943f1617350b5d8aa82ea67175d0b64554ce10020c3d0b15824ac2b161f8b05d58326c2f161edb0ac09720c2dea0af5063a85a84e6255633861e9720cf90546338ede858d42b015a33b7e98262c2f16158b0fc585d6c12562db12e19c5e2414661e1d048e87772a86708010519826cc2dfe1f0b04928290cef0a2e113be987b2c15ea50450ac05bf4e9aa65dd334e95df4e100273d30ed88cf643d965bd38ae087e2c2d3616f4b9e9c2004158216c10fec8c0342de95dd3a6e99674c3b614dd38b6582e2c2f36744522e9c5644106a3e32ace9c5644e88969d3b3699664cb9060adb0f6d8562c3f16175b049585aeceda73bf111f1820f2cda708010bc4828cca9a61e1d048e8777411b614db0fc58212c2d3609cb0b7a85b043b6154d38400830f48ea60c953bc28b84415961ecb310182bd42b161f8b0b1a8570415b61fab0ede82c0c3bb1475384009cd4cc40616c10ae08cf62e6a708010ed89de14158215150b8a88ba43fb14d5384009a54c2b015553a9c99e84c2b160adb065d9fc4ad2a70c3d05199fa4cb32653930f618570cb0a60acb0b6587b2c1396158b05c587e2c1096162b0bcd820ac29b60bcd0bc482cfc88a616c92a2989d443fb95453864a830243b11445385c8826743e195853840085e242b621db1045085c8415a20bcd059f82e442d92162b0ac585f2c1936175b2dc9c23d42a1a083d064a87622a72717892e4182b6c3db633850ac587e2c1596175b0b5d876c477e22eacacc9c5e2414661e1d048e821fc3bba4b792e415fa4e1002178905199e84c2b160adb065d82f3499267f130f0e824742a7e1ddd046d894a43f1608a10b4d82bd299270a3304d99124c10ea0af4a249c20042d36099b170887e2c14960c950f65831acd1057f138400830f477e2) (ReplayFast.packedGroup 6 0x17cb13dc5e51e147a16330a9182c8c4371714785d18754cfd72304b0a855f91e17c614f2af23c58cc3bce3bed043d87c4c7aed66478bc482b6c3db6158b0fc585d6c1256753305ee5891e2b42174ca123c5e2415b61edb0ac587e2c2c36092b16e05911e3ce64447859187c4c10ba09f2b423cfe7c8e7148478fc4858cc29ba15a90f7983172ff0f16330e8385c5c2ed277878fae879caaf0f0a3d0b19825f48e723f3905b35ae1e178e0827043d825ec2ace1fe724435f61e15b61edb04ed8562c3f160a4b0be5824ac18963c0cacc3c77ec8d0e1d7b0f218205c8bd961878b649061e14ca169d045457a1e4d021f630ab38ad0410f61efb244e51a1e3df61dfb043d875ec2ace0817244354a1e180e1607043d879ec3bce0b6724435321e10020c3d043587a6c2fb21fd905818570439e94887851e917b43a86097cb043c2b6c3db609db0ac587e2c149615cb0be5824ac18967906bd83c5e2414661fff05ee821a42d9214f10478874a42a52151304ca832e43fe61e23102a5141e3ae60bdcbc83c5e2417123c0d13628b20ae20f17890519873742d3a0a9d1ccc85b22dc0f1789051982ecc3b3a17f30f9482652f40f1789051982eac2f561fab04358562c17161f8b0425832ec3ab6091b046d87cec2ba609d30bf182ecc17e617f305ee826543e521d9cbffdc28cccc0a4a450f19915d2eff74b43040055fee2c2a0c3d0519975ec3a161e8b2afd87af4137a1ce305598243c127a173d05ff82494cbb555fb861e828cce3f60abd0b5e826cc3fee70aab8fddd3ecf9f652d9277d857dc2a9e6e6b2e1953bee10020c3d2d7d856dc12021d3d3e1d56bee10021789061e976cc3c020c4928bd85c3af9f709250f6f85c3c2f9e7c6aba7dda3ec124a177f0f6f85c3c2f9e45b2b47dc2004187a4f7b066a82b5414be1edf047a8290c5c294f7bb3bd857dc2a9e7faab3bdc2004a6f64b7b0adb82404f8754b7ba2d98e8d42e1d537b861e874f441ca170f22d9575ee10021789329d85a043d020a710ffb9e5ee121e673aacbdd6a14193a17d515c087d6aa2f70a43229a941ecd9aa083d0fee971ec19361e9b04cd963ac2b16084b052582b6c19761f3b0635876f4e0f62160ae3dc30f42dea0af50b9a82c6c2e36158b05c582b6c2f561dbd383dc2c0c2fb1507b861e9f2ec3f1608db041e9d2ec2ba61f3b0425821ac3d364242bdddc20f43fba0a9d36dd8562c193663bb861e828cc9a06095d336a5b6ee14660cbb1f205d6ee187a175b0fad8236c29b6158b05c587e2c10961f4b0fb582b6c16961fab0b4d8272cb9061dbd2b19876c42b620af50be88314416061e0305bc85ce43bb17cbb861e87eac2d364242a65dcf904146574bb861e828cc29fa1d730b7a8767415360b8b0ead5c2ee2eb61f5b046d8562c17161f8b056d85c6c2d365c833bed59cee187a1e2505c485f2c1856158b042582b6c10d61e9b2e4187f642fb216f5057a82bf4ced5653b8400830f49c760cd5056a8297c2abe14df309dc23d41936158b065d8efc45c214e3babed8553c3e9e09cf0f129e8ee68f20bab0fd58562c3f16162b065d8236ceda57c3b8be787c2c124a0a43229a8d1e4175617ab0fd5831ac2b160b8b0fc58292c2c560cbb0b8d8236c133678b33bedc5cd42de957dbaded8538c2afe1cff2ed956f6e187a0a33260d8738c15c616e3055985acc127a173d049985ccc95b67e18b2eddbb6c10020a430ae9998143a761f3b0ac58212c13161e9b25d985602ddb7080105218574ccc0a17d90f9d85a8410961e9b057a52b6e2a2a1715064a9ed6c91b644db0bc497a6c2b16162b0b6482b44ca5544db840091d6c96b6158b212d5236e133a5f5b33ad87e443ee2446905c457d6e10020a013bad53d6e11e2435abbadd7a6c2b16615ab3adc20048eb7251d0ac05ed6eb4367c5b3b2d9f56a96b717890b158796cc4b616c8a1add29b417117d5b8bc49856c2b1617cb058d8556c2eb60b890ec485cd411ea1e6d0eee9456e16521d9cb0adc200413161e5b0ac08242410ea1f6cbb2dc5e2484b6158b0b158796cc4b616c90f4887dc46c8a1db0b12dc5824f119425bab6582002f8b70801334d82804146a08f50eda93e6ce0b6158b05658296cf8361db0b82dc7ffc2c5615ab05358796c187616a32dcd53e6e3d22169d0f78876c4115a32210b6556e6e2f121fff0b64855742eda17a90584856c42d961ecb05c587e2c2ad6165b041d87eacf8367cc505118276413721e590b1c92862fd3732210fe557a6e10020acb0be5856c42e421d88b34dc20042f12671b0ac582b2c14b615b10ed893c6cd13616c90f15824ac17161f8b04ad85e2c2b0208750b9087db2d13708010bc4829a415a217a90bb68560412b60b8b0ec553c6e2f1217290a94832b2ce3708010bc487ffc1316162b053587dac3cb60c3b0ac0821d43eda1d6d0b90832843a120add0f2e856c42d9216a30b6587b2c11f20b8b0fc5878e43d56156b0b2d820ec3f560cad0511827c441f15a1b864d87a6c2b16084b04c5858ac1856731cbe0dc2004146a0cc105565306eb46657ab3e355506e192a5deab20dc7894dcd66ceb2ef5820f43fba3d3127f591dac2b160bab2fb58997c65994feb8400954cc2b0232cd17c88562c3f960c2b056d82e2c10965c830b8d821acfe655deb8a8a85c5477e222e9065d85aec2b161f8b064d87b6cbed549eb84c585e2c2b161f8b0bad85aec107a60b30fee53bae197676eb846d92baaadd70adb0f6d8562c3f16175b3575c5aec95d7083d0fee85e241466095d0aae8d642b9d7097305d95b3ae13160c4b0ac58292c17560c9b04ed97daab1d70c3d054d8266c17160a4b0b8d831ac640a1734afb5c30f4b90672430bec82bd4ced70b030ede51dae100217890519858ac15b60cbb2e418efc4107a1fdd22b585b242b3a1f2905d987fccc2d5456b840085e24146608490b348d4d411e6616b84ca88ba412365bd30fec5b9ae1002175b046d8562c3f16098b056d87eac2d365c830b7a9222c3fb2426b8ae085602f8d7080134e9901acb326))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e77a8fa97a343fdd4e778fdd855ec10f61d7b0ef38245c3ece3ea8b53bc7b1411a54a778400830f4b9062b250fec974942fb15c778a8a85c5477e23319065d826ec2b160a4b0be5874ac781948778e7885602e0ef1dcd3e35541de2c2a09052d01501de18020a3d04ea857542fea0a930a938e2a4186547b78bc49d4dca36e158b0b15822ac3e360c5b0f2d85b24145a75b726dbc7734c83575b7861e8582496b6155d05b6879a42a060bd10ee8829d2a36f08010bc487ffc2f960bab05f58586c2eb6654704ca87b043f4a1fd91d6c992342d92092b0fc587b6cb9061fef061f85e24187a16c9049587e2c3db65c830ede820fc2c7e17df0e7b82e7c2afa0a93391b858542bbe7b37049782414966d7b379f948599412ba7216a59bc28cc12ca092f04b9823cc3e46083d06669b19cd08d7537840085e242dca16c90b158562c15960bab32a387b0419824137ab2a82762fc6f0a9306198a2a410894e37840082e245f1a1d88b31bc5e242f96161b1226568de17123c090b15528de42927fd6b91bdf0dc29b6084b04e5910daf86f74370ae68b064f1654c378a81829d2e86f162b0ac582b2c886f15cd1bcc5e0de2f120b890ec4853c4572170378a6d9e2caa06f15cd31eb580de3db6173b3eeb5ff5ee7ae4fd732eb922729faf0c070b038241c10f61e7b0ebd8779c16ce0a97143a5cf5e2cf63fc51c4858f5e74ea3a653eebd2a0c2ba55dd785c18210ce6f14dd78fff875e4cdae1778b2ebc7bec3bf6087b0ebd87eec2e2e0817160097a1ac3af0c0104068f7243cea2800b76bc3004147a09d50aea87fd2cdaf1ee50b5151b5eb5ae164ebd6bc5d8471cd5ad78f70820042f1216152dab82fe4120a1e05064785a3c15d25197230b9785c3f164a8305c187b2c12561d6b04ed9981414960c4b2c8b829942d9209d10558822e41322479d04ec56d5e8b2e1d390f919215c2d1e17f92cab82ba42c2a51570ac18238c17ce0a7b0f23855942f7159578b0a85954580225eb0bdc5455e10020c3d051998d94b0ae7ffb0fec85f6410b21f990ede82b6c13b6158b052582cac14761d3b06258574c2b021d190f6082b043a260b730eb9822a4848d585784009ae5c187948578b0a87e8cfd2e17630ef382f9c10f60a7b05a38791c3df215950bdc51e5e10020c3d3ecb9ae5ef40e1fd90bec873f42e321f993d0c5f65e187a7ffb0bec821643b7a0adb3ec399c5a8b2f0c8f04029465c3f16092b16509065aa32f1edb25419bed2832f4617304b5fa5e2c2a1f9516008a6e43df176978bc4830f414666fb53ffd9eed4882a1f8b23228286c12360b5b0b5d876f4cbce0adb0b6d826542b160b8b0e9d983d42ba60bb337f2859a4cee96097861e91c5cfff646450fec876f43c325717856d99c5e2b1643f8a38bd2a0c17060adb0f6d8276ce6f2158b0fc58292c2f96155b049585aec18960b890ec49979c8e8e79a2ac8bc2004f3464247388bc7644156216d104bc9a0f42b015e17b7da87e2c12562ca1230b9ffecb0e94617842198814da8d5a178eb99b81ad42f0a7b0b9387a32e42f17892a2a85b2417ba162b04958562c3f1617cb0aad85e2c833a1d9cbc0bc5e24171226c528ad5205eb1da1632b80bddb9c2f11501784ca8cc642c36091b0ac587e2c2c56082b1e0655f9e104e6b8704bd8790c3fce45ecb5f3c20843b314be78b32829943b3a72d8b1f3c7e242c2a159505f2827cc10ba1e28baf3c5854164661c6b2f3c28cc2cca0a6505d987674cc8d49e7845d9879c14960a2ab0f3d9234d6e941e785d985e4c3b795ee7861e87e0c3b061dbcbb73c74ecf5ce158b05328ac62f5cf173b397387e2c29d23648b973c5e243a76173b0ac587e2c2c56091b16508b702e9cf0c0105a8821743b521e211c5c5639e18a609d2b473c7e242d5208d0b873c30043f120897054b879ec3af6167b048382d042c621e28b3b3c78c4de6147678b0a9fd1c2c655b678fc4858542c661fe5040a878a4180e0907043d875ec3bce0a97141c85d8acacf0801061e857a43cae1db70ec787e3c169e0ccf0ee79799afccf1d030ede5799e5942162b0495854ac2b161f8b042582eac1936178b0f6d9720c3fb217d92963876f4990e42f8b633c568c3c863bed0ab15519e2c660a070483829ec3af60b97054b8542c3ce550678fc4858cc180e171733d39de1c3c514fa785e287b9c12f615c6b3d3c58cc2e2e1d970f398754ce0894ba793ec85d6ae74f178936d3828cac74f17890b15822ac3cd216c8b6d3c25742aba3ee0bad3c7e242c2a0a3d0b19917b4d9ea1de705f385f9c10f60a7b0f3d8559c3d2e1d1704be8324c17a61d530f3982d94888e29670faa52a9e2c2a16330f2182d4c8bda1de70ff3821ec12f617170ecb8209c3ce617e52d9387d52d14f0c072943821ec3c86681cb053c75442c2a6927052a89d34180e234d043d87e8c3bce1762bd93d88b4f2555b278fc4858542b2a1d652993c542c3eba1e28a193c200413161f6b0ac087e642ef175278ab5875ac17161f8b059d878ecf0e96927851e87c8c3aa27bc735139271c2f626e2b0ad187e8c3df609fb26a3821ec14f609fd22055a89e147a0a3106189c09c8bda17630ad1855349a8e1efd04fe85634164e08a7043d875ec3f0e1d4713465c09e3f1216150ef382f9c10f60a7b060387e1c3c8e1e290a9c85d9410f17bc7860087e242c2a598720e385ec410e20a310418830c4629a08211f6687ee42eca15390f148291c12f61e06a4e3c7c8c3aa23da70bb15871e16ca27b2a0e3c591c3c8e087b053d8559c17ce48870ad185d8a8d8f0c3d37da90b1ca58e1dbd264387c62a58f08013962830f2858f080114528746485f16cc785199bd1c2eba53f904ca5931ec88e1e28a263c2e8c119978c78f6d9720cdf6968c78f8982f4a918f08a313d95c31e2f960bab0bec9dfec3fb17f4785458222c3ce56f478bc487ea418d21669388382f728e8f08010bc487ea4caea16c8a5a3c5f2c17561d3b32a382e243fb216850ae95b51ef40e6f74a6a3c28f412fa284d3c0e5951e2b96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a3abdafc5a5476655b5f8f12828145a394b5f8bc782d7c140a7c6ab1afc245c3a2e087b0f3d85c5c2fce4816baafc545c61520a44b2afc200486861fd90bec9dfec1856084b0f4d82bd42dea16a121355797e15c20b610ac05397e2f1208c93b175597e10020c3d066a82b5413de2fcd047a5297e100a09d8b92fc2eacb8be1faab12fc57344f0a2308be2fd64bc50e95c5f8ac587e2c2c560cbb046d9e2cac8bf08010afb8553c14be5c3305ef85d6c15c20b61130c5017e13c215d6bfcfc262c2f16158b0fc585d6c125616bb3c5951e7e2c2a08e51be456e7e1002178905d587eac10d6158b0fc58212c2c5608db0615970ccd33e599f05c4829c45f21599fa4cf87f72d33f083d24cfd70cc3e16170f1e925867e187a09d30f698c90c16fa1d12a74fc28f42c6617530441879ccebce0b230f4b8d9643ac5729f85ce82c8c7171629f9e928ecca853f0b0b0b85854542e2a0c95269798db2a93f265111845927e4612449f85658272c2b16084b0b15832ece06d509f8601875b2c13f15150b8a832542d2a3bf1198c832ec1376158b052585f2cb63f1d2b398e5ac7e3e821580a58fc5e24a43e17cb0fe5820ac2b160b8b0fc5858ac3ab61ecb048d8236c97ce09950a7282b942bf216c9066893212823f1d530bb75f87e39ca521f0be587f2c1056158b05c587e2c3ab6091b046d92f9c1329721f8a9189c72a43f082535365887e29c215610ac05f07e3b622d090ac88efe2983f0c590fcc85792a83f16790f1c5907e187a4a83117c980dc13a617d9380fc73f4fccd501f861e827642fb21f7d0ede8300c198a0c85058255fbe2f962611041551fbe146666ef0f1f89a943e16382d27778562c2c560adb065d92a0c8a6a731d0fe5820ac14560b8b0fc58292c3ab6091b046d822ec107a78b304e99685c2ba54eefb8638cb344cbe4a82b377c20042f1216153e3785dbc164a1eed3737963bc2a2a17151df88cc64197609bb0ac58292c2f961d2b318e563be100217891c1696dbc3b120b8920ce99234121217710eef856043ee21ec10b6491edcd2dd5b6f8be5820ac96df158b0fc5858ac9dd5636f840085e243b120b8920ce99234121215810fb887b042d92753734b7c58ac3c56158b05c582eac3b5609d91d6c87962dcdf08012e3b8e0b494de158b0be58762417120909243b529be2c560cbb1e06820ac3f1676eabe37c7bb42a121d890be5820ac2b161f8b0b15832ec11b63bf12575521be10025d2f11748cc64fb5e158b0be585bac2c364eaf04ca873c477e21581055d83164171609d91952877ac190a6c82bed7c20042bd60cbb1df89405c132a1e1b048d82e2c3f161eeb041593abc39e216890ac08316413b20c850ba253abe10021e890f04856043a3209d90aa287a12d55f0801061e858ac3c56092b0ac582e2c3f1617cb05d585bac3bd6178b05759dcbc580a457930548580c18061d190ac0878243d120c85066253cbe10121768bb97c30f43fb217d92d1682c64d25d5b2f93c28b6bad65f1fa30f7c52cbe2a2a3bc4b997c5fc41489532f8400876c42b6209912d41574be45d233192d16534be159609cb0ac58212c1976151b1474564be6a220a3cb497c312c14b20a4b04ed876f2c25f17990bec504be44326930bf17c20042f12098b0b1596db2ec5f08010bc48320415021d11058885c443e220891066487b5c126e16010e8082924d05e15d6ba17c2b2c1396158b0425832ec29b63c94b417d6b3c13da702fb017828148f9d602f864e85f54161a0b9b0bcd8562c17160adb054d90a0a8f9f724f1df885ac4d79f0c3d0fff82b2c2d961ecb04e59880c2b160b8b0fc58212c186a0adb0f55855ac10761fab0b4d8536c3b7a5c83057a820f416060a9d0bec8776414461d1506129a3d43e315acf8feb9033c29da1e250502977ace19e09b1056585b2c3d9662030ac582e2c3f160adb0b8d9720cf9761734b867c30f45d2a35953e815033e147a704f0ac18750c3c86097d0ab3821ec3bce4b4f057687894871d4b4f85eb82f34140a0aed05199c93c77e2414f0bb195e1c18461f230af98555c17661665347a855ac171616cb0b585053e14660ca31fcf87e8c849e097305ab820f417661d9d0f728556c885a1f78b927c32ec2b160acb0b585093e187a175b046d9c2ec2b161f8b0b1e856ac3ed61fab0b4d9f2ecc09e16f4b827dfa3c179a6f8eb027c2bf4122a1fc5377287762df1f0c3d05eb8281413620acb0f658562c3f160adb0b4d82bb49a0672b3310150e3e187a0a0504d882b2c3d9662030ac587e2c3faa0adb0fd585a6c3b7a5c83383d82bd2c31f1de1051f5063e3bc217eebf47d39dc3a626e8f8fc4858cc15d20a050f709bfdcf81e161d0e8e85c743e3a0a370efb8753c3c3e165f053f875fcae1e448f210785f7a891f1e253047874fc3e462b330f9a9a85c17cd608f8ae687bb453222b1514928e91415a22528ab87c5cbcc41e17df3a87874fc2b9a658505658272c2b16084b0b15832ec29b61eed3c595d43e18021f353307821ec2ace6e0f05f3829ec15f6172705d382634175a17c134735b83e11c61f6337fa8c5245781660f86008589c164e1da71aff82634175a0a2105a05883e16ea420f8ee693bdaf81f640f05ba87734f71a0ca5046b93bdac81f7b8d0ff79ffdc10f615672c469c03e3fce097b06438209c7de17ff78f8382f1c7de16ff7bb7b99fdcbcee64f72dc659fde16ea1dcd247b820042f126ef7064082a0416221711046b824dc116e1601052487ac4b40651f50b658555c11c60b8b06118772c2ad63f010af885fb4ce756ef7b18993bde15da57fabb7bc28dc3bee1d4f0f0f8597c14fe1d7f217b85f7c3b9a0aed3e3550bdef99a1f6322e6821ec2c4e0c0d0b5a9875ac9ef1f890b1987694174a08732dbb523de100217890538859c412ee14f72d0192e8c2fda1fb7057b826244ca26584bdbbca64476655b778600828f43fde5e772c4687d8c2ace1d67043d829ec2c4e091704e38785c181a080d041985ad419060b41063082184d4ed41778575827ac7c31) (ReplayFast.packedGroup 6 0x849049487e2446020b4304a18559c3ace0b67043d829ec3cf616970f0b82e5c2c0e08970f148b005b981fac18b19bab04d8ea75e71d547ab06146608f1063282e242f96082b05158562c3f160a4b065d8246c11765f7505d977306146684c1047882e242f960a2b0ac58292c197608bb0ae98274c102659d4c260e8304133a88c1363a825743f260bdd1ec09c2a311830a330f19825ccd08e0c230ae69f3d3418316150b1985e7cebce68471fcf879cc3e4615f3060a87d742a16162f27ba82e4c3ea60a650ace8274c2c8a1d3b059d85cec3e76158b05c587e2c1096162b040d832ec3d561ecb048d8236c10d66fe57c20826533a831f890b0a828cda2021d9f0be6bf404e7ae4fd74380857342f3e1f35151cb9805ae0209290f14ba1043b1217cb0fe5820ac1856158b05c587e2c1096162b0e758206c3cb60cbb0f55855ac10761dbb0f658246c11b6086b16f087db416da0b6f0b8287e4c2cba2c4905f282ecc12e61e6504ca8579578828981160085c5c10f608e70ef3b71037883081327ad771063ffef84105698942418461e2305b187644850a3f9f04bc8564c2ffa1619065c7e1062fb21fd90abc90a143e31e8418b0a820242a120b6f05f2b2e04171217cb0fe5820ac2b160b8b0fc58796c1976172b0ead8246c11b69b810b2e825b4589270a90f32822a43b2289810b17859543e465b90cdc0c2f743ada159d370372e062f1216150bb8854a416521d290478874957502165d04b6a26042caa1755160085c5c3e2e0897043d829ec3cf60cc7058382d9c2ed20cd1387382ac486121ecb052287e2c17c62678c4c0c3004147a163322f68779c17ce087b053d8329c2ace17170ecb8539c3d2e75e70f3982e8c2a16175304be8548c2b2617fd218482d042c625400dd40c7e241466163305ee85d6c3eb608db0a6d8736c2b160b8b0fc58212c14961f4b0f2d832ec3d56156b0fd58272c3a361d6d05588265417261f93066885f4412f2157905d98276440f209730b0c87ae41846ff0104718779c10f617170ecb9fe1c3ce6156938227fc062c2a16550baa9fe1c10f60cc70ef38291416c615931fcf75c062f1216c90b158562c110a6546c380c5e244f0a57ef355f9f2fc3b620b890ec487e2c2a522b1105e5857c4b1be73a704b68204c3da5fd018f6689e14afde6abf05c4876243f162b1105e582bac13d6162b0e959637c2b160a4b0ea585d6c5ba1d901bd1f8767b3203940154807a40724021614d480ec4043b3dc901bb7fa4403120315cd224f856c362031dcd2f1f744063b9a693ec880c5e25cc0216c90b15878ac2b160b8b052d85d6c12b6b60112c48fc243f261d6cdb00c7cb417ba1fe339d3798062c12648d0aae88f842f95fa018b0a858cc7532085d25e47a8063eb20982d500c20042b020c510fcc9ebfb64030cb5271474806126a65b8c900ed0043f2a16550aaa85d5458023a4d044b82a5c3cf61d7b0b3d8241c4292463eda00de48cecfe64dcca00dcf5c946de4018bc4858556002158b0b1585b242dca0995048d87e2c10561d890504a8003600316150b0d8265439caa0018e9282dbb80030c3d05198262c2f160c4b0ac587e2c14961d3b0b5d8276c950615d304e98304c3fc641e6b1ffc304c3b7943ff8a789061afbff3c0931d3577fe15961ecb0ac587e2c5d8955ff8bc48264415e20b890be587f2c1056158b05c587e2c2c56172b0f6582ac413a26186bb7fc53c42d3a0b893f4d822b2f5ff09d90ebc85ce416724d2f055854bfe132255b8b17fdb3fc2e1e0af70f859b5fad9ff44ff0ae68f494afde3ae52b9f513fe157e1f0b31bf563fee46e15cd324f820bae1ff08010bc48320415020b110b88824dc116e1eb70f8587b8415620acb0f658562c3f160adb245f54dfe4a3a7c7eb1bfc54bc117e0b3f0f709065adaff08010bc485734b2fe0a710fdb9527c1711597f9d7295fbc957d497f8b0a9c68c3caa4c7eb0bfc58543e4a0a933f47830cc18aa755ebb3fc58543a0a792310a4519fe2e8230d0bd3fc77b413ed5a7f8fab98c4ad4ff0a7b0a73529fef67e413f3e5f989fed57e1f8b395f5f1fe532257ef2b9f5b1fe3dda547ea63fc589c7ab230c8aa3fdfafc3a160b0b0b8587c2c2a2a1715064a97efcff7e53ad206e5fefebd7e1614afdfc5854187a1fff20df87814120a2991049e85cf4155e1e6f299782b2c2d961ecb04e58562c17161f8b0425858ac3ab6082b05ed8536cf02e164315b887772a37f0bff214f87aba837f53ad35ce5fafeafde50beaf5fc7814120a76bea75fdb2fc2f1176bf861e828cc3d8609c30ee19ccfab57f16750ba65aafe12563210a55fc5494ae7d72bf84929907aa57f1f230fdc8858c56657cbf8e9d898442e756cbf85658272c2b16084b0b158536c107a3e9d0fee5a2fe11720994a45fc7eac2e76641ea85fc7894ae7d60bf840e9fa3a817f1fa30afc88c943ec56f3f8a6f9dcfa9e7f6b3f0fef5dcfed27e1d9eab9fc9e1452f1673f84278273cbc7d7b3f856d8cb943db56b3f861e832f4bc7d733f8f97829bcb916532f056585b2c2b160b8b250c855ac6791653fa44582b443f161ecb0ad85a4fe10020c3d066a82b54c275613f8eec904fe175626110fd5578fe3ffe7a3f0f8f87d7c2cfe08ff3dbb518fe185a4a1cbd1fdf0fc2bd21d8f0fc782d3c199e609f31ef940faf87f75df0aa78297cb866175b046d8562c3f16098b041585a6cb3261e251c76540fe10020c3d36ef9cf7c2dea0af50fc587ed410ea178b0f6d918caf7bf083d0fee82a742d3a73a6b9efc24ac11b66aeab1efc7894b906641b0b4a88ebadbbf0c9b25b785a6aebbf0801061e9bb7c19aa0ad504f78557c11ea0c9b0ac5832ec77e2565ebf6fc5e2c640249eab76fd4b7c131e15ef0a8f9cb7c192a1695367598c4c2b06655eb96fc7894796d52df8b0a9fd7c3d16629ebe6fce8fc18015cdfb5f383002d9bf17cb04158562c3f160cbb046d8efc45f8558df8b15874ac2b160a4b0bad826ec77e21fdcbfafd3d7c96be0a052ebd53d7e2b061e252daf87d3c140a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15832c9787f6416ce236d0b0c879ec3f46284b1c8c689462c6614dd04979065c3c7e68a753c8ac1442f5e58750ac198d7c8bda40ed0ef382f9c2fce087b053d879ec2e2e1e970433830743c5a0a933af39f87d2121b0518fc4858542c661fa341c8856543bca08150ff285dbc3c527bb50ac1917b43bce0be7043d829ec2e2e1e97322369e46175617ab0fd5821acc3f2158b05c587e2c1096098b0b158756c11b60c2b25f382e243b124747117460e472b2215832c9785f643ace0b6705cc829ec3cf6f5918ba38311c12726b2ecac8c7e2429ba45ed20768779c17ce17e7043d829ec3cf63f4d294282b1c10ce093105cc878a413b20c1d0b0c82a4c4de9fe918bc48585415b61edb04ed8562c3f160a4b0be5824ac18961d250ec485dbc14124e370b647ea463d9a5b2edd48c30f43fb217d90e7e95c5d6e21ca91861e828cc5c1a7d8704e98574c142608130ede8740c2f263f7505d9772463b2243fece48ca97c12f9ec91db8885f6359230c3d05199279c2ba609d3062987e4c3b7a17e305d9832ec2d7609bb0ac587e2c149617cb0bc596c7b11230c3d0fbe9f6f4a83e09d8c848c2f4c823e1e72d048c33353e227f9f678885f34109e7c7ecf88e3c44149e082d339f73c4616ea5e3ec788ceb94f8fdf7119d729fafb6e230c3d0ae99c07c13a5e7119d1a922cc74ea725f0427989fb76230801061e8235419aa0ad50b6a87b542b7a09d70fbb87e3c3bde0a5f0b2f8557c3abe14df0e6f854043e02153d0f9eb14431a230a5304e97d446164634390ab17544614ca1d9119e4aea841329c5118b0aa2d843dbe1e8b47088efc4197609bb0ac58292c2f961d2b05c485dc582220ccd14c8704462f12a90105ba87d0d238276ff042f82074803a617ec708c30041466cde15480bd78416ea1f430f19825cd142276ff042f820756ec28f61610885e7b14231d3161f085e7c1802dc11042f8207584231f3524bf8d7fd36c20c0cee08c2a756fc2162f0b3285e242c2ae6010b64858ac3c561d2b0ac582e2c149617cb0b0d8296c2eb60c1b04dd82e24a43e09950f9682f74dfca177105b78539417c6165d720099e9c10f60cc70ef3917b418aa401d05226df862f1216150b198241456661f230ef3821ec2e2e1e73730085b242c56158b0be585d6ca43e0bdd05b7859742fca7146e1f0c7a742b9a083d13c295fbc2eb60b8917ce876239bc30ccd0be6b6403ebc317890b0a87ffd52020b750fa1a7d8541c2085f747085e7d55c20b950f2ab9804e74e16c90b15878ac2b160b8b0be582eac2bb6095b0ec49487c2c861d6d040482dbc2fb20b9305cc82f1462da09c7043d829ec122e1f1769706eb861596161b30549a2fc1561aae1a2f698d7c3bce087b0b8bb4b862f1216150519858cdcc0273a70b64858ac3c561d2b0ac582e2c149617cb04ad826eca43e1d6d05d982dbc172615f305929a31c3ce5d8e18b0a87415d201e8e1864e87ffcc4be15cd1e90820f42c461f5b05c5820eb41c31e2d5fb085e7c2b9a30b0dfb0c7835cc029e60cfb0ddbfc10be8f614bb085e7b1ec315cd13c28b4236ec316150e82a64032ec30c01040e87d0c3e6a497f1ae48d7fcecfe9b6194028c34410421fc130bf62d862c2a1fff066987c2d9202085f72e08755416aa0b95062a879543a0a15050f0282414a5b21daf0b178767c2f9a625f0bcf87cd53642158373009f87c16ded6614f3087645fcc2158b0565825ac3fb6663705588288c12f233c8ff30c28cc197659d53854679862f1216c939d3858ac2b16155b0bad88a33acc3178904b98599594c216c90b15824ac2b161f8b32a38204c3c324176e530c24a43b22159d4e50a1e842e2e1f17044b821ec14f61e7b0e7d82a1c198e162705938239c3bce0b070b3d82d9c147aefa11fcf825f42ac61675061187fd56d425cdf403082f8c3da625090edd82e2c3f961f5b0ec4825b417b98061cf5082914171617710fe582e23df430c010a918564c2ac617fd218482d0411a270e70f849d7442b1987a18600828f42c661e7305d187d752b427eb90ef382f9c2fce087b053d879ec3f7615670ecb8539c124e150b0ba9825f42b2617fd218482d042c621f093fc365686184615235b50ae6843da60b936d506e686147a0be36d5085d4c12fa15670eb3821ec14f60cc70583a7a84171616cb0fe582ac43b120cd1279767a862e56156b0454826e42ee2161905226da861676173b3d7382e2c3f16156b0f658cf2575430979055876a86147a150b761082e5c3f2e0be3053d825ec4a121d670b53876ec12fa0b8b0b3a85b2cb23a08ccce50c30043f120a3d0b19878a4180e0a070b038241c10f60a7b0f3d875ec2c4e1da70ef385bec154e0ae705cb859ec134e0b67054b858b43ce60ba33f5c8308c2a46097d0b3a85d4c13061ff50a8587d642cba0b410a9882f743f82174d0fad85a341716086d0edd9f91b36431f890b19b0085cc02c3c10494829943b22f1214490825cda78291210ae98274c3c520be305c98301c140e16070483821ec14f61e7b0ebd82a1c198e16270ef382b9c2cf60b67054bac884fd721e72c490fab049ee9f1218fc987b94e02e09d2c890c28cc12e6d3c10ae98274c17c6157305c9bb0842e2e1f17044b821ec14f61e7b05438331c2c4e08e70ef382b9c2cf60b6759108558c7f3e17fd0b0c87f649f0a09b8d910c3004147a15230431825f42cea09830ffa82e84b9be732f05a07b0862c661e7305d187d742a1654670ecb82e5c2f2e0857043d829ec3cf61d7b0bbd8331c2c4e1de7063d8759c2dce17070ab18548cc22243093997700863f1216330f318298c460215670eb382d9c10f60a7b0f3d82c9c2d2e0b970b038225dfb82c3c1049482995f5821e2904b9879cc3eba150b05c98274da7831f3b2b3a8212c10d617d8e1e0c5e246fb24b46fee0c7e24175209d10b72878a4bb6a179d0a6d85e341096169104e582ac3cb839d410ac1aa704199ae9c10bcf8ded43eea2f60f4e0c20b4de7da9c1d48085e25c3824b470ac5858ad2383e6010b64787062f12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d10fcc82ac413b21d910a8c85ce42d9245790f158200c17167478c704c246413224136db04c78142f5dd6098400830f5c41208590fcc87b648af215810ebe944733413080104cab88249a5e48e30fcc879e42b02099105587882610027aff04ec85b445791fc09eff8827642da215195d707b026100217990e72a6024140216d10b84be0242b1616ab05d59147575c1f8098e75857ac160a1744cc04c2005bfe2158b04c5873ac2bd615810582824643e8a3e6904ec8594c16123f29117477fc610020c3d05d58586cb0ea09d904ca8546412320a6522bc8560410065478c3f8c28f42a86174304be76fc63e860c4ecdf8c59ac3ad6091b44488265317e308010bc4832ec2d7609bb0ac587e2c14960acb0bc5874ac2b622d090ed8a4ec42d91cdf18bf6936db1be3e5f14278825f42a2e6a7f390f797c62c661567043d82c9c122e729f150c820cb33e30b1704197a7c6731a622d68f8727c7d1e2083ec4f8c7c8c6eb24738d8f8cc4c49439d1f1861e821943c32358d280ba5bc43fb294f122bc77bc6566652bf0bf3875443cf608fb0493878446b91d6f19c458238b2de3178924379aabc15ca16c90478a0bc413b20bab0bd587eac10d6158b05c587e2c10961ceb0f758246c18563d04c178c79143a8a1e85188287a2339e30ccd47887b3c6686e2b330bf3879ec11f609270f089bb5b29e30b7d20bba22443f16166ac278c5854164a08332dd6830cb31e3bbb17478c5fb4e0eda8f18600bd4c43f1188f1840085e24426a16c90bee82b444c32175ae078d9614886e082effb8c585415261f25061967dc6100217890519829c42ce21e890f76a5dc3aee31e65045465dc62f963a95041569dc6e85e0a32e3b8c5734ff3d8771c738b65c5bae2bc714db8c7b85fce1eb71861e828cc3f260c5305d985f8c3b79d371d64882b6c3db609db0ac587e2c149617cb7cb8775c6140a1ee14cb88c0a4505215cd045fa71c5d5624a830f6d8276c3f160a4b7cb8c24ac18968b50ecb8cf9e594e199718f76a85c3d2e30a3d0b8b8225c10f61e7b066382d9c6f6591718be59717c1055a17185029c3fdee2181718415a2d43fce308010bc4829c4121e170f05c48281538e18e71859fbd9c62b9afa70db38c5b5c16ee25d97338c7b84140abb10e338c7b84140a09d8fd38c24dc3fee16ff0ff6a29c3d4e31f570f70b71c394e30a05387f629c63dc20a052cbf6c9c61466083d1d3087f73c4e30b4304b18318c2cc60943239c6f1c63fda170eee38c2814c6259c718be5830ac145654810ac58212c14960adb0435822ec9506ec90e238c7ffc3b9a0c3efc38c2004187a15150b8a8efc445d23319065d85aec3d76158b0fc58212c2d560c9b0f6d9e31c94ee5c830fec85f648d8e09dd4bd8857042e32676b0a7a65ec610020c3d0ac087c642d420afd0a7a6eec6173e1cf70b1f85f7d7b6215df0b0ab0ec43c7e1e8b51d864ec615a215910ac068ec62b9a47eee1d8c7c2c2b9a16ed73886f6c62c2a1e0d05e6a4ac43a161f950b2a87a2c58021e3f0b8b87c5c112e0c97043d829ec3cf6097b0b238779c2e8e0b670523afac5a161b1b18bc49645c3c2a0a650b64827441562099155006fac63a721f2357588560c52bdaeb1cd68a72c42f5e1fa30b76a6ac43fb217d90b0c82e6418f21df90fa885d44e1cd9ab1bd039ffebd563ac9124f3b2a4415b615d30ac582ead752192b18b0abc34419a61f0b7898ac2c43f4a15657658672c62dda5156f658c24bca32e1f8b0f65875ad296215837c58652c69fae45ed0ef3821ed3162f8b18b76ae2c6bc2e46173b4b662c6950609db05258312d9ea259170bd76c2c7c162d0b184978ea34832de0b18b0a828f43a721f236ee8ba4c42b0683d14d688777d8fa21de705f387f9c10f60a7b04bd87eec168e0ca70f238209d46621f551d4691e5c2f5e1fa31b569bcc418f22b6d04fe8a13346630a3d7c9887e8ccece1df905cc87c0c2fb2284d0abe85bb4fff5f5318b4887d442ea20ab10f1482d04175215210be87e4c62f5e16ed28abbfa449505e9319d468221464be5dd72d727c4c62f121f890b0a853942b2a1d950bcaae7443a721f236ee8a10c48bda1de705f3821ec14f61f870b8b8541c3c8e0c270b9387a5df8621539043c87d443c520ba978a882eac45d2158b0b1582b6c2d924a830632a6b44591dfc318b0a828f42c661fa3040a96d9c3ce61f513e059d39c7bbe09f3063c82ff4132609b4c218c58542c6615834d688777d07a2c7d10ef382f9c10f60a7b0fc38541c3c8e17270f4badf442a721fa3040a96d9c3ce61f51171d9f02c2b5a479edbe8c7e242c2a1633043c87d44776dc7d1851e85d8c65ea1fa30b8182e74509a09fd0b49827cc2d2e1597043d825ec3f0e15470a9c8e46307a30a3d0b8bb3744192dddd1851e8301c3c0e4fd766e8c21ec12f616470ef38291c2ec61fa30b81854e4509a09fd1c8c6e7462f120a330b19824bca32e1f8b04958246c11b616bb04ca829942cca16c905d982ea42be6c6d106038241c9fae087b0ebd8560c2d2e0a974d68879cccbea1ddee368c7e243c52ead14d688da94d5699ad18af6914d3d5a30c010b198560c950673d722f682b6c3bce0be70ac5821ec14f61d3b0e7385c5c2a0e17270f4b879ccebce0b23042e8777ce9ce09f30af682d0417c61e930f699351c172608530ad1855d5d402176ef868c78fcd14e57e773a8b7d43c1a31ffd22bc683463f1216150b1985f9417ca64c6efa8c58543e4a1eed304fa89439ea31f890b0a87e8c7e9a09310eb2878a3cea31f2330539071de6a2fb5185d5821ac2b16084b04c5858ac18568b518f769cc73e6a316157f288779c17ce087b053d87e1c2ace17170a838309c2e4e1e972c9787c9418021f890b0ab39442b2a179578a8878a47bbe1f51129f831e4e04e38b90b108a2b45dda09b4f8a8c585417ca1fe50bb785ebc2a7217991de48e463fca316152a1685d8c3a86ea510fb28fe7b9ca316150a6e855943eaaea5122f6903b42fce14ed0f3d9827c10cef711185783073d4a3) (ReplayFast.packedGroup 6 0x30290ab7963fd529258757604b55243f7e1eef0f0a85b943dca1f3572648262c2f16158b0fc582b2c2f96096b0b0d85d6c125616bb4df882e243b1216c905d9915e4c15217710594820241252d51104b9a72843ffa161974b890a158ed30c230f3983344fd7228613fc366da63f121615051e858cd2cd28b8918149897d5292a0892bc29c68c3f7e1f3522f68779c17ce1fe7043d829ec12f61f8705a387a9c2ace1ce70b8b82e9c3d2e0827049c858b4ebce1e7305d1ad9a43dde17e57b34878a417e2fa0104368564c12fa1ffd0b3a93a7c13060b99252f85f642a324578fb34c7d751301b669bf0f92c7c2add96698b0a876543a4a1eef290f85424f76a17cb0fe5820acb6de158b05c587e2c2c560a6b0e75857ac15b6156b0ead87b2c11b60b051f34855bc2f12625f54a4b022497ce1d91179cac223c8d3748d5234c7e242c661fff6bd4874742e3a1e7f0f12b37c42fbe1f4367d4abea43d7e0a937fb88545c14f60ba70ed687cd43a7e1eed304f9897b5f531ded60e473ea629da609f040ea07243d7dd7a9860087e243ffeada90ea0855c43ae20b710f0785e043c4acdf10e7b87d0d27527a7f60e4827db2753081d05499f8ddfee21517053d85a1c174e1d99055a87eb35b53bdc90f76bd6a31b5309191d6c7d6a63c4acdf17cd4854542e2a5c7762d4d34bccb0abc48fcd4c28f42c661fff74f8bdf25bd520bc30be1853fd93e21f434e788558c2fce1e7b0e8bbfdc5039215beef54c3004147a1fff0e98a3c44c4be0ccd53c8a4aa43fd20a190f6782f3c189e164f0fa1baaa55292094ef554c58541526ff710a8b98d7c14f60c551a3a64aa62c2a1fff6a54830fc2c7ef6c94c78a0924172aec096aa4878543dca16e554a4a9d23a9530a3d0b19bf8a43e86ff29053e87b8c13c615e3065f87f4c122e1517058b821ec14f6097b0fdd82e9c2a4ef1c94054fbf246b91ff298b0aaf4a43c5a40771678931fcfd1e1e050600828f41526ff71048b8545c10f60a7b0f538559c39ce0ba70b1691235df921faf7fe4bb02413ea0c21055a87dbc61a2097d05d0964a37a53ed2954a48317b3a53597904ec7b4a62c2a0a3d54a4824fc81da1e050437961d5d812d5490477878542dcafc8972648245c2a2e098b0bc5821ec14f6158b0fc58559c29ce691d4df8b834412f9fe298fff857fc11be1f3f4d14a27259c530a937fb88b3c498fe1f35048b8545c181a087b053d87a9c174eda298b16bff23345316330fff8560d0fe26fb52c3a87f64f76a17d90ab382d9c2ece1f8b0a8c8246415de087b0f3d825ec19961ecb049582aac123608db0b5d8769c122e08970ad3b40a43b7e0a930f9a85f4c3aa6162d0f3982e743b59d029861e9b0148f0a1dbd36639821c17b9ffc9860085fd43f5a1e751ddc7bf2618021f351aff8eee43f59f7c9860087ffc12821541059b87cdc2d6e0b8106208775c3e869bc98e98a3c44c4be0ccd0bebaa524106e1f357fb8931fc181a0b170f08825ec29f5bdc98a76ad7243c4acdf10eeb9827c103a81c9041b6d726110ab1c90f129827d9be2f9c94ce4a3c43f3931fff061f858fd7d9199c98fff82075e392bec944e4ea5243b7df1c9d4a485efb63931e2566f8b27c4103a15bf60e4d827d039339c564a49ef7b7d93f38943648560c3e861e2537da942cded936fb50fc587b2d9be265854124a9e44b0e986c98bc49c1dd17120ccd0ae6878957892a7916ca4961d55292ec096aa4853943c2a16e50f72a9d24103a093f062f823bd8092e4c90bc587e2c125616c90494b6323c9939b896b84b13262b161ecb0b1587e2d02e1d8c98bc4830f41466098b0bc58312c2b161f8b052585f2c2b7616bb4df88276c17120bb33054876f42ee20b2904b9858643ffa50673dde821ed5f12212cd3a4c5854146698f10eef85dbc18aa0a9346a4824a55a92098b0bc58562c3f1617cb0b5da6fc417120bb3305485dc412e6161918969419b5a93d709132898dbb1a9317893a9b968dc2d91d549c284829942cca7b37164482744c91a16093eff765270492081d7324aa526738ac949eb24820042f12559d20ce856042f961fcb04848562c1716162b0455832ec2e56dc910b649bd1c2aba0ad131d3759261232d201297f799262c2a093f062f821bc3c0a23990fd18a8e43bce0be7043d829ec3f0e0b470ab38539c12724b1f6bc4823bb049316155b04a63c378931fff0b85854542e2a2fc51df88cc6445d20cbb055d87aec2b160b8b04258572c2f9616ab04b587f6ce18e08eb0f3582e243b12d6090f1c9a0f4fb7a0a23167c701262c2a0c55052a856556511df89861e87ffc100616a2d7c4c2f8c192625091fcf8308c2ac5d7898b0a828f43bca1fa335978b33416b20cb52184958f337130acb05d5bdc242dcaeb08c5c4d0a7dee21f389860085854147a0819060c878959be20c4f0fa182074129e609f26419567486faa0913def906742f961fcb0ac582e2c2c5608ab0e75857ac1976172b0582b3a243d1e15091f3485a3c3c0a17896e4885b2447326f470aae879a43bce0cd1043d82d1cf251ce898bc485855b512dc910b649bd1c2aba16090f34bdc2419a2a3090b4776a262c2a14e50ef2bdc242d1dca898406830343cea3908d944c58549fae57e73ad387d542b460b6525537f22610660c330ea982d4c3e260c931fcfa122319130c010b1987eec194e171705a0879cc3cea44c6c244c28f412fa79470ab38a1842ac5e8898b0a87ffc3d9e1e8b0fe77c22613da7076d844db20cfdea45790f1c9f6f34113082d3c917022615620cd111cc87e8ca8c5df098585854542e2a41bed784fdc243c2a16e56b847dc270a120a65558475c2610021789758482eac2f56158b05c5858ac2ad671170b647ac2792125874d584ecc242b160bab4e84961d3661308010bc4858ac3ed6c308d184c7814817dc3098b6482744156209910f9c8a9a33a130801061e825adf81208590fcc87b648af215810ebe82644e2520ab0c284c265445d233190b0d961d42b161f6b4d047242610021789061ea38242b02)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdb9a1c79f2ecb8f5f5b98502857850b7299b90a71832dc2a1e8eb8c2dcc5b5c16eeb9b9852f8537da20199b9840085e251372c9b985389e5eb13730a3340dcac6e62d6608b72bed8560c3c4a251d32af606e62c2a8eb90f929397bbd730c71062b87ddc3a1e1cf7475cc578588b1f6b98666aeae54d72c6b90ee6873db4d731dcd0eeb71ae63b9a15d70a7bb6ae375731dcd0ff776ae63b9a1d9f0b1f82f7c147ea2b90ae6828142bbe1e250f70bc3434573161505fcb5b6305730c070b038241c10f61e7b0ebd8779c16ce0a973e2f7d2e7b17214e3065b8543c2b9e0a9f0e6f855fc39fe81390b1f762e72db2158304618790c3a86592f0ab38759c16ce087b053d879ec3bce17470623bdce5be731f570f3b8327c2fde15e10ee6a1163ee730c3d0519a24e43d7a09bd0e7182b8c2dc60ab30b59822dc121e093d0b9e824cc2e660a3f04f6857843b9ae9390502bf4e49d7e7784fe9cc20042f1215150b8a83254efa67fb3429c85b24ca7e158104c58562c1596689b0ad8614e77272158b338d6e4e615960a5b278d876c3d27317d522958a8842de98939cf1c85874146e1df70ea78597c14fe17df409cc27b588b2fc590ee6af1633c7308010bc4a2f642d021e810538825c416921f49052b825dc3fee1e01058083124129214f704f6ac96415eed4390af087734140a541b05e6b9f642c2a0cd1481cbd0e418ee1fa30bb195e1c3e4608151ba67d0e6186a8fd93ddd750e62c2a0a3305fc8781418ee1dcd0af09506dcfb29039061aa3f64107a1fdd054e98eec12ba3920c81cc28cc2dea0c9b054d85a6c2b160b8b0fc5832ec2cb608db1b9e822b31fb308db3add87e2c122a1579302279f66187a15b1056587b2cc406158b0fc5830d415b6169b2681876f317b308010bc4ab76419020a81058885c4411220cc9049b858042bae09ed0502a13635bb3d5d90fef827b5ebb31dcd5aecc57849e7dd5d98502873b5f3b2154f052fafb6417bdf9d9ef6c82004187afed95f6c877a417d215e10eec82eac3f56158b0fc5832ec77e21dcd355f7fb662bc2d100df6cc5785e111ded98ecf87fbc3bae084f5b6c87b843c4abbb0db6cc5855adb30905796c65b662c2ad75905fc82415a5b21d9f042787f7c2fde0bdf0aeb853dc147ef2d9849787b85a731d2d98bc4827b579b2dcd905a4877342bc257fade6cc5784b4fddcd9f66c822ddd1b1ecd9840085e25d1b20c81054082c442e2208910664824dc2c0284d98ee6857841362f0d92a0d9af3bd1b31dcd546cc5784ca75c8d9af2f8200311b38259422c7c366193a17d5058682e6c2f36158b05c5832ec3eb63bf12d4277d6677e273decfacc5f2c1056158b0fc5832ec11b63bf1179e75d67b6b20c370afb825fc17be09ed0ee69917cf47ddb59eeacaf5643b9a1d9f0ff78775c109e1fdf0bf78575c29ee0ad961acc78943dc20a055dd86f5663b9a0a3eeeacc30f41466a5590f5e87acc116e090f051f827b4c31e7b5f2bfd69566100217890ef6bc5642d021e81053887fdc29ee1de1050299cebe2b30ad9040085e259cb20c81054082c442e2208910464824dc2c0215d70ef09c0bb9cb3a659061e828cc157a15b30fef87784febda659cd2c9e8fc3b3e1fef0bf79b37d38b19a59a0c7af1643bc21d9f04278a5a3e4b309e13d1f6c966193a17d52cbd822b477e23121052d60966c43e0800fe2cdeb5c1001bc598bc5942ccfdbd9c598eeb8213c140af459064aaeec3e8b37edf285f6d166193a2d090ac8820f4974e88f0e22cc2814e0ed84598bf6978fbf0b34c7f13f86e1662c6617f50b138249c2a4e087b0f3d825ec2e2e17e7058b981b3c0b30c010ef382f9c2fce087b053d879ec3f7614e7049382d04861217fcfbccc28f43bce17e7043d879ec3f761ce70493bae645c81bb9985a993e9cb2519b99a71497ee3d7330c010b3a964a43fea1f591c846ce66c17e1ebee9ccc7e242c2a1fff056caba642c520ad70ebb82e3c17de171f044f87a7c2b3e1e8b0f12b37c4110a1fef0fa185f343dda99990a8a85c558b519999c7889897c183ef19954a48587be333081d7fb88245c2a2e0b17043d829ec12f61fbb0f538559c174e1527524c6ba662c2a1fff428c8742c3f2a16550aaa82d55d112d8990aff87cdc3c1e08df0f3f853fc3bfe1e2566f891d9c187e1717044b821ec3cf616270ed3859ec134e0b6743f8a3264199a1eed4788632663ffeb8990f9f87bb51e2289c9524cc2074891a0a930f9ab68a371331eed312f762662c2a16330f458322c2d1609df0fbf826dc3dfe17ff0f12879cd9be217170f8b8325c3c7e087b053d825edc4e21de70ba38291c12721eed50b898bfcc4bea79154a487efda632156f12dc9acbc3f4679475b3482d643dddd319861eb5524b0ea1e150b72b93241316178b06258562c3f160a4b0be5a6fc413b60b893054876f42ee216190ffeba5c30a331fff723487f3c13be1f7f04db877fc3dfe1f0f0bff878959be208850f1fa7ba56c3215150b8a8efc466320cbb04dd8562c149617cb0e95a2d436c3317890b0a830f4146616337df487554172a0c550f2a874143c0a156f43f487834105af7e90ac187bb542e2a7917604aa525aa921eef0fdf878542dca1ee50f9ab93241316178b06258562c3f160a4b056585f2c12d6161b049585aed37e209db05c4876242d920bb33054876f42ee208090494876442b3ad51104b9a72842c321ffd74b8b1da41561f7e9b7da961d43f160bab0f658562c1316af08c3f4c7bb4c5fdfbe9c6f48560c46021d6705b3829ec3cf617470623824e43ddaa3e9312f82afb47d316150f06a9e44f76a58750bec87bbc2ade0b990ef29acbb1bd31eed0600828f54122940150b88c0a55292a08938d187efc3e6a35c91aff917b42fea0b410ef382f9c2cea0821043d829ec3d4e156705d38539c750a9c90cf74c53b42c2afb51304fa824515d2158311809eed4b0ea17d90eb382d9c3dde156f05cc829ec3cf61e050ef2bd64315d317890b0a828cc2c669b690eaa82e5418aa1e550e82878151712) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171b0b2d8756c10561fab0a6d8efc4a43e1d8905c485d5c2ee2f3c50ae687b3417ae90250482878142aae0b5762128257414da1cdd05d9859943d720cb93ede855cc3c321d350f96857c3884b0bdd4c12857c43b3a1e1912e4660961466152d054e82ecc3dca1f790551877cd6e8990258519858cd057245ed31af8779c17ce087b053d8559c2e2e1e9723da87f5d8092a0d175e282f74113a0a9d05d9857cc3ce65e473ca3924a3d78b0a330b2e82574b9d667a6f9e2c58541466083d0fee8257417662ad1054e8555c3fae09052a1682074a3e9adc585658ae654ee18dc58bc4828cd8b0a1e1d048e854743b66163705fb8553c123e0a5f043f825fc3c921d33045987bb43dc2161571c283334664a1ecd0f92830042c2a1e2575a2b4b14120a1e050b5f82cbc18de081d263f8b3c5f0b21f350bfa8d7fc2cea0b41041085f05e58a14ef0e72b5d13e58b0a3d2e7aa37c3a58b08010b0a9320c17ba15150b4abad14120a1e050597831bdae8ab0c520ce85f2c1856158b042587dac3e361e5b061d824ec10d658756fc4a23142b028da97ba2623163f3216d1047c6c316187a098b0ec58562c171617cb05d58226c12b6153b0ec4961d41212f74505019427bee8b09535ba2c29d43ad9d7458a849487c2f3217cb06158562c1096f8090435878658ce1eb458f66828142b9a3325415c9c68cf24645ed31af8779c17ce087b053d8559c39ce17170f4b91ed42d7e4c8321be82f742a2a17155fc2ad1142b16098b0e75857ac3e361e5b056d824ec833a1fcb061582e2c10960b4b0f758596c2c76086b7322853bc2a12176d05b682e4c3ca60bd3053a82f8c18b2501f06567991610021645427885c142bea1df54922874e49bba0af10656822b4126a15c10f428244b248b0b2f6122b01253731c245861e828f46302152304be87ff416a609830ede82e642a32c670da22c30f42f9616ab05d59487c3b120b8920ce853bc101216f105788312d09e20a4b0afab012541a27bbd04ed87ff577321dbd05cc914737f0b8f850ac585f2ca43e14ef75cc9eef31f0b080106008262c3cb6419d0fe582e2c2cb6ab850484854242b0214ef0ba0be5e3570b176d05b682e4c2b6a0bd30ffa82f8c4811e3858400970cc2eb608db0a6d8562c3f16084b04c5820ac13961e250ec482e24121215810660828143b61c585f53882004187aca850ef482fa42fd21f4f04e7874f43dc21e250f7685e258ce20a0505d585eac3f56086b3d1d8562c17161f8b0425857342c560cbb0ab5820ec2c761dbb048d8236c18563bf10ec49923417123eed3d8372a163dc2e284c542c573517e28901224f8efc52009e2858f76874c5f80ae6f90502b92143a6e0c0f04df820742f9a748d3f479fefc2b9af199059f7921615b21e256d02a9c143a1e169f05df820742f9a16154b8287954120a1e051678931fdfee20a93048b8545c10f60a7b0f5382e9c2c5a80a9045f8573581e2251d626482b2b2e0b16150f929fa3b4e0b16155d0294dfc199af3050ebb8587ce91aa679040e82414fd1df3058b0abf414120a1e0550bc874bcb1fef1990a977f417be128f110ae6a0ae56a0a09f70b7b82074c6beff70da82c58543e4ac505049f9cf5d0a09c505bc91be4130a0b081d4f3c7e4161802161522f698d7cafce1de705f3821ec14f61f870fa38329c2ace17170bfd8541c3c8e0ac7053387a5c8f6a1d2f0ab287c8cde627af1104f87604116a4739308e85e54e402381edd02c74e5a731da05860087e242c2a0c29055b82e0418820837304fa3c44103a15cd487c87c953791fc05861e828cd5ef2e4050f5e8738c15c616e3049e85cf4140a1e253ace79016187a0a334b7c82af43d8609c30ee1874dc181e1e3d059e854cc3e66b9f90be6b8013200bb4590ed8780162c2a1fff050287895f6a2559d224e90df4833a16430be587f2cafdefa910bec87f642b160b8b0ae682e642c321f4b0ab582cfd17f2090522c287cbb17f33891415c917b43bce0be7043d829ec3f0e0b470f23af7e72bf208010f97824e4808a33c90ac092864888a6b2f0537657e62c2a1f230ab2831e47232461354786e7e610021fff064a85a54738afb512ace9127486fa419d0b2185f2c3f96158b05c5858ac3cb6093b0b2d858ec8ada17cd363f85f643fb21edd252e65be78df2e6f98502878957621c6f9b04f87894c3f239c52ace9ef7c833a17cb0fe5820ac2b160b8b0fc5858ac1156081b065d85cac3d5617eb048da7de5d9f317890442aa52589f208490aae9bd1c17ba0995054e8259389f31789051985b242d3a14f14dbc8257417661e6504ca822a43d22c1793f17643e618021f890b0a83244152217d70eab8241486d99f79865887cc53af1af798ef782c7c2d3e609f3a4685854140a1e25533ca3c44120a15cd060f9c03c56659b79b04f82f742eb608db0ac587e2c1316162b40b864de6160a0cc4f1bcc53c42b11a379840082c8419120a6d0ac08230411599d798bc4828cc77e2a57905ee8557412ba16c905d9853c5aee1a5798bc485a7464da7106fcbcd8925ef31b9798400877747e1216090f34856243a426b1ef8bcf1dc4b799b1798ac58262cb7999179de2c96f33c2f359ed1599685e7a7320876e0bcd307c40f18179843d829ec3bce1f17143a679e63c5a6e8ef73cc2c2c2e1615150b8a85a549a5e7c1eeb3cfd2e43ddafa78f33cc5fb43b3da679e9cc828bb8cf316bb6fac619e63ff24436fd3cc2b6554f209370ffbba9e7ebb21fded53cf7ce544f20a370efb8753c2cbe1d7f475c85f7b44f30801061eb11e43bd20be90b2b856dc2a9e09cf0427857843b9a0a05546c9e8ec2b060c95309f711e7ed72a879046b825dc3bde169f475c87fbb50f3deb9603c8767c3bae0bdf0aeb853dc147ea2b961ac701e6100217890b0abd6e417f209050f0285785ef721e8164dc7dee7af7216d75cdc75ee61466b1b9040085e251d720b110b8887c442c020b570aab85ac4159616cb0f658562c17161f8b0fb582b6c2ad6169b2e41b36e4122a1d150ebc85b641971) (ReplayFast.packedGroup 6 0x8b50daaac20042f120b110b88bba534aab1d8f0f8fa7794133df955860087ffc1282fc550f9b7a5562dda15cd472a725573bca177ec4aae779417fdf155cef285bfb62ab174f0f3fa77943efde155993a828cb42ab0a330495874ac3f160a4b4bca980dd7d2a09bb1e3a739563ece2300c72ac2495aca9f65584e9badc42ba5d655e32a8b284add64a8376ca7195612561d2b0fc58292c3db660374bca826edd6e1ca55da0095e14460215670fb3821ec3af61efb0abdac7c304ab9de50f7f7f1573bca09b6de2ace764e57ddc55f68ab405338ab9de50bff7b1563f9ee8893a46aaa5415dadbf0da2ae915580aac7150be68313b48ab16150e8587c2c2a2a1715064a85a543f9e331969ca8313c3e8690550f92aaa5320ab081d04a78a5a4965dc0558b0ab9e542caa155574448b004124a1717043d8331c8dae503705f185e132f2b1edb44ca79e571d720c4f4dca824948dae15cd63b8af653372b1fcf0fa187894e91aaa95040eaac54129dd3958a8a85c557a2af870d1cac7ffd3b2a0c3ec1cac7ffd5d2a1736decac281473b24a7ececae77943c7ded959d3a98f5c562a09d30bad8c485d6e1d5958e75857ad26f1e5958519ac65417661f9304ae82f742eb608db0ac587e2c15b689958b9d92a0c13a5b195865d85aec2b161f8b0e9d87b6d7d2a4a832c736fa56187a1edb31ff980dbdd2b0925674a6ba573bca1eb6e74ac281413620acb0f658272c2b161f8b042582b6c1976173b301b8536c9506ea95d9388274b552b0cd36f8a87bb5a52a1e577e8a74a57fa2a0c01051e857a43fd20819060c876dc3b1e1f8f05a78333c3b9e1f810b20873a5ba2af8950b2787b842b9ac814c24aca5a516a1f895f84a820e43c4a1ee1558abdb94129edef106477c256170e17870f3d825ed33e216330bf38225c3ec660ed047177c562f9afd150af48795c3b6e1d8f0fc782d3c199e1dcf062782bb58e2b8eb9044a8b285d62a092b38b4bf163d62b0a9532b36ac562c2a1ee105028bf15edcaa09145428323c2c9e15650f91b5bc3fa2b0ae94ef26f4566632fc58ee8ac313d3a2b17ed475c7b4563ffe9de50b9b8583c2d9e1f5f046f87bb42c2a16330fff87b85902a0ccd7d0a82fe418aa1e55056c87895302acdf10b02830fc1526166f0ae687cfde332158343f88559c16ce087b0f3d8245c2d2e08970be99231c3ce61d530577bed44c25dfa158b0a858cc3ffe748d6238bc0543c4a98150502857343e7e0a936714855942b0687f10ab382d9c2ece087b0f3d825ec198e09170b4b8225c118e17d32463879cc3aa61f057da885e142c321fd8cc0ac7ffc195e08057ad4720563c4a0a0529bf7c05619862cf12a56740563ffe1dbf0ef6a5f93402b5bcd0b98822c413161d8b0bc58562c17161f8b059585d6c1956092b0b5da75e32fcb1e25475c87b84140a2fc57df2ce714c3f2537f2acebfa942f961fcb04158562c17161f8b0b15822ac10360cbb0b9587aac2fd6091b767c6779618021615051e87a2de5ca08d504ea857543dae17770bc7857bc17de1e5f04af82d7c2ebe0adf0b6f821043c82b6e57d72b87942f9aeee4f0f2c58559dca1f257772ae164103a14ed60d28317bddcb0b9f0ef0a11639dcb1f43773282e7bedcb08055d026db96199a1dcd05cf87d0c15b216154d72beb9617f2090556d2878bb35cb0a0556d2857343c5eecf10fcf7cb96147a1633573285b0c178617c30fe1831cc14e61537059b8203c141e08cf0e8f8757c18fe0aff0bd987ecd89ca1f434f32713970eca14ed060085375aeca0ccd0ee6857342ac6083f0b9f8779c17ce081d043d829ec3f760ca70f3385c9c14ce54190f7a832d42e9a1d4d05a0858c411b9d765d3b2820fc13c28364d3b2c2075834a15bec3b2c5855d6ca0bf90482ab694115deb658eb18779c2fce087b0f3d8329c124e1d174cb2859855acafd64c1b2e1164107dfd658f1282814a6fe1ded7fb8856fb5acb0c010b0a833343b9a15cd041f85cfc140aada5045785594f5e26f3104fa9891b32cbf165041f85fb413c21dcd3d1f7c59742ca0ccd0ae6820345ab2173ed0b2ff9945a721ded60d27f9963ddac77148b8ac6933ccb083f7732c2bb51d71ae658fc4858cdacf20b750fa1bde942c3a0b1d0f8e859cc146e1e370efb85fdc3a9e1e1f0b2f829fc3afe0b7f3a46b89942f9afc64f132c585417f2090556d285cbbf8cbb3990ef687b84180216154c3282815740a8a850b97874fc2aca1f231599953c4de621de704fa856844e1198658b0a82815740a8a850b97874fc2acacda50f91b85e4a9e21de705f387bd410f60a7b0fc38329c2ace1e47104f87533ef4b0a3d0b19b6a9429c61ee304f18578c196e16b70a8782c3c2b9e0a9f0e6f855fc39fe1eed7ad2858542b9a0cbf0f9282f4c3a2e1e7b0bf3b36942d5e0c0556d2c7b857409cda58b0a824145665f5a5ef52832fdc34a1dd3048b8545c162e087b053d825ec3f760ba70a93aea942f7ebc59366fac696b79a29910502942fbc34b081d0bdfb0697364abc597f52c789452d2419cef52c5854893e7f9f475287c9417a58ea58b0a8745c3cf617e72de6a19e4cb0a096f0b57858144731baa58416a02a3b54b08010bc4bac943d020c710538859c412e217490fa48295c12ee1ff704878780416021eed051985f34e91aff250ae682bddb64a17cb0fe587b342b160b8b0f8d8796c1976171b0b2db829412ba1cdd05d9aec95614b0cad04568784c3a69e0a5861e85db4986e0b6cc052c573415edff25c39282bddde4a9b256d927bc963dee081d3f47941dc17f21fb70bc8878943dc21db11328856230e4bdb254d92aec97e3321ef6ed92c78942b119b25cfac828cbd64b08010bc4a371419020a810e8882c442e221f1104648332418ae08d7049b822dc2c021d01052487bb42c2a1e255c92a2494164a17570f708281415622651290f6e496199a082d0f7082f5c140aadc50558624963dc2161505198281415620acb0b6587b2c1396158b05c587e2c10961f6b0e7587c6c3cb60cbb0ee5855ac3dd6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158b04c58e764df71ef0d8400830f43ffefe0d0af4877a417d217e90b2b8563c3e9e08cf0b67874f4117acb550669aac37ca1a950d066685854140a15cd0f669a4c4149eedb505d585eac120a1e050ac582e2c111e0a8f6086855ac10760b315faa65436825ec678f286e6754199a16150502857343d9a173104588293ddb6a09050f028223c151ec10d0ac5825ac3fb6bf54e086c7dac18764dd6ff06c7ffda41ab60d670687d7c11fed014e706fa834171e174f6b066d8363cae8394eb06fa8343cae1f8f066782b3c2c2af8350502824155b4a0c8ef506fc555072aab5567da828143dc2fbe4e906c30f414661fff0669a3ed4157a16c30f618270c3b8609370e9b8303c199e0b1f05af829fc11fec755059f82b642c2aa00d05fc824143c0a1f2f0537820043dc261f92aff956742b021f994e946803722eaad750b30b3ed4c3f239c5207c87f7df4e2d3350416b5d543d9a0a0578ba8a8e5cbaa4fd77d1a830042c2a95f50b2a8322c58021717043d8331c2f4e1de7060bbb7d416821e750ad0a6cd5f66a213b0546914c3dbeb0c01065a90c243f820a451f329d7249c5195f58600917b43bce0be70bf387f9c10f60a7b0f3d825ec3f0e0b470fa38739c2e2e1d970bfd8791c158e172705338539c142e1e9704338209d85ea1ed305c9acbd575ea1d81065a90c243f820a451f3292b2518e9baf58600828f416821e7505d0994d412fa08b525dc6cbd62c2a163305b2879cc17465b26e17ac30042c2a163305f1b4ed5e1ea484705b2875943ce67cdf05d196c9c141684f505a085685191184f58600828f4196a43090be085e34108a152315dc87c13e1eb0c010b0ab9dd42f2abf7505a0832d486121fc105226fdd610020c010a90879d42b423ab90ac0829bcabfe1f2f0f9192d43ceeb0c010fc4858542c661f557eba87c143f0a17850b1087fc416821ec90f54879d42b4226417a888233412161e72febac58542c6617e50f3982c8cc7cdad75f53cbe9c5a66a082d0f66828143dc261f91ce2903e5e2ea2a3972eaa76d429ba0a1d419a8219c68d245ecf8baf89c4af0af474e8bac562c943191758b0a855543b2acfb50fefbe9c5a66a082d2bc2b5d543d9a0a050f70987e4738a40f95fdabd1d48bda1de7043d82d1d54ea1ed30b0a874950ea9aa758400858542c26d3b50e92873bc14a615097f5285f2c2b161f6b6aca9f6cc18b20a6f0ac08eae48cfd8c75d9008c343e8eb158311808574c2fb21fd90ab38759c16ced3b505cc85864eff6087b053d879ecbbfe70c70fe58591c2e8e0c470ac582e2c3e96156b5efc6fed62c2a1d250e77b83542b068d10e7dac773546a98fb5ecb8aecd43ffeb6710faf65ed617de1f9f05e6bb6d38f6b1e2f41ea82ebbf76b0a3d0fff859f429c60cb70ae78737c39fe15ff5d9aa7153a76b098b0bc58562c3f1617cb049582e24f06e172d05ee676d795120c00f6dac2004187aa73504c0877a417d217e904ab82edc2f1e1d4f0b80874f4117a15256b9a82dd5a66a82b57d5a8560c140a15d905d587eac10d6158b0fc58212c3e360c5b065d8236c18561f3b67aa8574c13a61ecd053a828cc3dc21d89229aa3cd3f56b2a3972ea83004147ac6710f7082eac10d6158b0425858ac1856df350f9aa68d43fe982b58bc485984140a69314d6a82eac2f561fab043587b342b160b8b0fc58212c2c561f1b062d832ec2ad6083b046d830ac3e760a750ec482e253e6a15836f9a87cd4c91a16c90a94afd549cba088eef9af4d543c9d9f358519914d42ba609d3479ac28b511aa096d228375cd6109e1dcd0af099cfb4e6b87350a92ad9c30e6b1525441a7ecd62b465abedd9af000542aa9134cd9ac28f412fa7947045a9397537324e29375c74cd62af6ff550ebdb3953466b1d3b58bc9279b066b0c010b0a8322c2d162c010b8b87c5c10f60a7b05938319c3bce0aa704b382b9d926a16750ad1884ec3fea0a8d065aab8d41681c935851e825f4f28e08b575ea82d8b226b2969207c89b142f96158b056d832ec9506e155287c9cde35c6b0c010fc4858cc29ba86350ba687e843ad209830505823730c6b1675646a7e8d6194e81790553768d73bca1fbecd1ac79d51469ea358ffa879d5cbaa8a358b3a82d0412fa152321848564c2ffae059123a8239bf86b1ee1640a6f0d62f120a33055285a943eae098f75aabd0d62a4a0a0519149e68cfe862bd90b0d710d6147a167d4e2a7e0d618020a3d0ff48206418320a1905e7ad153106bc6557fea92a0c15b609db0ac58292c2f960c4b424a7ff57bfaa296969b877f561316178b06258562c3f160a4b0e9d85aec13b6f654cbeac5d6c11b6158b0fc582b6c1976173b5f4a92a0dc2a9ebd5a74c87fd357ab098b0bc58312c2b161f8b0525874ec2d7609db2541bd95307ab39d95c589185ca32e4a8305c1998143f16174b0f65824ac3ad614eb58d8797562ace0b67043d879ec3bce08971600917b333abdad57f6a8553cb866175b046d8562c3f160adb0fd585cec3dc20a05320f7fb561002bad50b40a6dc33dab089b04ad874d414eae6d5051987b4c2d5a1f9311c079b5614661fe3056982ecc12ba08ecdd6ae6b5565a9dad585bbb99c335ab0801061e877a417d21ee12dcfb19c365ab0a0573aaaf6541316178b06258562c3f160a4b0bad85aec13b64a8367aa7335680be15d70b5882b2db1aa0acb0f658272c2b161f8b0425832edd1a9d8d58ac582b6cbdcde8d58b9d8536d9ea9c8d58ad18753311ab0a3305d987e4c7281d0d58ecfb99e5e4b1e0d58a6e917b42fce2d3f2cf67fd56404aa088dfaac28cc3ffe16b9065c87dcc1445cf55f54a8574b1eabf1550fef82fb56bb1d755ec70b89c594a9e7558e9d8af64f97dc7558574bd9c30eab0a530e777ed573bca159eddaae77942e1ddb558ae6b0d5336ab39d945427ad563ffea554d5aae77943dbdcb558fff857a42d9e9de50be774d56f63a1788c9aad38d41465e35585028576346ab0b75792c70d576aaa15256eaa87b853ee1dd55bfcfa45c4562a175b0ac5858ade2f2) (ReplayFast.packedGroup 6 0x16c3049b874dc3fee0c0f066782c7c39fe09bf617687f7c15d21dcd47aa7afb614668d4d62e687c2dcbda14e30b59822dc156e090f0e878773c2d3e0aff05dfb0bb4147e1ce90a928c90c3a76158b04c5b236493cde5ed8bc4828cd1a9aaeed0f0e82474186e16370afb82fdc169e091f063f855fc2d7ec2ed05efb17343e161ce905ee85d6c2b16098b0ee6a23635ddbc5cd0e7485494100217890fffa353544dae5cd0e8882c442e220c570f2b8235c146e15370b9b832dc3faec2ed0aebb17343e161dcd666a70bb7f9da0b7577b67f3b6147a1fff046a879f43dae17770bc7857bc3cbe0b5f0baf8237c15be16df0574858558b9a80ed05fc824143c0a09257076878342ddac5cd0f85aaf558f69e0ede2e687c2dd2aa1f9ec076f173419a61f0b0ff6a8f352f69ef6d8b0a830f41466c5cd066987c2d92da0cbd055e85af43d8609c30ee1826cc126e1ff70f1e854cc3e66c7555e36873a43fda1525059f82fe4120a1e05041687cd43e5e0a6f0f709ec9d8ada158324f3b82b5f6a2bcad4d568cf25a2e9c56dc6a6b17343e16458520229d49c2b1633c925a3725b7a2da0c370afb8553d2059d16d861ea05b4137a08b70487a40b302db080162e6b99b51cda902d0f40873a42a4aa26cc736f173439d2152562e68334db2e1e66d8400830f58b9a0cd30ef482fa42fd216570adb874f4117a35d90e74854958b9a0cd30f85aac3344db83cd62e68334c3e169b70de36c30f41466c5cd066987c2d205a0cbd055e87b0c13861dc304d982c7c3c7a0b3d0a9987ccd8eaa0b3f0f9a820b5a66a0ae90fc4a35358b9a1f0b0ff685495565a1ecd799685984140afdad0ac188c0416860943713882fd42ace0b670bb395e1410f61e7b04bd8769c2d2e08970ad3a27c43e5e7b2720229d49c6792c3c105d4878a42f3a0bf118887f6b610020c0146a6b17343e16e5d57d1aa8cd5f6a2e0ad5e56856d5355a158b04c5858ac3e368b51053a87f2c1056152105008228417161f8b05a090c9c16961d5b0f658236c2f820821053782ac43f46f6ad19e4876748509f6ad8bc4b17343e161f2f062887c8c41c61729049882f742cba08cccd56e35358b9a1f0b0be58556c2eb60a3b0ec482e242ada1e6d30cf82f7411e21d9cde56e35358b9a1f0b74568562c2f960b1b0aad85d6c14761d890a9aa7cb4c33e4e5d04b687cbc17ba33c90ece7a2b62f128d4d0b158316c145ae6010b648cf24dcb9e0ad84b5855ac2b160b8b04c5858ac3f968b50cf96c20051a9a9b2d0500873c43a320b890be587f2c2b160b8b062d8592c145a0bc173009f8bb365b0801719685e23565bc5cd066987c2df4e1f32d8600828f5fc5a2a39751a78cb7da5a158b0be5876241712648d0484823c44c01ed2d840085e251a9ac5cd0f858262c2c561ceb040d8316c3cb6158145a8828b41212082b730087db45bc21f8b0b6485c1412360c6527ad8265415a64c1f0bec7f8b78b9a1f0b0ac188c041686e2710ab38759c16ce1767050295e143dc2087b053d879ec12f616470ed385a5c2e8e0b9706238225c2b4e162d519abed442ba609d30bec87f6417c60b93052982e642c321cef7ebaaa0b410da177105c485f2c3f96082b0ac582e2c3f16098b0fa5855ac3d96bdf8d416c7e242c660b9d0bce879cc7f3e5326c816f17357f9a0ae90a92b173419a6b670dfe6c5e241466c5cd0f85b2f343c3a091d04bf82ba43fda0bdd0bad8236c2b161f8b04c582b6c3f56173b62e687c2d2319cbcdfae682ba58b9a1f0b0f7685495466a3242d1e6f17343e16db54c1e6c5bb58b99fdcd8b0e828dc3bee1d4f0f0f8597c14fe1d7f7ae6c2ba58b9a1f0b0ff6a1cd3cb9bc5cd0f85a20d38b9b1fff0e74bad55f2aacb555b06ac5543ffe8d4d056c87895459a09ff0aff8583c3c1e1ecf044f87d7c11be167f047f853fc3b7e1dff716682075b8aa47670b8b8225c10f61e7b0b138769c2cf609a705b3a1fc5e59a92cd0666a9263e59b1fff0f9f85735259b1eed7e1a78b373a2aa394d166c30042c2a0a3d46a6b10d5a19a1fe9040c8306414321db705c787e3c169e0ccf05678773c3f9e094f7444b7454103ab0cd05fc87954120a0c8f0f70a91a3619bec555a2a743362c2a8d4d4bc6aed5592aa89557daaaad55e2aada354ef28277c3dc20a0556d2b37c43d5ea3950482bf535b69a8771055f8c0a5dcf1db4d8f0687cd43e46082d0b0a939742aca230105a18250c2ace6847043d85a5c918dfd4df13885f343ddac8150ae68c0a43e6a4e5cc6a6c78b439daeb8d0e8582c2c2e161f0b0a8a85c54192a16950f4ab2d556c1aeb556b26876dc3f1e0b4f06678773c66323bf1065d82aec2b160b8b0be58296c2eb60cab702685b743dbaa18d4dbc759363ffe978d6326bc55411fdc64ddfc6a9135886abb554ef2b255512aaab555e2c8277c45d24d2f1df8832eda72a158b51caa71342c2a09051cec946fb389b08017226820b473b2df090ed88560c3fb244832dc17913736aa0abed226c7ffc13fe160f0faf859fd78b23bf1366f832ec1576158b05c58296c2eb60cab7026d827d72f20add51bcb8de4e74dbf8d8fff85b743dbaf78d04ff8583c3ebea78cfbc6eed5512aaab555dc665e363ffe82550a7f69e363ffebb8d0b3fa805536f1bb8de4aa8cc6473b24b2ef5c6c5e241466dd8d055285a943eae1e7704c7827bc2a3e0c9f5ec682ba5e869bd8d8574bad53bb1b1789051987ffdc31a1e1d048e830dc2bee154f05a78297c10fe167f04bf82ba592aa0bdd0bad8236c2b161f8b04c582b6c3f56173b48c6c281578a9e18d8f12b0633431ba01548bc7063615d208010bc487ffd711a16810f40829c42ce209710edb87fdc2c1e090f0f0082c0576aae48d4052878343b9a1ecd58cab723526aa1d3b059d8562c17161f1b0f2d85c6c2cb6e0a50e6eac295cb29dc8d85c192a0c10860adb0b6d8562c17160b1b052d874ed3da9e48dcbea820f43fba0a9d58ca932eb711b0c3d051987ffdf76aef0d0f5e826f4156608b70ee7824f42e7a09ff44aa8c90c3a76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15cf0f27b0bb4109e152562e68290c3b9abc1d610e9c97dc6a9c21dc6a6b17343e1633c6de0ec2a54594222050aec7b0763ffe8d4d780e85b5c13ae0b770fbb87e3c13de1def0b2f8757c3ebe14df0e6f8217d85da1d9f0ee682ba5a1a9f01dc00e879dc2a3e0c9f62e687c2c39d2bc34c00ec7ffddfda09ff0b3f823fd5dd9efedc6a6bf735d7da) (ReplayFast.packedGroup 1 0x62e685bb410020c3d0fffa35358b9aec1d0af4877a417d2165704ab856dc176e098f0ac78553c3a9e1f4f046785b3c139e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 20 ||| neg 32 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 20 ||| neg 32 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 20 ||| neg 32 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 41, 65, 87, 97, 152, 181, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 20 ||| neg 32 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 181 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h41, h65, h87, h97, h152, h181, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b20 b32 b43 b48 b76 b90 b103 b107
