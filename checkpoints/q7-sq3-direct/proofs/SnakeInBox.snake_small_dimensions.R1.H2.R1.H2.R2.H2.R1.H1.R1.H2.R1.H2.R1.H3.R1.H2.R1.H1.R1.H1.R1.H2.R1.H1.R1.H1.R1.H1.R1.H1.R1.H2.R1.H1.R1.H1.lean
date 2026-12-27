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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 20342374506501))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 21442020368391)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 25840603750407))) (.fork (leaf 43433863667727) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44533509398543))))) (.fork (.fork (.fork (leaf 44531361882121) (leaf 44533509398541)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83418980840616371454885892) (leaf 99516339626117))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 13745439023113)) (.fork (leaf 31337759301653) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57727112241189)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739076749))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 132504104607919)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 119310502109321))) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132458639373) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 52232104501263) (leaf 100949364644900102929465414)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 53331750395921) (leaf 53331750363153))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 51132995625029) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007239381)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 52232641470535)) (.fork (leaf 52232641470487) (.fork (leaf 47834326425623) (leaf 52232641372183)))) (.fork (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 142661511833270045606740120)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 70925010313297)))) (.fork (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 136904835670185)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 1957999)) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 132507192107185) (leaf 141303419363561)) (.fork (leaf 132507192074417) (.fork (leaf 141303419347177) (leaf 132507057856689)))) (.fork (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729341059218685667492022))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 17114816747)))))) (.fork (.fork (.fork (.fork (leaf 17114816699) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4276487) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4538783) (leaf 4424097))))) (.fork (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4407743))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4456921)))))) (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4506087)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495)))))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 11677687854)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 12214689846))) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 116561923440716) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xb3a28b760200217851ffe59582ce8b706d12f4097b025f03a980ea80eda03b701e301e340f2a079583cbc0f300f3643ce03ce81e4edba103c822928b3a28612059d97078b842be93aac759582ce8a343ce3cc1528214c940813750fff2cac1701d1d6c075c03bb03bbc1e3e07bc07bd83e981f560faf47d903ecc0fa0dba107cda2cec09755616b8008ee707c501f24b3a28d0f04b9d61e87ff96fec0ff80fe603fc5bbaacac1677cb7d68c3603b203b2c1dfe078103cc81f181fe607ec6dd083efd09740b3baaf106626cac167451a1e5bd34639033580ed0076a03c203c2c1e760f9603fd01fb9b74207e244b98292830928dcb468d01a309b12e792123c86626cac16ee9170e05c403b083b181df4077e03cb01f100fe20fea07eb36e840fbcd9d14687825cc0bbc8dae468d01a3016773622b3a28973052501001123c8fff2cac16c88b3a6888b0223022380ea20ea703ac01d881d940ece43b483afdb7420eba6ce8a343c16775666b73e0576b6f705e247ff8156017ce0eb7077703c781ef40fa703eb03eb80fb087da07db012e8150cd9d16dc0213f80a080a07029216e0d160e0b762ce8a343cabd55bc6b3a28d0f2aa58f9face8a19641a1e0b7f2cf156f48543217850cc4d9d1432c8343cb69285e902f502f58186e061c061d819b00ec80eff05e383328199e55712d8f225cc16fe0a4a03f3213f80a080a0702d002b3c1e9e87b2443b8e4dcb6a28c1a1cf216a0c8ade5a9e6d56249e6ba2d6560b3a28d0f14342a20072560d1a093cb8b4ada2a1d841df40f2ab40905e16da0217b00ed00784b40904006ce8b6cccb6705a04440b825cc14956c8ab3a289730525167450cb31d36080085e16ce8a196412f604be04bf03a981db40bcb02f404dd412e60a4a2ce8a19641a1f61aab3c059d1432c8343e3b6417850cc4d9d1432c8343cb40885e902f5030dc0c380c3b033601f18178e05e606650333caae207e6456781680acca04ba048fb6560b3a28d0f05bf82928b4d48b372d33a21980a045adf460d040610c2c06142391815f81cd4873647372a1e80de00de7037a0396c1d2c0748072d11f201e9eb93714400e4ac24f241e142570251d173c047e222304004200b6560b3a28d0f2ae9958bcacc4456f2d4196a7915b45aac468d01a301a8c0d8f22b4215c91a7e86a04425010080850068e068f810597260069606d5834dc0db0083e021001ec908d48c5f2d5ba49e41736a142123cd9d1468783d3d08a28c4f0c702253808c805de45d30598acac167451a1e0d3e06d5036b80dc4091b424722da816ce3e6142ef211e05cdd6560b3a28d0f2d45a34681a7c06c606d5036b80dc4091b4565169f07cc2ae9c02da03d3d0bbc92791737091e6cac035180da205a22019824d924f2ba760d688d6a468d01a380d180d46069fc568820036560b4d8840204798262c091c8d3e469fa34680d1c06d1069301688083cc0337a3f04006d31891eace8a19641a1f1cbe080285e26d1f84e2ab15d696d1a340d3e048da123958920484023c100c820022479b2b059d1468781a301a8c0d73036001b441b4e081a62b421688090806a0601982dbd21ec0d1f049b228380d8805311b5e215310cb43e0c137d59d1468783068203086162391839a91cd6873647372140850f40877037801bc81bce06f407130396c1d2c0e2e03a701c440e900e5a05a3159888ade0cba432e226f9137e863e032701948099c098607b9b5d7cb41405b04477012391a7c8d3f4350234680d1c0d1f0346034bc1ad40d379fbd091f466321738173c0ce74f9fb932ace8b67f909740a4a2ce8a196639b424790cc4d9d14687967a5170e05c403fa012e816fe05de46d721b611a340d1f034601b681abe0dce2ce8a343ec625675d097459d1468782ddc14945662309359d14687d56d85bb59d185c301d881df60f2b07c383e980fe40feb025d167451a1e0b7face159d14687d60887ff825ccaad6554f2ab4960d8aa8c0fff2cac01368148e59a203fe03fe81e0c0f07079b81f201f5e07d807f301fe01fe40fdb47fdb668d0b80551d5cdc23a390e9086f006f3839181cb60de6039601cd88fe059a76cd22166664943ffc1f9e8b3a05bbd61faa2e54e28200a2a190bc4d9582b089661512fe04c00260813081db6078e078f81e580f32079a079d83cfd0f28c88b2a2ea1700b30c84fe0553814100f1288779625551baa2d0a866cac163d0aadc55492aa4155bcaad455472b16b4f700fb80877028114b688fb20f576a7121410b2be596d23b821fa925033cee160e0acf062781680150cae9c4535040610c2c061407352e2150de00e9671894723059f02ddca8128b3a0940a2b3d74e42d1c16e658eb468581a181a1c0d0f054502a380a920a96054b955a4b06c556b2c9aa3b6c1e3e079603cc83cec263211fb4374a1ba91a34068e069f01b481b5c06a92c81a2ed8176e58c29ed90fff2c7a164c5aa8e1fe2b1fc59126b08955b8a7b855492aa4155a89a3c07dc09740f4b023f686e96a7283468a9c4d91c45432141026e6fd8a0800d91342d004dcc90fa88db460d026fd6090c1daaad81faa1ffe07fc078303ebc1fcc4d1e08fdafb340dd286ea468d01a380da40dae03548f9059e9c85da27b113d8dcb9c3ffc176c0bb72c7b81ff01e0c0fafb1e5556e2aa4155aac7743ffcaa403fca1ffe58ee07f31500a7b655524263213737a69091e4331363750a540a56075783b9c0f1807bc07c501f24b1bc84baac2f04baaad7091e433123ffcb1868b8702e201d841df40f2a03cb01f480fe00fe643fa012e8aa9285de46d721b611a340d1f034601b681abe0dce0281551e8523d8c1aa014f44825d01001123c8fff2c4722058102e04720473011d01db60eff078321e10100e04062ab73624da5008b07059d82cdca98c589d2ab22372d0dcc8d1a03470363c1b4e0d8e06d314a0d17665286a9a7060e182a218400db48db6468d01a380d8c06d206e5d5bcaafa01781177e85ca2a63374c82f0a19891ffe56ef2c3da2f5c0bd8066a03b403cec0bc80bce03fe3552130928dcb468d01a3026e69df6080085e147ff960fd12f4097b025f025f81d4c0f1a079781e601e6c8bcb02f4155a50cb258532c2a21664150c8502059d02cdc464a87926b6da1ab91abc85040503834680d1c078843c5361051ad406e00233557e9e904f31aae621664150c8502059d02cdc119c046803c935b6d0a080a0703c421e29b0828d1a035a036feabf435bc0dc2ebb21ffe58252c1b160e41f5e07f8a80b582b43c703cbac1ac3a9ea70560ad1d4e0f1f03cc81e68150cd60f428101410a5b41e26aa8e54e02ab515be40a040877a7df05e1433123ffc0cb256f842f5030d8186e061c061d81d901d96078103cc81f180fac07f203fc355c40fcc84da05433600909fc0504050383d3d0f648400443b89f847fd42e6a040d2267e52e55d10aeb488662b7c89f8428e627c007dfb1cbdacca05a02aba82cdc0a04574709c51574c75f8562f0200a2a19afa88aa60344840191d1c86f0038c839781cf607412bed8105915ce085a2b36359bd3720858a4651040142b4890c0107e05124a67893ad28e410055bd08e7b439f239f91cfe86f003790379c0de80e1f038b038bc1ce60e8e074d837f81c4e071a072701cc81ce40742074b81cc00e4057a1065ba1938af4c57ae440d815a44860083f02892533c49a95c62080285e2420b22b9c085c2b2902fa215a13ba42a19198c85360673a18b9c9b41005150c8cc6431f15b94af0eb884029b029ac19cebecf03170e4d90d045790020b2216a44c410050bc485691218020f8163c8510462504ee8507c1005150cd773454f15df8082c85691218020fc289410010802884a0573821682756081a43d92ffa81e9e8c4f45690401448fa2a19198c8aaf6baf8283c143e8a1e4423023fd082c893704ab82b9c10b4104c222b816610d08339e150c8cc6453f0339d0c4ce7c69e56c72f6b3281680166e0502043b89f8428e627c02ba384e28aba656dc45d901709acc007304962ade8a3918a1eab8bc346930a42a1915540a9b2b7c83efd8e5ed66502d00a1e8aaea0b370281021dc4fc2147313e015bf9ae2e2de8473da1bc00e2c572a065ba2a19149755c208008a86464315b9414960f73432902428a57e8d3e468d035bca9aab36f026881ec9103493ab7f31402622c30c1a080c232e9137c89bf4735239ad0e6cd6e50267026186ff686f003790379c7fdc38c3469fa38981c5c0711068d01a381a5e0d6a9fbd0a86452583dcdab068c1a88b10b3baac5474d2b3723ffc8e6c3ebe0f7c0f9f42cf56db87a3b57803d7417891ffe0be6063901da41e740fb307f983fe9acdd54720d188d1e468d0347c1a7c06a402472ec1c169c177a91521006080085e16b392103012f604be04bf01d500edc0f1e079582038179605e80525159d50aec56652b5015abd1834050204dd21ab91abe86b0468d0347c0d200d8f036881ba40db006a106e7955e51974865c459b815c80cc48877048daaca2b3c44e28aba6040142f131cc510ee06ae4358234680d200d460350959f5159e562c15ff091e443301408464ad5ac4357235791abe86b0459b834680d1c0d1f0348035181b1e06d10374835a80dc006d803508373c0ae4091b4247359f11834567d45678b124126c894a2abf0ba703c455594793c198956500cba432e21688ab1085b470510790459d821e9f9cd59c114951cda1495582218b4fd5a80025542ac8905e242fa2e29c0ad02e9c2676294713aec37a9aafe8debaa730dcb67a339e48200a2a190d120d16080323a391d1e86f0037901c980e620e7b039501cd00e74564945730316837208aff42c5015a4ac74105a0bc485f45c53815a0abd618da25a427c00a36234f91a3406da03748c150aa8627c24f670401448fa33191764563045972217c12d6060c434105d8857355898394b3d0039554f707efc2b9eb1442bfd15ce55d30573010590be88c4a12180326817fccd030ae20738843bd409848f219890a540a56075781e30aad68a4a028104a2562ce30bf49bd0d8682f122f9aa8e410050bc4897f0260013040984079eaa2d55312affac1510db486dc468d01a481a7c0691a92155fd096947658346234790d228d1a068f81a481b960dd6036e553786d721b611a340d1f036d01ba41b9c54be582a5543932e0aff8346234790d228d1a068f81a481b960dd6036e0c152a9bc4dcc8d1cba181d312c1510c1c2819068f834b81a6e06a406b5835ca363439a90e6c86f006f3839ec0e9010065bd155ad2adfa3ca8661c8dae436c234681a3e06da06af8373810ee05027c1304006ad72205a3b641b200da80acb02b9156cc0cc48cb745ab2327c81c4198918fe065a0337217502dc556b2ad341dda399c10010bc2897b025f021dc7ced1cc60a0455732a6f21a311a3c8691468d0347c0d240dae06eb01b7060a955e67d000eba446b21a69ab1a069a469ba1a711a340d1f034801ba6ac5c34680db4e77a1b9c0db2aaf30c5a1657066243372327c829c3e6d9e67349e17642de8473f27e596f345202441419891ffe09d64274a33bc311552ac65d5551d1f7e85be9bad438d6391d52986e5a4de9fa7c12ea39bc19487b9d4f707cd54f7078742ceaab0c4dce85443ffeaa954f707dbc3ffc12f40f3669ee0f3e971b891e958e0662828109ba82bb4d27aaab02928aaba88778ef93e7f23a2054691b5c8d1a06a313d1e2b441001123c8446044754bb878d83e3da7b81f3208028fff020a1547c767c2dd8167554e2a7b83fbaa7b81ffaa7b83fda1e5c0fe769ee0fef8ae48662833121a911a968d1f0349153d17602d4be437615c78737901882925535832e31dac65d554c4214c35da182a54db83522352d1a3e069206db8ec05a9e886ec8ed74016543d040611cd48e6f4378037ac1bee0dea8f8d53dc1fef53dc0ed913737ea7545ba80b53dc1ffd0f3f64458b12ca95485ba8fdb55122a80b51c4167c1e46150c8d0b068782a28151c0549054b03cfd263254e503c8a30bcaa080a4fa95505c003ca24b49e9a42a19a9e68aa605551222d200c8524074721bc00e323ad85d81218f850f436dea6453ae00f22d4ec42920eb6116744771a9bd0f3f46178291c589654aa42e0151a83ca42a28151c545e8e1f0fff2a6e07e187ff952e87674140826e6fe52a7b83f1e2b963af14a8d219711b5c90918ed70d7306bd4f648331353180cdc8c9f02ea017791b5c86d8468d0347c0db40dce182a065c8374a37591a340d1f06e5836dca97cb054738d05e146db8ffc5d80c1492a5cd4f7076bc140808d8869a469ba1a711a340d1f034801b680dd20dce1d80a36c860a847260cb906592a3e82ddca94a8ea7a8bf545f4200a178912f4097f0260013041db60f1b078f81e580f320f3b040f8209812e6545d6a4783c9910ee0b3aa81312d28ad1548702700291c10ee546a29db81e518f7a1e260e1c8e1e46f381bd08f988cc6473f01d2018deadc10c710b3e2a2fa25e81d4e0edb078d83c7c0f2c0799079d81e450b744eb842a404299a8d686a452d1cd1f82a539a98543221dc0a04147e29db91208a15007894793229a8189f1ed609754f722633347e0f228b7e9d710fff29ee03b381e0c0f3607d781f6016ee0a86466323ffc10ee540942cc950bd09fc0551055381368148e540c63ec828180fc2864a07b322ce81f9eccc7460d11fc11cd4873643780379c0e880e9603a4032f971880ce7465581ee98adef486150c8cc647ff8b12c8e22d4070523950310a040b3a07e7a192894728a6a060d11fc11cd48736473721bc01bce06f4038c81d101d2c0748038c032f971880ce746558283c8ade0a1e44c309bf87ff81ea50a012b5e148e05027f65061908f32d4a87ff83f6d16f74fd259ec88ce023401a311a368d1e468d01a381a3e06a606d701aa40d480dd69eb90a47275c021dc0a04147e0a3989f847f64ae6a295fa34f91a7e86a0468d01a381a3e0d46035401b000dd20d4e06ab835f80d893e6e08028a8642f12345ca74e855802ae02ae81d6e0eee078f03de80f7c0fa703ea01f581f5c07da07db01040104e53b629d794f0d167d4eee150cd3b9052794eed9a1c85c005b914b043e8c1f3910f73442185e533b0f9d0500a05d0599059d81f39185e04da054334eb109fc0504296d0f47828114b6816740f4763cd8f9f82f123319a6748c36030f030f8187e0671033903b280ecc078003c101e601f160fab03f881fe819bc0cdf29c8a30be99e54dc116e4040145d914dd50b320b3b059d031a90fc08fce473da1cf90b8006f003790377c0e520e67072701cc84c148af702b482cb916568416446305d8a9b901f8108794d820b8052c11fb50a8669b5a13f80a0852da0f510c6b473da39f90de00de7039481c901d16534c443314d6a9afd34403f04291c0a043fb245bd91dfc7ed41005150c8599059d82ce80fc08fce428114b680f508a6a11eba8cf50af8e246a68e07e045bf010f01676fc5ea6848599059d0160126ac3f3aa67e139645bdd2c185bb91dc48e894b1a0fc085ba9d71091f466333cd50aec0c2f297ba2e180b8c0b8f067301d881d8e0efb077f03cac1f0e0fa603f903fac0fec2c4b299182cfa98fc2a1909fc0504296d0f4ea67322dec10ee0401454334c310a04502e285403d391f968a6a0627866694794a33d473da15f010b44872150c85022817142a01e9c8fcb453514b65189e4f4351e5239ed0e7c8af7037801bc81c3e072907350389c3e402cae0bc48cc66956a31c818ee063c063d01da41dac0f0a03c303ce80f940fb307f503fcc16ee52d7454322ce80fd28a4f032f23a2d1bce0e7e296c83d590a020877a05d0a864282199aa95e81fa5a5860cbb43a223a290e8c86f0037901bd01bbe072e072514ab81fbccd1e1f668b3d8226405027e8505c007ef349b09a3c0a4709692e6085432f9207cfe52b80527865e854323a2d1bce0e7e167b13cc050d207b447ab2281899c4168254041001123cd26b440b811c408e408e6023a024b8125e075203ba03bfc0f080807020302ddc0cc48b3e1625949fd1674077a6936a34f91a7e8b37068d01a381b1e0da70374836381b4c528342ea02ecc0cdcd26e42d4a16a1190e2b2e0bc28b6e5d8605b6859d077aa93801de9a4f6d26ca4db0ef742e00f17d770404fe076fa2278148e0877046da453048d549b5a4d84cc71def0a4712354d7c0cc50400448f347610812040a044581118111c088f024c012640ea2075803b201da0100c080b024902ddc150c8a472927149210a4c0eae443b8140808d4914c7c25059902d0021dc0ebc850228ed046a843b82a190cc48502023521a691a6c8d37434e234680d1c0d1f0348035bc1ae60d8f06d381ba41a760d6a06bb836381b4c0dab03500357c1b6411fb1f090246d091c8eae44771479d16740b3703af348110a080a07075521d59a42285d402d902ecc0cdc8a6604eba13a55ede0cea04c382b2c169e23ea0bbcd20c047d22e6d130e49d20cc48b4a02e5019b914ee09ef4315033ee8bb41989198ccea016f42fac41cf6873e437801bc81cd40e8e074b8ade01d7ec90122c1147ac0bbc85c802e5019b919f40ce75c4f0e29d29241989174c05d41ae739798543219890bc08bbf42ea019b922d405ca075523afd0a082d0a42e02be2834d24cea3b9424790cc4d0d145c38171017140cdb076301df81e5407c403e901fc00fe809270665819a016ee087705433438d0b321499459b8293c08028a864523945ada34a0504050383f590f4c87b142e00fe3023cc4d0f456782bf93fea0ae6020b21080107c51a707b9229ce8bac1789579d1f6208008a8658260177915140a9628b5a1410140e07a643d8b45d4a30c2e60469f21a851a34069006b78363c1b4e06e1037201ac0570cc8fd28c40206995b145de133e08b609f105e143462346d1a34068e069f01ab80d9006d406e50246d570c848428bba1809f21419500ae42dae12143e1244cf034f90d428d1a03481203d0d6009878e630b37028102ce82932cea018b18c49c5bd0beb1073da1cf90de006f20735039cc1d1c0e9715bc03f5960982fb002ef22a28151c50fe688b234680d180d7306bd0363c1b4e06da03720b9811a7e86a1434701a400d2c0d7706d3037180d60513307b92242816dc85b643270329c0cbc8572431f013447c0416a608008a2623c82283815f40afb28922272c5dd8847a02d4a16a10ac8083a050b864483d334484920333b20bc285e24818831280be88bff032b0183117b684ce04c5473182f0a34f81aac06ae1f090246d091cae6047b92120011ec047a0348b1e410d240afa2480916085eee86dc05ff933b917b684ce5c5150f8468d034f87c240f726675af778200210050d180da71730234fd0d1c0da62875212101214081a47b9220ba7a7c2db90b6c864e056d0197915fe863e240904005987236b90db08db2468d0347c0d20068c035001a70148e091b42472121010348419028108dba395810010bc2d0a944bd812f812fc0f2f03ce02f2c10ee0a4705bb824798e6285020357235791abe86b05b8ba34680d1c0d1f034802ce81a8c06e906b501b801b8c0ddb036201b600d4211fb048dab124091c96ef706f0877a1470b3a23f4101217c9011fba0090b7704659407c9f6605022849a3b2c0f0207ec42e002cf858963c5f5fbfa2ce8998e1f9a09b40a472816941c91e160f9603f721700167c0a86683a22a9c0a080a0708f30fe308efe864a03a223a290de006f2072b81cb8168c4a8003f422ce88f02971424c8869a85432293de2fc2a19a05c3fb242cc9419d1dd60f86562593cc90b80050478bf0a86682fa1410140e4f4207a5aff18998e3d2a90fa4478459d13a80a0ac877c477b217007d631dfe150c8a4f282881f9175e74142624f413e0b813cf208028a8656f42fac473f40e7b439f21bc00de40e1f071781ca41cd40e8e06ff038281c4e071a039903a5c56f00f4b45350313c467aa3d74f900206c0ad027385710a2a7840267c0e139733960802891f4543212840ed4040e020881d817c82447842e002ce89f088a4f93d905e1433133de8a0268bd70639818e818ec05e405e701408148eb9ae0bc2866267da217a8186e061c061d83b2c0f020bc702f303328199e4fce059f5003a68b08db854323ffc0a040a4722b78b9a85c902fb01730230981a7c8d3f5efd312bc137c89bf468d01a38167404ce04c3034bc1ad407e667f42141050d03d3e22464ea016f4239ed0e7c86f003790387c0e2c0e2727ea010011e9e84e41440049e41034a61414440f4d43d942a19189e0a6a0278a4c4d64311e2a08008fff02a482a5828e6456f17350b9205f602e604613034f91a7e8d1a0347035181b4e06e406d3037185b500b3e1fc6a26f9137e8bb75d294fb142810291e2374f904148e27e10a398b9a87deeae60469f234fd0d408d1a03470347c1a8c06a8036001ba41a9c0d5706bf01b109ef8091e4284125289f22849005d50e2f40bbc854c42e50534848f21989126c8b96047913db10ba8066e4533815310950889727a0bd1f8200a247d150c8449022503af91d5685045b6104690467cf5c87bd81f181f2c3e41162582a190a040a472799311e10a080b3a03e0af00cccd4f9040bbc8dae436c234681a3e068c06a34740828305198479091a820021098091205b2040d210602d4424790cc491fb27a901779175405d4049b219b911e51dd6123c8b960b64b8239248ccf7820022eed243e890604b3a24691096f8d68ee2b3da1a34068c59ed4d1e59ed2de633354ce50ee13e0c278106f00379039ec1d1e570a168ef1760d0c0d0e054502a38152c3d2c7c1f4e9705bbcf2f85bf0f9ba67287a286eb4d7d84ffbb08826d13ca90ec80eff26eb8fbfa73e93c890ec40efb079583e981fd64eb81f7d040042f0b3c4512f604be075303b681e54079c03c8221e81676050226c52dc5d183405497e434eb7278521d600ee80f7b07cb13ae07bfd3af49e020f9b075d81f781d740ef203f113a8a6b0c1001123c8a86676ba13f80a080a07043d13bdd102f3b269dea8eb69d9d0662676301001123cceb8422302238111e080603ab23aa911ac869a469b234dd1a34068e068f835bc0db40d6a06cb0c1389db285440545827ad136c13a678e0374f6f1d0502043d13b409d988c7203b483c2a75c43ad80eec07d207d940458200224799d9084726f4f06626760233580ed036fa460d0291c2e28faa6150cceb84527be9c823881d441dde0f0b0779a21ea688c16649d5c4eb22758a2cec779c2cec75dc2cec1d740ef29d5b0b3b1eff0b3b07cd83f180fbc07e2275102ce80a040fba4523821de2c3c2a1909fd36d60e028e06438221bc01bce0deb073d81cd80e94fa3e9d1a8c7203b483c281e7407ca07d983fa81fe64e401f8d4db4460d01860184e0c2b1e93239a91cd68736437801bc81bce0e7b071701c449cee8eaf077381f241efc887a059dcd1082f0a19899c908bd702f6031cc0c740c760335033580ed0078402f202f380cc80cce03f1216f010f40b3b2725814089cbe3f5c50f70400448f22a28151c0549197d8cdfc9ca009365f94820690d188d1a034d0d91446d539391a34d8e60d3406d21b1e08db855f0d4a121142bda9c788b8603b103bec1e560fa603f903ef90b784d11668fa2cee68f41001123ccde8440b0205c08e40474024b024bc0ea40774077f8201c080c0491024a03bc90b784d2603bd3385410f40b3b02810d8280b3c4df34543211649c08ce1703b8a317c18dcb87a462781500b2ec15849bf0ddde150c8662427f0281c0ee28b3b043d0d8289be6ce0442b0937e00bc08bbf42e50ddc50ba8424e0cc48af64364a1b291b2c8d1a03470347c0dd20da6036c05e742d441b616ed68d1f02a2027a9440c178511b4869a469bac0451a340d1f02b081b681b2c302c17b70400448f337690812040a0223022380890049903b2020181d7485bc02814d90a6eaa3efd0b780b3b043d3f3c828102dcc9b9e8f2a03e9136f83ef536f5080085e166df936f912f604be043d026ed0d5c8d5f468d0347c0dd211fb059dbf55843d4045843d488787cd83dfc1d76079026db021dc148f1bba150c85049b4f0a8666baa13f80a084da507cd81e401f7e0f7e03ef03ae81de407e203d2221de672c24790b784d9e26cea12581676087a6ff5087a7f2d4d9b43b44d8b8200224799b168409020501118111c0448024c81d90100c0b3b043d011b19b0e360a79eb0b3b043d37299f4f0400a6904d1082e482af80b0c86ce46cf234680d1c06e906d7847ed42b447edf79c34f90d408d1a068f81ba40db011fb2f3d4d6d43b083be80fe807de42de02cec7d12fc5e9abacd5e059d83e6c1efe0ebb03c803efc1efc0eba077901368148e0877028146ee859d87e282f0a19899aa48bd7066b81da00f0807e242de0f1847d6edfea0800891e45bd9351d102c0817023903bfc1de4887b02813739826d01001123ccd39420481028088c088e0224012600ec80806075d221ede81d34c90bc2866242f5033681f7e887b7d7f4d2c1f8b83e6c1efe0f7e1f66cd1c9e301347810f60f9b03c812d2821e3f1782e482af86f4c85a848fda42443694f8442004eb5c200434796684fb7e1d76079002811345d0a931bba7dbefd0a0b921216044d0178172e91e220a04ee0e16fcfc7a7f1847f2198c8afe472321c911c9486f006f381bd01d1c0e7e03a32d818200a39ed0e7c8e7e437801bc81bce0ddf073901c90082ca43017fd05e2473da39f90de00de706ef839cc0e484ceb209d06561cbe2526928e277e8200a2b984a4c8aff44d792139fa08fd7848fa2a191ffe04da265d225180eb40eeb03c701ef81f1c07c847cb83e691a2e0a4723ec814201efe8c2f059f02ddc99988a8a05474ad1a23c2fa440f82ccc724a50f8682e011dfd0e888e8a43a321bc00de406f406ef8395c1cd4072e07254c92854323ffc98a08d0b054f82a98155405562445932341ff40ecf078381f601fce0ff207fda291c8fb239b843f0a3a390e9086f006f3839181cb60de6039601cd88fe04c9842cc82dde23c43ffc991c0fcf45bb911e1939085c0162421928159f28b616eefa46150c8cc6468b81a241a2c07dc07f781db01fee0ffe05238339d8fb20e8e4747a1d251f8e86f0037901bd08e460e7b071701c4809c80b7723a12ff457d2244f224a503f7d98ca0f6a49da2f4d518be38a7659b013587bbc178592aaab864543829d89326868c468f21a451a340d1f0349034f88fd806dc02472950517b688ee04c302ffe3a5c3ffc96260f3f03ee03fbc0ed80ffb47fb83c3c1ffc0a4723ec814201f8ecbbc261b22a28151c11fb498c81ba50dd88d1a0349034f81a9715a2123c8a8642f0a1989198ccbef4555815380aa20aa705058281c1ed4cbf045838168097ee8c1a05bb91d0989e4481b24a5125551eee8fdf4543829d814ee0acf24c9a1a311a3c8691468d0347c0d24069a069f01ad01b0c06a406eb11fb00db8048e448da24d90cdca54145eda23b8090004a4044d82e6888aa8674214e2261817fe474b25b8846a95beaae191a3e06ae469b834680d1921ea16eeff4697b08c1a080c239ad0e6c86f206f3838b80e2204e405bb92f887d221faa150c8b0722790addc570c09be47bba3da9099c0a7b7a6b0b770200a17898904401423a124a059294488218b183f7d159e12754ffa8b7a115fc8416473da1cf915cc0420037801bc81cae0e6a0397039c82857127216e40a8662b78f90489044ba8460d0406156ee2b8604df239ad0e6c8f7747b5213380de40de70503829ee26bc2479150c8662466332db11556054e02a882a9c14160a07247424a051ed4bfc624a50ae199036495547efa3ddd150e0a76053b82b3c9326868c468f234681a3e069a069f01ad01b0c0dae0352037588fd8048e448da24d90cdca7a852a0a23b8094c04800252111550ce8429c45ff826188e96285043108339d08b2275f4861387f848fa2a190bc48cc6659a123a12502be9124a51220850f4316307efa2b3c5bd08e7b439f239fd0de006f2037a0387c0e2c0e570735039cc1d1c072e074b81c8009c80b461cf58339d0c5c4b3607bba29f8966e0947423f100bc0b608c9a02fa22ffc15cc3e5c0306213387d2889be44c527a885d7c0c89f0f8f8d07b542a1915360a4b07bbaf84912142b77469f234fd0d40bdb6468d01a381a3e0d460359035cc1af406da06b5036ac1a6e06d8028304b3c1ed4891e5f48925289102b9f4044d84e7a4434b12c123e8cc647ff92bd517160b8e07f3a291c8fb20fbe461792be495f40fd7432511dfd1d1486f2039702d6d159e0fcb45bb8f905f48c2dee4e0c2dc87c8205c024e00fd78200a247d1ffe4ada4415823a811d604760783a2078148e47d90779a30bc95c83f9724e0877c82e001928763ec77f474521bc81c2c072e04cda15a85afd277816ef2b5e09884dae148e47d92567a2a28151c3b8e1e960a1a648f41789198c8fff23e5927dc957a861e061f03fc98f928c2f23ce031a91cfc8de7074591dfc93803f6a080285e247ff8232c88f0be9102cc913c89548897f026103cdd0f3c07914793230bc9556494a0f290a86432511dfd1d14beb1437901544ae2c2a191ffe4a9503f0a3f18936ec78c649021538903649554543829dc14ec494a92e505e24663328fd185e4a7f42f9031dc0c780c7a03f4a32fd0e888e8a43a321bc00de406f406ef81cb81c9449c764fd9275854332979168e3b8008f30fe3078be8a070200a17890c94477f43a223a290de006f2072b839a81ce6072e05a30b12193f60f5f64ffb206c0af8042102b503dbd22c285f442172526a52db25283e8c9e9826e42a190bc4c94a03f22b701140e07b055c33206c92aa87b84543829d8913ec99343a223a290d188d1e437801bc81a340d1f0735039c85c4a47ec22c185f487ff83fe80fb00fcf6516127210c94477f48f30fe30159e07444745216050de006f2072b81cb8168d27fe198c8fff060d11fc156faab8604dfaaddc137c8e6a439b239b91a3e098a026201ee90de00de7037a01a641a6e06a4035501b100db00dd6072d81d100e900e5a250283f6d0c940acf065f232ac168c0ce742e70b5b82f0aa03450f08bdb5c668e1042ef4100515fc8b5f457393bb8200a2b3c3fea13bb16bf040147ff81050105407660767a3b58081c0411075da30bc119644785f48816641d7cc94a03b022b3c8efebf8c02c0a1d19110e86f41be50b7224eb2291c8fb20ebb5f208170093801d820a1049c605238f9048fb249cf64e6447887ff81f851f8d26fa1ffe05c024e3926f892943f6e92943f7a148e47d923e4a17001fb4be410a3992525f7bd239c93608c1a06178291c56fab34215bea347c1a6e47d914349248189e4ae1a123cbb8324742166416740a47248f113c8929aab8664a51206c92aa8a720543829d814ee497242e001f910fa207b864809264d1a3c8d1f0352024d90949263691d8c875468d034dd1a8c0d1f8e81091e42f0a19890d188d1e4348a34681a3e0692069f037681bac47ec036e012390cdca54145eda23b8094c067404c302ffc7304af770378123e8b4842a190cc4c78c47dda3db90aa2064a24ac2129092b4868c468f234681a3e0d3e06eb11fb0091c866e52a0a23b80ce809860b48b982a43aa4531ed8c247976563b16126d4850429902998766e9226022e0b125120cffbe924085c02499a51cc926a0400448f2b9a85cc0881a469f234fd09080d1a0347035180d5006e906a711274126cb8bd05d501169cb8c1310804aff4a150c87e443e881ec1140e1338462f84e281cf6873e437801bc81c3e07160735039c809c83e34247a87b88543320da3c643ffc1a1c0a8a0547051f823f69319097401ba50dd48dd7468d01a380d200d3a069f035580d680dbf1c61a1ae01ace048e448db20d4138e2f0517b7818889f342a190aa20552054d48a682f0a3ffc0c00315a0c7c0649090a27cfc0c4231aa150c85e2453d8317c7a6a9666426b015a44860bc6a0d3406ae243ba29da435cf94223bc1005150c85e2426001304148e47d903c8a30bc0b8007945f208c1305cd42fb022410fbdd5cc08d3e469fa34680d1c0d460354035cc1af406e906a70141891720f17448504b3c1e2c8a07048f31274126c93385c5e82ea812ce8e7b422c81bc00e2c949e123c8a86645691274126cb8bd05d50241812cec877022c9218878b42a1914e40a7b243b8f1682c02160515ce484e150cbafc1cfd0e5ad155e8c5a029b3954833021985195606560647819243e7f224208028cc646ef81ca41d1c04164673a2b9dc64417890be8b8a707352430863542a191ffe0f37468b8f3f82de3b8398268af7c4f5089c75edf05a0624f046a422c84ce118bec62a0d0c0a8a05473f60a43ba2a1c14ed21d690a0853290d50400448f321ad0d5c8d5e468d01a381a8c0d6a1d118936a424ab86a433234680d5c485c570d0400448f235181adf2186140efd02126c845c023521130139e4b2a080085e1435a1207d09a0099f04db89ea110348beb02260948c2354153125d0131906c32ae191a340d6f90590400448f217859070081a445b0267c08d484dc444d82628139c093653d42351d0c00068e4f1704c402263b2085038f5e820021785904684d004cf826dc4f50881a45f5ae228200215319046bd2c18e22267c13ce081a4226046a82002ff5d09b888b624f547fd426e222d813150eba0800899e053992031080408b604871203d1a340d5603570b8a21d7435cc1af40506145d040063fea34680d180d7306bd020690a0c04c40517a4b3d09b88ca6024304a7c974410010bc286ae06c30ae1909b8854c44c5013100a6427a8440d218013c54178918540c2e0be90c2f0f230d6606b581b10891015320800891e4374a37590dd88d1a068f81a480d340d1e06a582369242c08db6372093685bf3b6ca3e991e410be88e8a5fcabe138663239a90de0072603a20f94c261419820e8c19822c662d118f8b478b0fc10c4f09aea73888c8ae1482f0a14c0130e16351d0131ed0137ec7944f51199a5fa9239f911560de7037c01c90110e49d6344618e2123cbd845eaa814e8126c847823d0013710d5c8d5e46afa1ac11a34068e068f81a401ae60d77036201a84a0bc289c14560a174a08891782ccc4788ec2866691cfc8de7037c01c90110eeb760bec3ba062442347c6b342a190a4c066056bb0661a37722df9dc1c10058cae247e0800891e4ac8024d9177c845a09860dae94348ec203d042a190c940a4f0cc30400448f2198908e408e6048ba2dde3ba4299c254434f92a561a827a16198a1674f9fe8e70474d23aeb1c7810ef1cfe0bc28662464f819440cdc8c7e17b7449a436d236dd0db88d1a068f81a481a7d1d3e0a04087723a624a0525040b3a03f411c708d56b05446dba1b711a3e0692035201a462b444f3e394c2dde3a1417891d1c874843780379c0e320736337b0d3e5f4706a082810ff0e23bc1a822b441001123c847203c203c39091c85028e3907e6459d472f875b01dd826e808770281446e843b8140826e41d901dfe0ff645bfc7288757821de38ec1409fe1c21dc0a04fe9a0cc485e048658bbf830b018d00c620c66030a273885bf8f0e82813231869f21a850d44a04a468d01a400d2406da035801ba060a9126e1ffe0b3b0fc3040042f0a2a28151c11fb497404c640dd28dd646eba34681a3e069006ab01b241b6e38c71dca0c138137e89be5c6c217708de8883a04c70d6e4579410010bc2881a44c7a21580bf42bca0f9c0ef307e303ef88dbc0fba454331b841f8e8d178dc5045a044d081a859d3df8868782ce816ed11ce150c8b0702cf11a911a160a9f05530345c200c8fc7474723a3d0e908749437801bc81bce06f40713039ec1c5c0736038911afa342c2479744c8a870299024d908b8046a4226402a84e58313c8d748c1a3ea545ac234e03d7918be0b762356026fd137c89860267013c513f688af045739c39c0bb7ffa24d2e790895206da465d234680d5d12ba150cc587432c8343c8c8e4686452f829aa34dc2dd9d5141e9174c48d1f069b835ac8d288c1a8d1f3afc16f4239ed0de0468c05bb0e8787430e96e60a886dc434901a448af23a261ebd468303d2258add3042a190bc489cb0627917748c968c1a22f0116b01f76c5f1473da1cf91cfe86f0037901bd01bbe071603948389c0e4046620557a58ac74f00f5e462f85ab4467a84f14b6d017f0b21417898c9e8c5f1cdc827ed099c0c0f04df2590917d40b766fff08960457822b808d48947420b212b8109422fa1ebc8b761d51312fd82a458ac0a101f495d7729d6848f2247d150c8a72054d02a6c153c45ce44e58313c8bba461016f4239ed0e7c86f003790387c1d1c0e0a071381c841c9c0e97230f8272809e088af04a3a12b88a8e86ae4974234681a8c06da049b2c1500a6245ac3c4d0a8642f12331918be05401cdb2339d115e340f5ce587ddc0cf884f142ff019302b642a19198c8c1a22d603eed8bc045f1473da1cf90de006f2070f838281c4e0e4e074b917d913948c5f02a00e6d919ce88af0dc72d03d16b4f9e2123e8a864663213c1115e76ee0bc48c6e4af4a317c181c05ce0b21217f0192c067c474b23a690de006f4070f838a813944c4e0bc48e8e62ec874982f121c051c0ebafc437801bd01c4c0e7b0389031b918be0c0e04e5059090bf84c4e123c8662466321e9174c48d1f035201b100db00dd602a6214c814cc09364337212b819f445b14380a1c1175f886f006f5830681d2c074a22d60339d57d23eee123e894762d5916b0295aad5616f4aca208028cc6460d0c15175e62de8436d239ed0e7c8d1a037801bc81b960e730747038281c9c0e970673ae7ac0c4c05d007ddae72c0cf88b7a020b218f8192e0cb75c56219380ca00c5a0575100ac7b743f1d728a39fa22b9c57d85ffa7a8848fa2a19198c8a7e029f38c985432293c16ee3e418a45091f45432317c2cbe84640535894786278e50471c04567435721ac11a3406900346035180d420b775c670a86629fa39ed0e7c86f003790387c1cd40e8e070501c841c9c0e971e930293c0802891f4543314e515340a9e22a38251d3eee08af0fca213c5720693a3442305a882ddc15b2150c853e053f83db91ebc89ca04cf049ec989c2a195a148c6e4615914ad14de7cfe150c8bb2053502abd8a562de856e0239f916e40de71f2081cc088ee9ea10b830c1a1e93226fd0e6c96d844c30379c18be1a4226270cc645d901e9174c00fc75ca2913c88a0c0f5e55c3230687d622de856e0239ed0e7c8e7e437801bc81bce0e8e074b81cc00b828b4703250e7ac7c3f1212123e8a8646632317c89c08a9a053d8150014fe0f6e44a3aaddd18342de8473da1cf90de006f2074703a5dc44c1ab91abc8d5f435829f841a34068e068f81a400d180d4606d581b600d4239f402472246d71704ba289a88c1a1e93226f91cd68736426701bc81bce0e2e038881391e9ac247d17642de856e0239ed0e7c8e7e437801bc81bce165f542921c680e60046402670251d09b885c144c301928af642479150c86da46dba1b711a340d1f0349034f80d48069105258246d1edc84821d8e0936859bbd3682f0a26fd137c8bf31d1d447682f0a19892c1c386f032e232e90c84064005eda302c193c15df0cdd089b7fe11f4a0be94476137d05e143312e7901974865c43288327c17b68c7e033721ba51bac86ec468d0347c0d240d3e068f3e3682f0a2fbc5edebe0a09b9065e5f100ce782cc911f17cfe4479059f01e41fc7d11e10f2485a07e7305767e3d14eb7f1f14eb7ebf05e1465d2f80c32e4562c668815cb1f4981e41fc8c10010bc2855802ac81568156c0ab705ed01d701dde0f1f07bd81f481f4c0faa07d583ec81f66080a040782f28179f11460ca419720c4c138518d50532044d849e5855c1532150cc36807dba345c887091fb4374a1bb11a340692069f0352c091c88ee2220a166489942479809485760617907117fb607d042e00b801fd0c10050cc4c3d9202530f5d0aec0c2f0663819d08850bfdb03e82170086ec437822108f9e846590f841f3c8401620e81f410b800acf1fd207fd486d816060b9443f607a322998123c8a866019824d91a8c8d4746a5a34680d1c0692069f036180da40dae036081bb0091cbe1202a622d3d0bbca9fd447701ed914e4063e05d31004c72f286f0038c839ec5bd0855117000512848f22a19198c85040ccd2313c1cf686f007470339d8066093646a3234681a7c0dae1f09017790f6c8ba6053f38a385cb82ce80bc0943c1efd036b9091c973e12370599059f404d848f22a191ffe404a42bb030bc86f8438203e830e2c1f3cc3aa42a702a9c80663973049b235191a8e8d1a0347034f80d5c0dba036a0246d7c240c2605b5a12000f6c89be4327013380a3c96d1438e21bc00de407440747c3a5834d036184a82bf4508d52de85f58839ed0de00e8e048f22a190cc48cc660198e5cc126c8d4646a3a352d1a34068e0349034f80da806ec1f0902dad0cdc87b64327033e80a4c38c519cf0a864505c04b82e483ffc7d220b3a084ba1781188c8daf434706e085a390df81f3c8b3a23430b072019c33c9fed81f4186f043741f3d0b3a0a1e121685432282e026410050b800c2f05678fe9024ea9ff51fcd8500822c28420041fbfa1854323ffc0cb20d0f202481f4183a68aab02ab015380aa20aa7050582828140e0504136903d6d1e8c8f9b459f0fa441f3c8acf21362306880663e1f03db30cd48678889b219fa34680d3406b406df8ec6508d48622027a1279833121ba455cc950e123c89365cb9835191a340daa06d71628848f219d014cc4329049b235190d488d1a068f8e2a50c800987774104a4044d82e688538c2f0474723a3d0e9086f003790379c1be6070a038c839180e4c0738073d81c181bcc073602f130bec3e7e05f4463522b980c420aff615b0fb388600863e065ba48511bb6868e069f836bc123685b40bbd42bc428921a3811dc0d3f091d040146250326818d48bfe52180105908b039c3048788bac58d410050bc48cc64673a18b8175e42d413afa39ed0e7c8e7e437801bc81bce0ddf073503a6c1ce407240685232b80be88c9a05ff290c0082c88c60487b87f831083128856c42ce065ba193a156c17890c7c42ad4657017d11cd48e6b437801bc80e320706215e21a381a6c0d3f02352246d08b2f4f21a9c0d6a0254213b111dc09860a2506e646e72e75d0d1c0d1f06b5034dc24f284f408d505e246853086d0e9c8e9f431f01bc80de812144735839581bb685f4434702b981a6c2e260b310401448fa1789198c89474380a1c091c0c8704437801bc81bce0deb07230396c1cf60df6039501ce80e9c0de6039601cd80e940b460673a18b84ebe86210625017d115cc0cae030622bfd1a1489af05d301059119405de441f82cb91b5e8b160347016c11bb6e27e123e8cc66100900cc83c284a402990226c848e4248433a1079484880cba432e2251d0c7c064e0380a1c091c0c8704437801bc81bce0deb038501c641c8c0e7b039d037980e6c074a211309d7c673d06ad5de4327c14ee3a030cb90662433a107941974865c431f033a80c9c421b474723a3d0e9086f003790379c0e140719072301ce01cf6073a06f301cd8844c0c6a4f9fa2ff9130c09bf543e04ec8200a17891894063002fa22b980c188aff42170fb387a66105a198c8ce7431702ebc1a14b98a074da1d391d3c8750437801bc81bce0deb06f701c641c8c0e7b0378839ac1cec0e0e0635231284442a4307a67091f46632319c0c6410184735239ad0e6c86f003790379c0e4c0e9603a7038180e9041df20f0a12900a6441af44a3a19d019ce8baf0685219380cb88dcf55cd01a400d6026fa123c937d7169091f42570117014ec094755b722e781b648b1e4348022580d3811aa82b88c1a20e52166483960f9e4ade82bbc86f41681f9ed0129123cc1c31c5a234681a8c4033126d091e424801290123e9018430b018501cd48e6b439b21bc00de40de7074b03a1c0e9c0e0603a40251d200d0676198cc1ab15c6ae7ac955c198908f005310247234f90d4086a2468d0347c0d2406e9036201ba0577c19ba0cc4c190423c012391a7c86a2468d01a480dd206e8065d219710c80ab9a830485cc20c40ae350ba80c9f02ef240dd2a1c1989198e06741c42a18841674af3e150c8cc647cf2e7ac710a9f3f0673a313c19f4054105d7834291e8cabbc4327032bd0a640b9a032e228981b9686e646e72373d1a34068e068f81a401a8c06c003748355c1a6e06c4036c01ac053fac10f0a99091f454321989808a0f9b459f1017c75e63afc203822ce81f3c8acf09c5100cc80ea84a404a3b042c12368d3e469fa1a810d428d1a03470347c0d200d4606b981b001b4e06e906ab835a80dc00ddb069b81b100db006b0087b02dbd0b6c87b645070327c174c1246029f019b90ce80a6702a6229e9823c40c8480323a390de00738073dc11d832036bc87ff9043d0cb4121443108311d0c6c889b142827cfd09e80c9a05ff22618274c26f9137e89ea1428098f854321200121407b6429f103a4091c8d3e469fa1a811a34068e068f8369c0dd20d4e06d581b100db040ec45d3016d0248c25434533812a1113640c847a322a98189e89da0bbc8b6b45cd381d848f22a1911dc094a02530252c08f00a4b205722e980b6840c8455302ab8200c8e8e4747a1d210de006f206f381c640e0c073604b7211647386846a5218034dd0a248d1f031f13cc8200a1789198cade8473da1cf90de006f20394839a81d1c0e9b073903a5c73d60ce7431703429195c05f446250326817fca430020b223190054247d0cc48cc642ef236b91b5e86d846d9236cd1a34068e068f81a400d240d2f06d381ba41aae0d6a06af81a701b160b6b4235215310c9c0c9f022c822f909e809ea0337213712780867404c30275d0c42407f031c239ed0de00e8e074d8e1fd19ce896a51070a86455302ab870fe86f0038c839ec0a248636464d1f3f848f224d91a8c8d1a028438a9848f250f07bf43f555fa78236d091c891b468f825282234869e047d2fb1972e685b403200cb7859b850f07bf43f5542472246d1a3e111a434f01ae80d780d4646a5afb191a3406920695836b88bb4fc5c7cdd005202550090543501187cdcff6e02242ce87c90236a1676fc7a1676fc96123cc033049b235191a8e8d1a034701b481b5c06d4201b248d0243e8c9f16d70b4f42ef231fdcb9c241858928baa087c0d3e854323319265685d049e909af0c190400440d21145133eff5e0ad294720ac89da6802c8a9f055302aa8155c10064b2581d210e948de706f5837980e0812507e3131271fcdaec99d79bb14848f22a19800c8d1a06a3024d914ec054c43622347c0d40091b424140028543236180a988a73052587b682f0a19890d188d1e4348a34681a3e069206e5837580db83054065d219710c820c7f73c1064117b708f270c1120772e3069a469ba34681a3e51ba123c844c023d012391a7c8d3f4350234680d1c0d1f06a3035381a6e046a422e3861847902e58091cb65f0b5104dc44f5a273809cc3d2c08d5044c4ed53fcd478721de91a1efeb67f908b3a0a4b8f7e829d6fcea0fd48d0f7f633b13059d0f9243d041001123c8409020501118111c076403b403b5d1a1e0877023521a691a6e8d1a068f81b69fa245c51fc7c3d290fd007e6043bba6082002247916743fa6423903b7d7c94123a29d63dfa7ea90a8658b1a2a9dfc642a19149e064a1e2fa19850aa2faae150c8a0b189392508417116185bd877c8757b23183790e729f9b8fc807e9e3f55468fbf5388990f7e9f9d42dddfc54391926ae49867ebe8d0b0343034381a1e0a8a0547015247efcbf7f16b92ec09faf0a868543217851ffe3f60450381410226485e405e701ea91ecebd32434d234d91a6e869c468d01a381a3e069006a3036ac0d4006de06d90e81c184c11da177707fe1f280f5796b92e759efd3f42850381411fadcfd3448f417850cc48c37030e030edf99c2b9859741a90884c2929f9d41491f04c313c13be98d033350dcb48860dce834d21a711a34069006a3036c80bc0972f177f04e80a990d5f06e73e098523bf3a82e03c5f862f827e9293031be1f64fcee7e6a3efe7e4a3e6e28784f4a0f20879c7e3d06da4a748db782f0a17a5f8f43d3d0f64b44e1e9921a691a6c8d1a0347098511ad449e66888845a068f834dc46d410010bc2855902ad372184dda1ab92218357e1ffe3f1707c783ebc1fcc07f8776f05a15c293f0f44bd03c6c1e3e079603cc8f9047de2fc0a7dd68f2a03e90cc391b5c86d8468d0347c0d1806a006cb0c998148e5b8e080085e15f768fbcd15ec857a468f82b7c0ae00d1e06dbb31882f022efd0b940b9672e706a4036c35d585238c1396c128a963d7106c95eda0d968200217857dba855902ad01ef01f5405784364a34680dd211fb7d350d1e4804b5e49f6921e301ef40f8a1f69a1524152c35cd1918a3069f54c291ced3c2a197d7e8d177ca31f8b080339f508030d3e4350234681a3e06e9036c047ecc3f435191a968d1a0349036b80dd811fb177f3ebc1f5a01409bd743068148e3eb6479781409b8bc2a58ccdc291c0a045c5a1e3c07d60281358f83a223a2d0de00de70747039f9d0243a292542144a0800b0b004dfa26f96ff686a143480365c0af48af6442b3590821d010d840d424790930f46e080085e142ac815680f78167e0af1050009b906ae5f470d5f859d050f090c4f498ae1434681a3e0d46037481b619a3c10011df40f2a03e90cc390fbc8dae421d010d8986410f075d41a311a3c8d1a068f836b80d480dd6668f0a86429c127d8200224790d5c8d5f4358234681a3e069006a301b600d42330e1f32af999091c8472227d3e64177f05e059870343c1e1c525e0bc2865c465ba61240bec322e0bc48cc646570182019ceb9eb431303a5d269a31ae0b9c06262747149733370686068702a28151c05491e962db188a61218890c21a690d388d1a0348035180dd2ec0e0c022dae15140a8e02a482a5823f693190374a1bb11a340692069f0352d719c20bc40d424797c248d3e469fa1a811a34068e068f835181b560d37036201b6073e8054c4539014e813f48936422ca84c86558f6e85398f8491a7c8d3f4350234680d1c0d1f06d581b100db039f40a990c4a2e3905205b2b08720435081a846da485811344fee09a2099f14f509e6138f05e1582a04fa17602865c44df22fcdccfc178509b889be45f782f6d0c02051942848506869f24430350419897bb20fc74a560343c2d063ddc468d035180db406e9182a0aca05c668d3f435021a890d1c0d1f0349036ac0d8806d8037401781668e065c5d0b0cba9c61a59a53e98c1520800891e45432f63c1edc852605bb8f6747b8c8a8a0547047ed263206e94376234680d240d3e06a5ae318200224792d063db6048da12395cc02c490242023b81f76881a4477820dc126cbb787b4b0d3e4350234681a3e0d466bb90400448f2246d091cae60162481210103488ef041b824d976560d4646a3a34680d1c06ae06ad8137126d6269e0800bb8e0b418f6511a340d3e048da12390908ee121a8c06e90b03a1a811a3ed76e16ee090a048da34f90d408d1a068f835180dd206d808fdb5d482002f4b925d013191eb7a34681a7c0d7606c30f5710a9888f308fda20690dd484d103470137129528d7b0284b04d8200235e80dd211fb1d01215311b0e86c443470347c1aee06a01eae223cc122c081a4268813710a1228ba08008917448382069131604dc45150a178200217851a8c8d474352234680d1c0d1f069f01ab81aec0d7b068f01ae87a76940613d429505180c060104c582069120e0917428485198240096e82f0a26fd137cad1642633d258a1e1eb6862f89f78545147b847f051282002236d11b4844c60ad12e8098cad16834d21a711a340690037483628971444542f141a4509a40692036e0bdb84cf09be898423258200224790d180d465b6d0400448f210240814088b022302238111e0448024c83adc0ec808060405812487a0a3aea0d34869c468d01a400dd20db22a4f3cd642de0f4040a04f3e20b920abe02c321b391b3c8d1a034701b680d94c142792611fb046b217851ffe069a469b234dd0d38b011468d01a381a3e069002b081b681aae0d6a03700357c1b2c0db205edac1380af485e0430301728137c89bb431102a2c0a422bc5131f0ebf5e6022dc8148e05021af70f30c08d8869a469b234dd60228d1a03470347c0db40d8e18270dd3c567417852a5c1535605f05e25e41a306818560c2702fa239a90de00e7b1e5a216e8148ef1c20ebc859e0281016e80cc4bc9308fd8f28018dcb87a43108313c19f40eaa433722998578a8d6a4347034d846b419890c521f3f462f8f2400ce8075642f0219b917368a7706d52b4204f7c1ba51a34069a11ad05e146d721b616e868d1a068f82f181ab40d6f06af836586e9ebc8115ed3c5f42cf3c7d82fd01510147e29dd137705e143af2140808d8869a469ba34681a3e06da06cb016e860583353602305e14281011b10d348d375808a34681a3e0abf036d0357c1b2c0bdb58270de0c2bd421ec3f1421ec7bf4ee701196091f4663212e80a0408771dfeaf03d170c0b8b05c702e3c0ec40efb079583e1c1f4c07f207f58f0e978903c101f7d0a471e2083f2d189e199a45678e85439f42ce816ee11320a8d252492896845a25290f4e5e0883ef978560fcb459d0a1a50d34869c468d01a401a8c06e906d902ddd9a3c1005159e3c194378039a8783a873e437901be81c9c072e02c6216b9107ce7160c708c6f55fea494483d410051c8c0726072d87fd40b1885ae4211041682bb02ceddee4f0250aec0b3b163ba14a40eb0ef7258ee8f7f5dffa1bc01cd42c46473fa1bd00e12072023df0e0f038f11ef9ded8efe4773c3bc958ed0576059d8ef100800891e5deea102408140446044701d600ec8076804030124811aeb01615f1034d91d5486384347018841a760d6a080f823e816fcdce6646205ba6ff50762077d83cac1f0e0fa603f903fac77a00fbe459d816e9ac7cb33c18deace84378039180b028ad675c3091f46632296c0a5c0670776d0400448f211c811cc077407792c05862e80b7e076fa1de90918914c50d311323337040142f123dfd773c2c464637a39a91cd686f00379039180e88071c0743816050b008660456b01824082c843102183b95835d01af0987caf8958bc3dfe1bbe8dea4378037ac1cf60744073792af851b8658820021785609c149a04dfaa4b84df42a28151c11fb498c81ba50dd88d1a0349034f81a96581e11e6206a1676d63e150c8504602d040142f12157015740afe43250392925461986123cbb2b1db1234681a8c06a806c781b441b4e093642d10edad1676d8260bc289061b5a22ea80b6c8967460501178117615ca0800891e47ff834f80d5c06be06c3036b87152854c441b8297c137e936b1624824d90d488d1f06db8c1381efe07e1448f21785126c86a4468f836dc609c0bdb43f003f181f7c0ef303e702fa80c943b13054323ee9766e07a442823b34894fa29980ba8e84e0cc4853443d2219d00cf00c4f02f021664731ae2160800891e453b024d91a8c8d1a034d01ab871528837020c8aa6826e419280cc292a20a2104004247258f848dc24791a7c0d862c89048e49038d4689283aff9d87a36c90d20069c76113b0b059d04c199a3c30282b9435191a34069a059d133d848f21239123688f222750db2668f0b3a75e30db706e73aef9d798ebf075d2b9120e028e06438221bc01bce0deb073d81cd80e94570a1bcc947f224715cb0a658c15065d418380c209ece1ffe09eb5d6c89ee86fba37ed0de00deb06ef83a380e80100670bd040142c0249dd15ce400a080285e242ae02ae857fc29dc62b4eb58793421b8e71c21dc0800891e45432ead909fc0504050381e251e2c84ba1d312e860743c8d1f182a218381a6e06a406b581b715032069203488e8990a640936422e011a909d0044c173c04dc9d342272c189e3a84078b227f8754c04ba05432ea8918340638439f21bc81c4e0a6a13bd0a8645530401935e8277a080085e143312a6c4750c37ff04dfa26f909a0099f05eda1b690db88d1a034901a980dc40dcb0348832e91034898b041b81068191686760675812a1c484100174ea1786150c8c5f1d2f831b91cf6873e437801bc80e2c0e2704fba2a684ef410010bc2ba6f5c0b826fd137c8bf304c70267d30bc17856ffe09be426802f6d0db4b86f7473078942800e9891a3e06a408533a6086db8c1515bece861d20c2a19153e100649d909f7848f217850cc4ab7d5bff8addc54100d1f144c01b080d8806d606eb02f6d73d206da46db215311a34068e06e58af041974866e54fea25995dcc1785747037ff144c026fd17b68987036d234693f84c1510c1c06da46dba1b714f660d1a068f81a481a7c0daa0352037580d22048e448dae7a47170c59e0800b1675c482226c08d488b6027a0bc1440d4adf51a3e06a408530e8606ffeae1a0c202811715b0ceb703b06f207270b17848f2aa28126c85de46a321a911a340d1f069f036a81a3c2e601737091e4247251b1b514b7186634e76c48f4153126320d864362234681a3e0d460350160783902e1d50de80c27073fade88210099b8533014c817369b4e123e8a86454d014f80cf885d0128f0a86431338e18331229980a64066e45cdb89983742e7850d241a8a5892aed60cdc8c9e17b705e1460f8306c5edc372d73ae8d1a0299131a86e72e74d1a3e0972249b091e46e5a37391a340d1f06a301b10214c41da0802845602e80256d108e4e8e0ca21972123e895608b10401448fa1d210e948de706f5837980e080416446309478463a33d85432e2fc6634247d150c8cc6453f81500128e8701438221bc01bd60e7b03a504e08637410010bc2897a075383b6c1e360f1f03cb01e641e76e67a18162f6e214c8d464352235291a340d1f034801ab80d920d1e06db8c138137e89be5c6902f6d70989f4218b40c270b7d8c6a866321c090e0886f206f581d380e940d0a19cf091f466321c041d1c39795c3d8947828f239dd0de838ea198c8e8e074d8339d1956a20e26f836ba123cb96d0cc5091e46a301aa012ce24da0ba80baa21df091f454321789198cade855e6839ed0e7c8e7e437801bc81bce0e6a074b83a2c0be88649032f232ac19ce85361c4407348557c2a19198c8c27032b0b7a11cf68e7f437801bd01d1c0e9b03900339d14fc3936155f07015c2921bc0184eb81611560a865c92a15482cb887014b2c21bc018be0e7b18dd2d116a4f091f454322a6814d60d0a45d78947820021a301ade081a44cf89ee86b5235ad0d1c0d1f03730371d5c3c1789189e08ab1c7b8e45471c888de5a8ea316818be0df7437e2e2b10de006f202fe340882f12118808c2390316f4231b918b40b2a1c5622fdc0bf80b1a439321ca10de00deb070f838acb164247d150c8e7b439f21bc00de40701070f8389c128e89ca053704f08200a247d150cb8661c700237908e084620230011842ca284200b37a277d14dc09ca44a3a1c490de8381e189e08ab0e5b8c6e829b19bc87132389d0de006f2073501cf870888c5a18dd05e155be8e34071a40bdb5c26098f82002a34c2f0c10012944898b4fa106625c5e82eb84fe415327112251e0c5c16621b6e304e56fb0c8f0cbd062833790d3e0357026f96ff626fe0d14068819cf091e44af812c412cc38230bbd0400448f2257c575224da1a7c06ae06e58e2a5091c89bf450b0cba9c0babbd82f1217d12c84b81e1a740d3e277905e24663231280c4c4ec20c5c0cab13afa6904685418f8679433191cf696fb43780323ceebc24790db48db7468d0347c1b5c06a4199585de842d0b2e848f21b691b6e8d1a068f836180d4841da19ce862606478174033e47cfd39c4247d198c8bb204ad033dc2e8c33191c160e8e04b722ebc673c1789198c85f4539c24e7c39b41c790e4086f0037a039a81cfee1120db48db7436e234681a3e0692069f01a900d22581e1bf6b85846f58309c0e80b7a2126c853205cb04a88816231bd1cd4905a0378037dd722437dd1bf686f006f5839a80e80e1120e028e0643780379c1cf607367089040042f0a1ac01b2e09be44dfa181810742bce0bc4ade8461585f4836d236dd0db88d1a068f81a481a740d3e035201a45c13c24790cc48fff02ef212c0126c88f2023c0252c12940c8a02a6213a419fe0c472a810ceb0bbd091e42472581c28d8609a123c866245d982e580b941333126d091e4331219b917368cfe04a7854c848f219890d5c8d5e46afa1ac11a34068e068f81a400dd20dab036201b601b9e0cba432e231f80cdc867e067f017790a98894f17370662540caa251198eaea261681002150c85e143312deb91a160d171bf522f5c0bd80c73033501e100bc80bce03ff21491b74c17850cc4b7e342f502f580cd80eff6a8737cb1be789b486fb88efa07950d675987410010bc2b7d6476d010101796dc3e0800891e42f0acdb9100e04911bd10f0e829203edc1e1c0f3e6b1f37c5429203fb81f6e0f0e079f33688200217856f78855902ad01f481f6e85784309150e9bdca3be81e54d5fe0800b7b21bda23b680808dc3e66d0958b1e1d05e145e5853801e1ccda20800891e5b94a2058102e0472077f81e11b9cca1590b920abe081d0daf83090aca06f042acd02f022efd6f1c86c946cba1b316b8c0d1a034801a480db406e906e781ac417b6b78321a105e1457b215e9159c86c646c7234680d1c06da06af02f6d0c0c26fa0bc2b74f468f81b600bc0b74b065d2373d0d2006b006cbb09082f022efd0b94376d468d01b240bc2866258160175156cc19890dd2413e0bc28dae46d7a1b611b648d1a03470347c0d200d2f06b781b680d2c0d5f06cb01a70609c0bdb598d0236d11b4857a445f211450c0c0c07027b227384ddc17851abe0d966121104f0cc505e1433122fc819d60af645cda1b290d1c36ae1b5c8daf436c234680d1c0d1f036d036381b2c304e6df705e14523812391a7c86a1468d01a400db406b006cb8c138137e89be457b215e90bf4d6e6080085e15b8e215640ab407d207d503ec80af086c9468d01ba423f6443a6df48f2a079781e70148e13c543572357d1a340d1f06a301ba40db0cb6e1e7c8d0f029201848565013c54357235791abe86b1468d01a381a3e069206a301ba41b1c06d803660cd1c159c2bda6dec8c7207f503fcd9b7417850cc4b60c4639818e818ec066a066b01790179c066406670db5130fcdb7408008612065d2a0641b968dcf468d01a400d180d9719ba081a8200218481974a81904df2373d10ac069006cb857a854502a380a9236b75b620db21123cb65e468d03518126c845a6a5304005b5c2dad11a34da420b9836be1b5ca227c11de2588091d0400420136bb823c36b09b2f23469b50c10012e28206a6c2c368f1b4db6af848f235181b4e3691126d2d94091d091e5b50a34681a7c06c606d5036b8091c891b4567015e116ce0bbb42530b9b820021a301b4e081a4242015c05b7c24796d208d1a06a30369c6d220936444b823bc289a236e120cb11e69b410020800b6594201015880af08adb1b3e0da0d1a34069a03690d83c46dc3ffc1a8c0d5a03590369c0dc20c566ced089705cb023dc11b685a848448d36848f23ffc126c8baa05b722578090c08da469b234dd0d1c0d1f06b5036980dc00d5f1b078a33c0c4404dc42760269d138c9852211234fe0800869a069f02369109c246e0800891e5b1ca34680d3406d2046d2236d6c783645049b2351d0d48868e068f81b501a3c081a42b8021385b7c1001123c84b2022d0257816dc881a436a21a3868dc2479129c094a0b530400448f23ffc0d180d460359035bc1b4e06e1040d215c016de8b6b4427010a4121605da05d382369126c8c56069b234dd09f0068e068f8271c1aae0d6a06d301b801abe05a94311011f09f041b251b2e8d1a034801a301a8c06a15c67040042b1010642d54cc586af4d63e0a92d7ba148e359d1ae68d7b80bc08bbf48cb8d7f16b708d1a03570d6f93e9859a60800b32a040d259a5227c8d1a069fa1a850db4068e03480c1381b1c06b0667f0a8a0547047ed25d006e946eb234681a3e06c906dbb5be8346234791a340d1f06d7037580bc0b341177f06e9036c35d4836d236dd1a340d1f06d7037580bc08bbf448f219890ba80baa226b06740cdd068c4348a34680d2406ae036481b71adf417850d9486cc434701a481b1c06b10a048ace82f0ac138612609be42bd218185edc1001123c866246a301b680dd2304e08fd81781177eb5a8049b22e68129e066e467fb5a18200224790cc4849004b3056550cf0054c497401b1165ec26fe08008dae436c234681a3e068c036d0357c1b2c304e057b2d110137e883a1035040059728d60164cc330e46d721b611b648d1a068f81a400d180d96034e0c85040d4cdb02004cda164cc330e46d7258a59ae417850cc48c36061b8187018740c3b033603b2c0f0207c603f902f1c0bcc0cca06678d4910800b5261aaf236b91a34068c06a302069123c92945aa513818200224796a8c92c21aa40d528126c8d4646a3a34680d1c069a069f01b240d3013b9046da22f90850084e64ed328842271034820021168a474d5081fec8d0f142a330a8200224790cb2125b046d21a691a6c8d1a034701a300d2806a806d381b901b3c081a5944024d90ae00baa0485816e112ce842c428b0654824092cd855f304384c3940f844d040d1974410050fccb45b44170d188624e3519082d0c4f045587500396e18e2148e32fb430903fd9231604005a710d39d1a340d4603540d415112e08db469ba347c0d400d9602bc21070247424794c28093643d9212b818be0c6f473da1cf90de006f203908393869e63478448f212c8696a2eee123c8b4702b1015e11b2c8d1f069b8236d11b4b4bd4259017205ddc10010d3406c9046da20d82bc4100115b40aee1a542d2c069ac8d46468d01a681a7c08db420c848e848f224d9095c045c025901ec917768c5f02e4031bd1cf6873e437801bc80e420e4e1a5aa2d1c697a08db434d234dd1a340d1f0346146d82f12225808980f4f462786365163c85fe0ad90b9b46d5a1a381a6c0d3f22a90897046da1a691a6e8d1a068f835180d406556123c925b046d21a691a6c8d1a034701aa01ade0d2606d30d1e1094808971a3301fb1692007b244f7a27b9151409b702f02129820f4247d150c8cc6462f8231c18de8e7b439f21bc00de40701039483a382cda8e9704a3a1661189e0ba605d782eed19ce85c805379086848f22a19126ca61405d501ec9177e8c5f046382a2818de92aa073da3dcd0de00a7b04d581c584fdc2e5811ee0bbb42d885a88543214101e9e84c402260236d2530275a08008a865a22a281c0a0807b247a7ad1381034899f045b027b92660236a123c868c468f234681a3e069a03520236d2226236a624ed0fe08008d5f06cb026f910ac15ea0800b40d46a321a911a340d1f069581a680d8c06c906d7034781034884a02002247d150c8cc6446da2369116c0896022c810a00f648578462f81578159c8c6f59f4839ed0e7c8451437801bc813960701070f81c581d1c0e4e0272027e90a800a7f0673a251d0c4c05d0163d04005a03020690d188d1a236d0e1f0713962c8200a2128082c8a4719d0a34681b4e057019fd21b611a3e06a066eb091e59e9823691a6c8d3743470347c1b1c0d9602bc22b3967d2093645d50242c177685a40b6d091f45432178909480b9605dda1781174c0a8a18d681ec918be0c6f473da1bc00e020716039101ca4128e8464053fb382820022479123e8a8645d901164109c045a045b024d90f6484a4062f831bd1cf6873e437801bc80e020e1f038b0389c1c9c073204a3a29fc13f484e44627822b812368d3f435021a850d1c0d1f0348036381a6e06b006cb84dc50af0898602af02b3909e28b1e45a3829bc2e8c2479150c85e2434d01ab81b5c1371446da2369130c0896022c81168116c093643d92226c129c0c5f07a7a2eed18de8c4f05d3039ed31c086f0053f81c580e44072904fda1661182e2bae08008d464352234681a3e06ae036483478137ca8d00af504841237040042920184815ec883a137f0a7357d1040059728caa810348d1e59a1285499a20c13866b8336246a32cd7d9954cd1d66a486e942b0034680d922bda0bc28dae436c234681a3e068c06cb0593415ec8abf17b7040059a3a1ba51bac8d1a068f81ab80d8c06c9068f0ccfc40d424790cc491fb29850db74a65a347c9b4424792154198a0800891e42f0a198915ec857a42b882158137c89bb42a4817e8177e85e045eda36dd29960d1f05672375885542eb849b410010bc28d464352234681a3e06ae0364834781b6e081a582702bd90af48571042b323382f0ac139827c2f6d158c206a65fa868c468f234681a3e0dae0352046d9123c866245c3817105ddc10010cc4866c07fb2343c0a480612143da443865f60d3742bd2a20840d4cab165dccb960800b2f3046da4de51a6e883a068f8365857b410010834083604dfa580457b4cbb065cc236e1a6c868e06cf0a22d11340560331f089a511732d959330c1390db48db7468d0347c1b5c06a406eb047ec31f017820800891e43312cb29170e05c405dda1b611b648d1f0348036580d380af6441b08db82002178565708549143da44380d348d375808a15e91a340d1f0563020e80db40d5f05eda18184ddc10016566b011441b020e89bcc100111b6a87b420d02a28151c12e8137f04005952881a99390c85d1a3406da0374b23f82f0a198964beb2661939230dc18743286434d234d91a6e869c468d01a381a3e069006a3036780d400db202cf024790fccb288049b2ca2822b82efe0a9204811237044e02e60b0f82002247911b488db42140213808b4059e03f321138126c8d46468d034f80d920dae02bc22c280bc085491237091e582721b691b6e9439468d0347c0d340dae06eb0236d23f65aba123c866245c3817100fe00bbb53da304e8200224790cc4b217468d01b680dd2059e19260c8fd170e05c407e522eed0db09294468f810a01b2c15ea0cc4866c1924015c02bd410011b2c86cc48872347c0d240549069b81ac5822c10010bc291fb143da44381a6eb01142bd2347c10ac057106af82f6d0bf426ee123c8662424d014a40a540a56052b814b00eb20ee7077501e300f780f8707c503e2c0f9207ca0493024ac0ccc0669182aa2c1c148ec84a09e4272a0800869a036482369085015ea150c85e158a2ac59c0f988d1718cea2a9c140e050403d621e850b3c31a907bf2c7e10d188d1b468d01a380d5c06b4035c0bdbc4f508c065fe7040042f0a3ffc63688b3718e2015310bb80bb618e9a10085e0a84c4022601ad11ad48d6b468d01a381a3e0d8f03688369c0dc80d5e06dd8349c09b8936b04cf030990ae4065405f70107908f405a216d7040042f0a2069133e08b604f5a35bd1ae48d1a068f8c3b81a5427a8430101210216410010bc28d8646c3a1b111a34068e068f835bc1ad40d5f17828bdbc1034a7a844cfaff382002c6b41034af054226035a92064236e133e08b6046d24cc04f5c1001609c8b3b036d21b711a340692034d01ad00d2208da5782b05687ff8c5c1609c8611036d21b711a340692034d034f80d680dbf0348818880b3c05ba16258c60863121f0a2cc039ee0800891b4247211e81034884e059d88da820022a191236848e4242023b81034883712a3a313c14d4064a031c25becb47caf885b840c6f5809120287bf21680624e0b7718ad8b12c62d031620f8505c05a590d0f182a21531261a1b6a2730391a5f602e6043502347c0d88054c57d52dfc8543217850d188d1b4348a34680d1c0692034d036180d7006dc02a62c1501a1607cc56258c3b84f508c060300013d9896c2a190bc28b77185f81f311a2e2c4b185a83df90b4031051892a1a310d228d1a034901a680d5c0d86036e026f90a988bdb426801eb1140e2d7216e221f095f548dea4806ae0d98898c348623c86da468d034f81b0cc3320bc285e245edaad0c17fe07a146278666947ae8e7b42b414ab820022a19140e050403d621e8556fa8d1f06b5835c85e0a081a44cf822d84f5c2a190bc28fff05e30c38161dc8d1a0346035bc0dc230d44503814100f5887a1459b8adf513140c56068f827bd1ad6046609d30a86434d01ab80d680d8617b7815310f4285040627856985ae42dbf57d507c298330c3510d188d1a069581a680d5c06b404dfabdbc131c045111b730c904dfa357d0d608d1f034801b100d42054c56b90b9803e141001150c898e04c5020690f428a6a04250313c467a666a1a1e054c46c321b111a340d1f036d0357c1b9c305327d10b3b6155091b4247210a4106e206a0d6086b1434801a480d4206cc2dc7040058472c24d1a34068c184d2357d0d628d1f0349034dc0d9808da457b215e9158c633e080085e144dfa26f90bf4098e180894aa82f0a1ab80d9209bf42fd0af682f0ac1f90d188d1b4348a34680d1c0692034d01ab80d923048034c01b7011b4b04217b70400583aa34680d3406ae18240236d137e841a1035040042f0a1b6817b6b06904dfa26f9134c081a420d020e86022236e0d6286920366302c820022a19140e050403d621e8556faab86468f81ab91a6e0d6b068d023695e0a068c045b081a982507c0896305e182f0a9f3d17e632ea609c2bda2c062f6e601217865a3817861b5cafae0db10b3a0523b03e820021a680d5c08da442789be82e48b4f860f0580c137c84d0117d300707bf216e8604408db446d22268605685e1434621a451a340692036481b7060580bdb430896fc860f1536820022069109c05e1448da5c3d1a7c8611060f136d82f0a1a691a6eb011468d0347c157e068c036d0365817b68c1e2c9b2dc215f1031bd202a933e264f05e1434d234dd1a340d1f036d0365815ec8611060f0bdb82bb0bfa90d348d36469ba1a711a34068e068f81a400d180d6a0350036280a988d0b068782ddc167c2fb05fe5060009ed0400454321f095a6c850403d0a246d5e0a481a150ca869046da23690f428896044d011640a080b3e05bb8bf490d188d1a06c3015311a160d0f16b9056980f9887c256fe2b12d7d5410011034884a045b01eb118be2fca468593de8200a2a190bc48cc64ad304ce1082c8e7b439f21bc00de40e4b0394839a81d1c0e27058302cb9165e8ae602fa2312c099818e04278a2ebc9d141a691a6e8d1a068f81a300d40b9820bc2af5a43462346d1a3c8691468d01a381a3e06920695834f81aac06ae035a01b380da40dae034c036680db8048e448da23d808f4048002420bdf80f8085c914348b9d8167413c042c102eed11b485b2045f2134017b68ac70585a17e05a7c1785160e2f6b57b782f6d17fe2de842f1239ed0e7c86f00379039a81ce42e250be905e144c5026fd17d613aa150c87a149e0264d8189e199a45350133808d4a3d7473da8cf508b20afb057b81bc00dec10ca5cc08d3e469fa1a810d428d1a03470347c0d200d7a06d381b680dc8069606b501b800db006b01767a39ed0e7c8e7e473fa1bc00de40de7037a01c041c3e0e2f072581ca41cd40e8e06ff038281c4e071a0399039c81d2e072403900bb79160e2f18457d8bca45d381e86080084015782820691094041642100bc7c26d62e8e09b905e142f12262817b68bff02fa2312978341001080285e247ff8bc0d5e0a081a4425010590ad20aff4573017d117d40c4a0311013a9130c064917fd04c4022604e98200a2a190bc285e243d0a313c5dd8882e020b22b9c15fe855e02b4017d117fe0c5a05eda26384ed4ae21453502258153c7c0e080085e1440d21144090808db423522ed8109e042804df228b80b7086010ca9040043e022c180b920b3a05dda236d11b48ba6044d0116410348b2f445b0317c3d6431bd0c70abeb03e02a1a457ea1e8650f42e1446fba37ed0de00deb073503a380e80480a0bc2866247ff8b7fc5cea85e905eb030dc18760bc702f301fb15cd4147317240b981184c0d3e469fa1a810d428d1a03470347c0d200d4603540369c0dc8069606b5036981b8c0d3703582e9b87a7a313d1ebc26f9137eae77420022c1c5d022e861747020691074098b023d019105ab4100109a204290427821580ca808da45db05b8820022e58176e08db420d045182002247913ae84c4044d82069126c84290427accc84cf881a96d407e682e4ae0482f0a19895c8485ec0639818e818ec05e405e701fb95cc6891e4346234791a340d1f069f01a9171bc3ffc5c900c265cb9040042472246d08f4481a0800ae4b469f234fd0d428d1a034701a401b4e0da60358026f9137ea8cf040d2121010ac2dbe28d8848e5651891b86dd236f91a3406904fb904015717091f848f24c6423f686e94376234680d240d3e06a58b8cd1e4e848e448da241811e424da0800891e42472246d09085b2e2cb80470446fa118008c210eb082d13c044c504dc822c846a82b4031280c92b80a089813b2123e8a8646632313c14d40aaf4fc687e4c2df69f9406478251d0a82339e0802891f4b2e047fc08e088df5445094786efa37990de00de7073d81d20901439a90de00e7b5bd1059a05d38bbb85f502ff9130c95060800891e42392df58200224795b9cadf116f7a11c8125c0eff03c2047ed2c781ba6150c8a4f1daf2ded562587cc96cc02a195bd28a4f1fed2c4b5bbf0c6f55f586388200a17891cf68e7e43780379c1bbeb75a0ffc131908fda1ba50dd88d1a0349034f81a96b1561cd4072402c0a16010ad0056902fa215d020b4b7101fbe87cc076b83c381e7c07fe07fb147b8637a408431c4b6485b4aad88198d062620d12db5031c239ed1cfc90be03780379c2db00e8e0745ad7c8cc5881a8839831280c4c1f3f18df2daa11b70a864ccd2313c14d4073e490e84f082260226c9fdc17241674159017772d9e43a223a2d0de00de70747039f8887c19850cc0ad93473da1bc01d1cb5f21e5e079c097413c58485091b8a088a1a96c585e2829481d600ee80f1a03e303e5828f63e1a18de86384304144e873521cd90de00de7073d81d100e900c6f431c219850cc08cf320d105e24663219850cc086490647907b82f12331919560656210b0a8647ff82d1c5a8a07fc076703c181e0e0f3607c783ebc1fce07f807fda47ed263205c00374a1bb11a340692069f0352c59ec0a4f07ff84781091c8b3a047703f3d0c940acf0330a1d111d1486f003790395c0e5c4bbe28042cf44378039a824c2b1225a6c87bc07bd83e981f6e85c0043b82a19149e2be208d0a31bd0c708b3a15f58f9e848f219895a348529029603e1c0f9885c0043b8b12c57c40c6f431c24c9d0c4207444378039a81d1c1202080a81f010f42889e1434a4a604ebc1804180c28be5a0e87c603f90b1e47fb41001137c89bf42688262c40d41ad11ad48d1a034701a301a8c0d3f2c0f0c6f55fa8638868d0d6f82002247959fa8472047301e1023f686e9468d034f848d4b32d10cc2ced076b83cf80ffc131902002219d666c10051c340e460270a16050b008431241105c0167221d881e560feb59a10ddf0735041e924a2b1220800891e5669a222c111c088f03a881d600ed02ccf08fda1ba50dd48d1a034701ad00d70b1ae58f08f1a07cb04c649b9c39ed2758b17a10de206a1754259e0802891f45432b2b511d40476049f8128009380f0f42e00293c198c8bb215f1031bd0c70932743a223a290de006f2073503a380e5c0732090104cbc16bc8cf60ba52c8f43b503e581fd607fe42e002a19149e2be2164b0c6f820023ffc1a8c86a4468d0347c0d5c0dba12a0a3478184c08370a0e081a85432293c23cc132743a221bc01cd4b11a23f692e8098c81ba50dd48dd646eba1bb11a34068e068f81a400d24069a069f01ad00d8c06ce035c0359c1b360d4b58e105c016258af8818de932743a221bc01cd40e8e20590400448f2b161088c088e08d50cc64637a18e10c52062104f78af140eac8eaa462f031381896148819cf0e7b473f21bc01bce0e6a03922c4896252b12c1e7c0400448f22a191236848e452583ddd120e04820b27081a85278a86961ba241848dc4828200c2ea85b7431bd20f487444745a1d190de00de7037a03a380e100e3f0725049d924a011ef2059091e449b2b0951e560fef42e00b07018de86384979041e90e8c86f407250aff41f9690f3059d1466848fa331957ec85c015fd2296c0a5c0f1a160ca39f91bce0e8b25bf0c6f431c218a40c4212f2083d21d110e8c86f0037a038dc1c942bfd03e0a43cc0bc4abf303d1227181896101d02fa23d690c10060a027b21470133c3dae0bc48acf0625215c95f1031bd264e93c80e890f3e57af0c4e06259f3f82f0aaf9c56fa845002c1013b10b108bef250b062606251f3f831319bc84cf04f68879811400b340589496f143d883984aa5217c5b620bc2899e0977013710a0c0bef0517a18045edc1001123c891b4247223bc1294081a4427046a887505e082e0130082f123a390e9086f006f3839ec0e6c106b0c710400448f21118111e275e0cc48d8703730aac82a6426284dfc17850f780bca571b05e14331233ac18fc9eda0800891e46e5a1ba11a3406920346035180d44093642472246d11de481a0bc28662435721ac11a340690036d01ba41b9e066e465d2197118fc065117b7091e46e5a37391a340d1f06a3034dc0d8806d8049b21531173409ea50a10662433721ba51a3406e206e58322c65d426fd1314040042f0a26fd137c84c402680267d5b7c34781abe0db704dfa26295a1c1700840c10010bc289bf44df21310131404d2026889f905edc24790cc4892a02480ad8514cc054c43622347c1b9c0cba467582ea82ef4ad540a988d87436221a381a3e0dc606af83738137e8cba44c3ab4d82980ad311a3406ae03710372c137e8cba44c50c8b833121b680dd21595033721779568286e655970dce82f0a9fc45edc17850cb88cba464f0acd117940c8b46e32371d0d1c0d1f069b01b595954178517b6898a04dfa35791abe868e068f836ac1a6e286917370c5a0c19066254eb2a04453b82b1949e2a1ab90d608d1a034801ba41b9e065c465d231fd57341001123c85e155652205c11cc0474024b0101809282ae5157a234681a5e06c0036d01ba40ddc0bdb544e826fd137c8c0b02690181009a0065c46e72347c1a6e06c402a62a7f509d0068045d5822f8235417850cc486ae06c30372c137c854c432e2299818160bdb46dba347c1bac0c9f0cdd05e143312ab551a3406ae06e5826f90cb88cba4605833f818fe0bdb4337236dd1a3e375a0bc28da7036d02f6d513a09be43030302c5b7c17851b5ca7c90db1040042f0a198954108559055b83ad8101e0bcf1513a31fc190c2a5d15410aa65556205de46d721b611a340d1f0374837380cdc8cfe0cb9091e4331233fc0cdc86e9437521bb11a34068e034901a680d5c06d206e58356c1a9609be42d421971126c851604a50269d13d411aa0cc4aa8a02ef2aa400cb8867e033724a7c261c1ba61b968dce468d0347c2b2a86c42533091e46d7236cd1a34069206a30362c253224da123c866242480a98854c88d1a06ad035bc0dd215950337217790db08db3468f81a480d400d5f06e70362c137e89be432e2153119f6065002730246d134e895e13df0dae091305de848f2198912cc053c097a05de833122e58548e066e490fa1ba50dd48d1a034701a680d5c0d8606e58356c137e89be432e2a9250a2c0a76134f054c4274285995228327c32e424791b968dce46e7a34681a3e069006a3035681ae60d7a069b81b100d6009364283026fd137c853c02a62139809d02a2b43280146112bc11aa0cc489a752a1a33ed30a424790cc48cba46e5a1b991b9c8dcf4374234680d1c0d1f034801a481a8c06e906d3034dc0d8806b0035102d3d137e8b9602e5024d90cdc853c048da153112bc04e808d50400448f2178553f2a89d04df2a2611816044604470a5f432e419890cdc8a7a0533054c8200224790bc28662540c82f6d137c86da46db236dd1a34068e068f8372c1ab606b806eb0197119748c7f0337233f819f606501425a2238111e080b04f789a782f0a2f5c0bd8076803c202f39425c10010bc2866254950a6c517ae0c73063b01da00f0805e405e70612550320dcb437323739137e89be468d01a381a3e068c06a301a581aae0da6069b81b100db028cc546782e580b92081a42288213c23541001123c85e143312a611102e04720473811d0100e297a46e5a1b991b9e8d1a034701a400db406e903770355c1aee0d8e06d301ac01b2e09bf44df2a5ec0b5485a942fd017280b920bdb44c7a19b9159686060605818101434857a454382ecc34041001123ca978422302238100c297a46e72347d3ccc1904a27c32e90c82a3da0bc2a91614b7a34680d5c0dcb04df219711816a3060cc4868c06a301b680dd2294614b3032e95258571a080085e14373237391b9e868e068f81a400d2c0da6069b81b600d6005de44dfa26f95298081a44d30213c515a0bdb4320817e816ac993608d504004331220dc10740b56463f904f8200224790bc2866245cb01728126c866e429e0a4b10dcc8dce46e7a1a381a3e069006bf01b100d60054c44dfa26f90a6884c604c589f405edc1971193ca3060cc4879c09e2a1ab91abc8d5f4358234680d1c0d1f034801ba41afc06c4036c0373c0cb88cba463f8321946cc1001123c85e1433121564156e0fb2040502f2851ec8dcb4373237391b9e8d1a03470347c0d200d4603748355c1b4c06c40358026fd131e8c8602d522d3d094c050a02e528af83312197119748c7f06430a390131e09bf4357235791abe8d1a03470347c0dd20d7e036201b6146cc19891aac8d574356234680d1c0d1f03748361c1b5e0d7f0337233f80cfc054c42ef22e5829a417e8131c0af3442b081a8200220dc107416aa0800891e42ef216a5169e841c04c7a11f00a14093644b3054c848f217850cc48cba5455a190418fe0c8605cb02f6d0db48db7468d0347c0d7c0d86035203758a07424d9281619ba0b9227c002f0a19890cb88cba4320831fc17b686da46dba34681a3e0dae06eb043282ef41ac151288690063f8373c65d41785137ca7f146059508833121ab90d608d1a034801ba41b9e066e464f065c82cf07e68453822fc20b42a19133e04d103d9229ec7b9c18b8685421589bbc357c4df41310089809bf44eb24a5c6af42cecda541c052184a1be0800891e449b22e58113605e0423522cdc109e22fa1c0c870446f3837ac0e6c074a50a70b3a24310a86450381ec94c288532044d8275d1ad4868e069b035781b0e046a44df227a82a6411a908b80652134f05c902ce05e0859d94eb880c1202870f81c589c6424790bbc8baa049b2226c23541001123c85e143312a064137e89be42620a0951a340d8606d70372c3092065c465d22f6d18fe0db646dba1b710d1c0d1f034901aa40d480dd60348819b910348cfe033f010a4109e054c42ef2259c129e24da080085e1433121a301b4e06da040d22f6d10ac0429031d031d85b7c17850d5c86b0468d01a400db40dcf0c248bdb83208262819749cc3137f091e42f0a19894fb48d1a069f01ab81b0c15e7448da12394fe28c0b0302023c81a368d1e43470347c1bbc06a406eb024d912be04b002a621a0014cc19ba4fa61002080085e1469f01ab82bcea7ba048da1239137e8bdb4214820dc0db8881a43490691835721ac11a3406900346035180d4251b20800868c06a3051b10d4286900358026fd137c84c404d3081a82f0a3e280f92128946c321b111a340d1f036d0357c1b9c0bdb53db89be8320832e91b9686e8468d01a480d180d464c1705e146e58579d181619720bbc8bdb4b148dae82f0a9df51a340d3e06e58612417b68db7436e2347c0d249e020bc28fff2837040053cc234680d180d4606b78206928d888b60350227b91a3e09ce069b846a820021a681a7c048e447909e281034946c445b0351d08d4868e04e701ae04f7424791a368d1e43470347c0d7006a4049b2117014ec13e20d48069128d9249b4bfd05e14346035180db4146c45eda1a89309286920dd1040145d9039ed1cfc86f006f38377c0e48073011938416823d131e82f0a95051a34068c06a301b6828d88bdb4350a6e509b5c16780c5c31aa150c8d0b068b82a7c15540556068b0291c4e8c85e2466321c991c9e86f006f383a381c2e0e360803231dc18f60bde04cd8a1e9367230680c6806311391218580c28273843b483c281e7407ca07d989bc939bc5b942f141789198ca70044c306bcc4e148c77031e031ec1eac8a1e428001c65137c86f00267038dc2ccc051c03da226787bb417894e2c85fc04cda1c291c2c86f0037903a381cf4100642f8061a82f12331935e6270a463b831ec17bc05f0050f218690e3486f21cf505e2480323a390de006fe038c81d044a52051245fb0c9b84dfa13790a0009fe026703d580f4090064747a1d250de406f4071701c489c6424790cc486ae46afa1ac11a340d1f034801a301a8c06d803508373c091c88ee136fa51b1170e05c40bbd05e247ef03f7d200c8cba4747218f80de0070a038c814490bf8266e2b2a177a0fa40faa07d906e587dbc10050bc48cc65356a31c818ee0c7b03b483c280f0c0f3a03e503ecc1fd40ff307ab23ff90a0022e0438ca1c690de006f206ef8391c1cbe0416535803f190c245c5a176405a01227232682002100517641006474721d210de00de7037f01c280e320e46072f01d041bcc2605020b294a41094050202e1099ec4cfa0fc743d223e6c1d740ef203f101e401f7e0fbb5307210010bc2898604c5013100a24881a431f01a310d228d1a03490372c0db812a0197505a0130a8afe8200224790bc2a64f1330225ec130c0512431f0326d17d4266a4223022381dae846a43091dd6932f02cec123c8662532da2e1c0b8807d205df276a132b498c04cba8b3b3b4f0b3b4c6f0b264c151683132b23ea81f6414e41f6f0400440d21310106e0f4f03d5066cc7abc1001123c85e1440b0205c08e404960497024bc1dfe0784076fa3c39091c8612069f21a8940948d1a0349026280db406e80b4c0bdb8200298ad08180f2a079781e704c583c9e0800891e422306e5c76bc42d8cc54988d0fa407f003fa03fb940940612129117028a1e098790c240fb70887198a84dfa1ab90d608d1a0348035180d42455210349507197505a04957091e46a3035bc126c8a76022e09ef9025094882d46123a0d4451b2123e8bb2058ba2c69095817460802891f42f1223a811d61af352ee8a1f831c239ed0e7c8e7e473fa1bc00de40de7037a0377c0e020e1f038b038bc0e520e6a073983a380df40dfe070b01c681c9c0732073903a5c0e480730074581c8015fe8afe443325dc85fd899b8200a247d0bc4a4251244013904b9688ea047581270143e850e515282fec163c899b444304588200a247d150c85e2466322ec8082c91f20425010b810b405c2432c8949c4a52252b4507a94980be88bea03248197917fc864e051b032ac130c0aaf4673a19d00cf885c802550251d095c096a02cc218a40a040a474b450d1f1a3d0400448f217850cc4a541468d01a301a8c0d6f03748961c4ae48bd702f60335819ae076803c201fb90f54881a449b251b10898047a029904ac469fc1001123c85e14331217a817ac0c37061d819b019b40764077f81fb11e9e881a449b251b108980532069fa4a5c4ebc95bd1dce078c4ac3040042f0a19894aca84be04bf03ca80f1484f6453b866e848f295014ac2892f23f7040042f0a3ffc4a828d1a034601b680dd2254045470950c17b6936b46af21ac10d1c069006b501b800d42062202472951c23f687610b518fd6848f219890a5804ea0f430400529d05e187ff94208200217850db406e9129b02f6d0ab40ab703de01f48829c24790cc4936b46afa347c0d8806d80944817790b8805d423bd252843248a1f91f0091f84cda3ec862f84fc862d019583064323c33e4279c4eb41a310d228d1a034901ab80db88c920802881e040f893cc0c70873e4379039384910040145432331949e60638473da1cf91cfc8e7f437801bc81bce06f40717839a81d1c071a039901c900e402430057fa20f8107e13a3428721449141ea2a5433d04cad14fc339e150c8bb2068b840191d1c86f0072303979193410054956881e125f840180c708e7b439f239f91cfe86f003790379c0de80e2f073501c681c9c0732073901c900e6007200200a2a190bc48cc645d902b98486005f445ff21924192e05c20673a1605107c083f09d1a1439454a8a0f453f132b82f123a390e9086f006f381c980e620738073d81cd80c6c860902fa2266817fc8b26048fa2c5d163484ac454b040145432926d1a2e1006474721d210de00de7038c839181cbc0de6039b091384920105a08028638473da1cf90de006f206ef839a80e342490057384168200a247d0bc488ea047581439143e8bfb24c504014543228f80aa80aaa054d8292c149c0a4f031c24a101cf6873e473f21bc00de40de706ef81c000e020e0b0386038bc1cd40e86074703a6c0e340e4e0399039c80e8406f8039201cc048a0881e020903c3d1dcc89731228a2ec815cc05c204d9816051214065204330221d1236963a069f2809c3b942ec91934283c4650912e08028bb2042f23818200a247d082ca4365221a1158128ea2a5485705e2466322ec8274693ad433d0339d1936862e02f708c990b240caf1a15040142f1290c00a228bfe041fa42c8200a178913340420110c85f48200a2c5d163c883e057fa2c9d1fb41005123e8a8642f122ec812fe04c2076f0207c104c0bdf11f62155015540a9b052582938149e0638473da1cf91cfc86f003790379c0e000701070581be81bfc071a072701cc80e8406f8039201cc047e808ff04a3a1445454a0b17458f2116108c2232642c9012204b74247d47de895702e80326c288c2ec8163c88aa4705091f51eea1bc01d1c1006031c21cf90de40dfe038d039380a1c88ff44ab0255c9d1c2a190e320e7b03a08287946ec18e208028a8642f12272c0a080a6a11e5225fc09820f2e03cd01e784282277a123e8cc6514908a8847828b8b05c781f500fec7da2080285e2519a88e6515740abb03bc03ed8082020f851b1022ac115e224f11d0a1bc01d1c10060ccd21cf91cfc86f206f3837f81c9c0732037c01c90455c0aff4443a23fd12c42a19176407260398839ec162e999a468b05d18200a247d150c8bb211b0223a811d60786040f0127046c42380455502938149e21224ccd222ac1cfc8de7037c01c900e60088702e1058185432287d0a1c8997026408dd10de00e7b03a0866691a2e0d16193705e2473503a380be890060ccd248400e7c8e7e43790379c1c9c0732037c08a94163c8ae60455a247838ca84fc38d41005150c85e2466328cf433348d17055504a103eba8c72063b831ec1e740fb307f983ff945ce2349438ca8b8d0de008ae2701040151a0a2879132c0416447fa377d0de01bfa0bc48cc6463b831ec50fc10051cf6873e437801bc81bbe0e270b6704168200a2a1908240827040d88c8d15540a4f0ccd239f91bce0724039802ec815ce05c215fd0502278b050227d10a86516e066690c6c8d17054f82ab81a2c2314080323a390de00e46057387e7c57f41789198c8c72063b831ec1e740fb307f983f791ffc8b7a1173812e846048e4f51750379c1c6c287e0802891f45d908bb10e32871a471b21bc00de40de703808382c1c8e0e6604a3a1744162e8ae704630165015fe885b12dd052443b5059412dd0e4f46f3837fc47fc22bc45c60a4a04b9a1da838ca82390de0387e143e8a1e447702619036c247d0bc48cc6473da1cf91cfc8e7f437801bc81bce06f406ef81c041c3e0e2f0394839a81d1c0dfe071381c681c9c0732039201c8045788c77063d8287d11fe88af04ab8b1e8200a2a19200c22a9454f02b9c15fe885a048fa7c803d6a85984457825a84a3c331917640b1a458ba22bd151c2a19155e9f8d05739f8a866322ec80cf417460bc48cc645d9030fc0c400671066f057050e7c86f20713839380e6404f0458ba22bc2e8c1005123e85e2466322d1c44ec85f1061f030fc0c40067103c1057051cf6873e437801bc81bbe070103948389c09e088ae045781059128e8ae704630b2e8200a178942b088ab0457022bc42b42246455d02aec1f6c08271127889991c8c9f510e490aff457f2895d0de00e8e0803066690e7c8e7e43790379c0e340e4e037c22548264051286f701c640e4c0887458ba132016ae05ac0a250a8645550293833348e7e46f381be00e48088715ff0401448fa2a1943e88a3e02aa02aa815360a4b05270293c333484ba073da1cf91cfc86f003790379c1bbe07010705839a81ce60e8e073903a5c0df007240cde07d2c4442878607ff21059128e8b7f4415040142f12331919ce85f4510c21048110e0ae615ff0401448fa1059128e84014663218b00ae80aff442d82168085c096e4341060c8200a31c81e140fb307f503dd91ffc8ae704850194810ee0aff448da216c10b40d3e44b723468174c06d106d3816885b742a190bc48cc650ce231c818ee063c063d81e181e740fb307f9817c0097421b4468b82a7c155c0ffe45bb829284374063650ea21bc00e320a1f450f223b8130c0502043ba06d8200a247d1bbe070107058105940fa89474713a1c511c568ae703790379c1bd60e47071b01ca03fea8aff450fa216c10b405ac04b72165058bc39ed0e7c86f003790377c1c4e81f60802999a473da1cf91cfc86f003790379c0a040a47043b8377c0e340724074581059143e8a1e432f07fd511dc098607ff22dc9036c1005123e8cc650b4239ed0e7c8e7f437801bc80de80ddf038081c301c3e07290735039cc1d1c0e27038d03a5c0e1207200803066f019cea17e020b2251d401a7dce0802891f42f122ec811d408eb0209024ec0a1c89970264017d10c5804bc054323319155e93aa0683029f809b00ae60c19199a431b240191d1c874843a4a1bc01bce06f4071301cd80e247c820be8860915fd07d403fb1f6e848fa2a19198ca14c45c583bf80fa807f60cc8a66611a2e0aaa404b0401448fa83e0420a88ea047581e18103c04121091084ed1c4c8e27437801bc81d1c073e3e9b04f144cb884c90de00719073d8287d0c6c864c3e7f05e2470f839a81d1c1fa002fa240180c6c9992490801cf90de40ae6038d02bf916ae287e150c85e242aa02aa8149c199a473da1cf91cfc8740437801bc81bce0deb070f839a81c4e06f80392037ec09e084f144e52265c0be88ae6057fa221d08c4237a08028a865069883c51554199a473da1cf90de006f206ef8389c2db6105a080285e2455d83ed8389e93ad49aa87268200a839809e28996020b2377d1bcc86f006f3839ec0e227fba080285e24663238991c4e8714437801bc81bce0ddf074701cf81c6c04164ccd223f8132c1006463b85128200a209c416420be0fae866690e7c921d0543239ed0de00ddf03808387c0e520e6a074703a6c200c1ff2454f2009854322aa81536199a4ad3039ed0e7c86f003790387c1cd40e2740290a8642f12331918ee0c7b104da2aa81536199a473da1cf91cfc86f003790379c1c3e0716071381c9009e08ae704e524eac57fc8224411686f0070f88238143e9fee4713a38ad0de40deb072381ca103fc38d93fdc8de70e29071910408a1f839f239f90de40de7038d039380e48207f143f0e46039307fd50b582c7a080288ae020b281b11c3e86f0038c83918143e8a1e4573823b8130c0aff4433014084094123a4088205c0281021dc15ce13b4057fa27281c8e89de4379026180e34204a050fa23b82474100510cc085b021701408276809ca04ef226184094048e448da23b812140a1f47bb21c6526fc28ee1a7c86a1468d01a400db406b027d10401473da1cf91cfc86f003790379c0e180716071b81c680e480ae7050fa287915fe88ee02640276810cc085b0af90528c091c8f7643da234f90ca4090a053982678fd0c2a193edc1fed455702a78333495a6073da1cf90de006f203808387c0e520e6a07138804c3f407c0e0802891f4457022bc082c8947425a025a83e400ae70b310401448fa1789198c84f04278a6649139485ce05cf0339d128e8c5f05d7812d00b309e7a0573817d10998105a08029275442f0afe8663266493be205ce19cf1c3609e11f9f0feaa2b3c3eba04014663266692b4c0e7b439f239f90de006f206f383a381d2e07240cde049d515fc8ce7442f077c5115c105a08028a86452507d7433348e7b439f239f91cfe86f003790379c0de80701070f838bc1d1c0dfe07050389c0e340732074b81c900e400aaf453907ed53f009f8d42b4820fc2c0c247d3f6009474fca223ecfc9c2a190a7c0a7f03dc227280f6089de44c3027fc10ee099e026e21ab90ca4090a068d12b28fce85e28fb987d74fccc13c109e289ca44cb901985d9066691cfc8de7039805c28457895b8663223fd115e04f14ef88286c983c7ddc11fe7e02107e23fe0802891f49d1a22b8115e041644a3a7c80118c04b60b31091f45432331917641f7704a3a17450a7c067a26e50cc64457817403be2339e123e8a86466327d743c26666a123e8cc645c582e3c1fae8acf058ba1c991c9c8728437801bc81bd60e1f073501cf81c567d4a200c8e8e43a421d250de00de7037a038981cf60736038907c8031b41bc01bce0e8e073f04018ccd440246dbc265c19342ffa150c9eea451f0155015540a9b02a8058ac391c1ee13e7705e24663218b818b44ec20bc29efd0f9083e6c1efc0eba03ef03bc80fc4079007df81f380f2207e007e303ef81f768ef307dd212e810ee05020f5ea1005123e9f1d198d1dd8391b05e2462d0317cf26c16640c7095a6073da1cf90de006f203808382c1c3e072907470389c1d2e19bc0673a18b83e0688ae045781059128e8baf0463025b908601662080284f04278a7ad5139489962d990401448fa222c0892044a03a901d500eb2075c076301da81d7684f04713a1bc80c24073e0e4ba166431c46d1c39281ee10f6e2222c0ea4075907630722075dc14a40eb0077403e2072207bfc2a193b261d980f15878c0391a8c4f053502a1936c01e2644b782a782c5605e14f3883e6c1efc0eba03ef03bc80fc4079007df83f181f7c0fbb42920140810ee1ea10a1e07ad90c20060e05eda1b692d0236de236859ca080285e24635a39ed0e7c86f003790377c1c3e071607350389c09e084f144e52265c132c09fb42fa226b820b41789198c8599031c256981cf6873e473fa1bc00de406f4070f81c580e520e6a074703a6c1c4e0e4e073903a5c0e1219bc0673a18b83ce88401448fa2ec83cf404bc4255012a4163c84f04278a1090139496da082d091f42f1212d012d40598460b0d0a82fa2265c19344bb216761e6d0f2721490ee9c1001123c85e2440b0205c08e40496077d83bfc0f080f0a0292014080c24087a0ee3238991c4e8e2a4cd9a1bc00de406f405f5039a81d1c073e074d017d118d6862c3ba51d993c9509ca02fa2265c4ef41001123c85e14331214900a040612043d071e5382e8b8703e9017811b5e86d846d921a381a3e069006c7036580d380af6446da17e8106c2b3a08e20751077501df839103bce1d6e0eee07bd03e9c39101f3a16ec091f4543233193bb00f7e075d01f781de40fc607df03eed0a480502025d021dc3c068599031c239ed0e7c8e7f437801bc80de80701074703a5c0e4019bc0557a339d0a821df1445789478a1e0236d112c1df10efa223b8091c8d3e4350234681a3e0d46036c063e022b82eea198c9dd90ef60ce789d5073450de407100713965282f12193033789ce2474b23a5d1d348997037801bc80de80e1f073501cf81c5405f44635a13c118b6272a349a3a3a3b9e692e1d1c339e1a6e8d1f06e70cba82811dcb866323c283b723bde0e7c86f2071382cecedc424790cc4849a049301998e20c1001123c881604038124437fa1b9744dfa11451abc868e0d2d094742a0866f0673c292809741d99048f219890c241da40ed38718d170e0f2a03e9014080bc0887a0b87a4c2c6d741e300a04087a27bd0400448f2205808e408e60403824690a04087a0350a6ff4dcac21e8a6fc3a9c1db60f1b03cb072203c8c1005150c85e24ec2875f512fe04c107932313c115605a10535018e131a013ba080285e242ae02aec1f3e8c4f0455816849d6c2a193a64896f02a906d8014941d68462781fa41f960ef60b2e21c051c0c870443780379c1bd60e7b039b01d28899c10053aa0881e020903bd9115605a1031c239ed0e7c8e7e43a021bc00de40de706f58387c1c4e06f806fd813c1111409ca4231046e8ea001d781f94077a03c901fa01f960fba47cf01f0027a0165c430906f1d0e02859933f7091f4663222ac0b420638473da1cf90de006f20380839382cb88b8b05c78b1b854327469189e08ab02d0818e11cf6873e473fa1d010de006f2037a037ac1c3e0e270390037ec11bc8a6a054326d8009e09ced155f091f454321d781f94077a03c901fa00fd20fcb07e703bd81f748f9e03e00149014d405be03090732c12e61bc742cc818e11cf6873e473fa1d010de006f2037a037ac0e020e1f072581ca41c4e072006fd82c18155e9cec04a3a115009e088de44f989ca8200a247d08c204b6046f2237d0b2c88a6042f1651843b081a828922a190e32871a471b21bc00de40de7070f838f80e7c07140557a31ad13bc84fa1395053e128f0a864663238f80e7c0aaf46838c6b86632312c189c1ca00673a73092b4c8599392f108b0d6109730200a72d1132c09db020b26f1d0b32062e0230031bd11bc874046f58dfb8e4ba17890b32062e0637a39ed0e7c8740437801bc81bd60701070f8392c0e520e6a0713837ec160c1c850be905e2474721d210de00de7073d81cd80be89c9604b99bc782cc83168637c2a19154c0d16034486d8038f08c4f03af03f280ef40fba43e0014900b7c061238f31c81046f213b908c4272a0802891f422a02298128e8416423082ba8597412e8e31c6f6438da852903ac01dd00f880f7f42df018480a48097338c704ba0e3001d781f94077a07dd21f000a4805be0309014081676087a37dd0cc64e2801f380f220fc607df03bcc19ce8e8e43a4a1bc00de80e26073d81c48295870e60b7c712e080285e242ae02aec58d424790cc485240309070d5093409260333014081676128946c3a362d0d1c069206d5836cc17361782386e898637af09de49da09ca8200217850a040b3b043d07034382e897b04c30709437dc876203b482018200c9af437fb091e433122e1c1fd4100842f023a391b6486f00348038980d3804f1444b08db8200224790cc49b9744dfa11181abe9bee468f82e1c851c1001102c0471076d83bb81df60f0a0403840191d1c86f0071306ff4372e9bcf044b04f182f0a261809e28896046da34d91a6e868e068f8355c1b2c0dce04c7a2bd917e432ea080085e14887015e915ec855a0df1a25ec107405fa0bbc17c9820021785372e89bf4dd7220d81abc8bcb0347036385674247d09426bf2379e852903ac01dd01e340f7b03e206ec47bfc6e910ed20f0a079d01f281f660fea0dd88fc682f0a198910f616830b72234fd0d4086a1435121a381a3e06900349037180db00d9703740178115ec8cba467582fc8645c18480a4804ba028102cec10f409bf48870357d0af48af6468f834dcbe4c1789132c09970dbca1bc00e4c0e7b0dc6840190e908de7039b06e402fa42cecdc9c2ceca72426fd0d201ac210f406120281137982cf0316831b422bc9ccc247d198c8b8605c582e3c0ec40efb07c383ef90a480612025d02cec0a04087a09bca4438112c0af642af058e8200a377c1d1c041648032402010940762077d83cac1f0e0fa607df214900c240400425d02cec0a04087a09bca53ac221c081a441b0af682f1233190c3c0c3e031003f390fc085240309016780c6c873e43790389c13bc84f044c30225809740b3b0281021e89bcc44380af497c915ed0a8642f12331935181ab5455306cb10c3c0620076501e001f160fab03f881f810b7c04c804ef2389d0de40e1b039f013892b82886602cc812e8ccdc6af1189e1b240d90a16f81f8c0f7f07df1b1d83df01f501f6c6c7636360fd707c303f7809901ad8200d0401448fa331935fe852e052f01d681dd60f970264027791c4c8e27438a21bc00de40de706ef839a81bde0e1b071b0486909c0850e4ad4010b811fc111235f804c80d799ae98200a247d0892044a025103b5809e0900648438e268200a247d11d408eb025001e18200c850e474721bc038cc10050bc48cc64d6b231dc18f60a1e438d238d9334806f206f3837bc1c360714027026a3c27143a390de06af6357a86f007470401920100762077d83e1c1f4c0fbe44b98671433e404e2470da1c39337486f206f38389c1cfc04f1431b222b818b6674e352a10060ebc0fca03bd03ee91f3c07c002df19bb82f123319355c861e062782dd835061f92354e0b760d5406a0c0fc88f86353f1a830fa30a8642f123319187c06200635a29a80990688e34220b760264069840f8407d007eb03bdc1d7e19f91f770dee070d0389809c084e24b37813c5085c08ae0889040145432178912fe04c0026083c9909c08c4f3451091f4663269d514b40a5e03ad03bac0f7c0f9703e0a1320189e09de4d201a268200a2a1934a41a55462786985082008270535013203496873e473f21bc81bce0e27037c01c382cde044409c50401448fa2a190bc49a534475023ac127c04a0053501320348068861f3e0ef60d251a5083f4a313cd08c6924099019f1349106f0073d8167831c46901189e075e07e501de81f748f9e03e019bb838889ca894d8e7b8200a247d150c8cc6453501320345a86f203880389c09e289de42248297813948c5b026a031ad242a13820bc48e1b039f013810c1431ae14d41a221c3719e00ce9a1bc071341cf9243a277a0a1c8719438d238d90de006f206f38387c1cd40e8e039f01c500e9805f444ef24e744e542a190bc48cc6463b831ec1dac0a6a0264028790e32871a471b21bc00de40de7070f8386c0e7c07140270227792708272a0de00e7b0c7109730ce2818e11cfc99f206f381c3827142198cce41005123e8a8645350678033b884490208813c51c4e86f206f78386c0e7c04e2431c2168422241789115c08fe0ce184f18200a674d0de00dee070d0389809c084e24b37984a8200a17891bbe0e6a020b217d115ae0c9a05ff239c90de40e1b0270210b8271416640878666e1c4c871443780379c1cd40e360ac885f482e7129a84b9999d870d2386d0de006f2070f8389c1394277a0bc2848e469f21a850d448d1a034801a480db40d97037402f6d1836057a4605065c838ca1c690de006f206ef8386c2b50138a08780b3b0b3f198a86278168031c42a191e9c8fd747f7a3f2d1a2e05a005678313c9a8417850cc48c37061d0b0e844b8936820022479308498bf02bc264e50804194f0cbba34dd0d388d1f034801a801b640bbf45b382ea82c9c12320800891e4cb622a3c11b488db420c8225c126c895e0259134c8b34a34681a5e1965046b2655532b851320800891e420c8225c091c893643502347c0db04d2632aa86a0468f81b6031f08bbf44ff9950848f21239123688ef04af09368c80891e8200224791a8c8d47468d01a380d340d3e06d701a60177e993c4547827fc091c891b420c812c03200235a080088db420c97e98c76064543268456e123c894a08a30400448f2291c321e943c0b41859a509e418fc468d03cbc0f38080e069781ba431fc191c046b2253808a286964347034fc1b5e5732123c9905424801298117c848e489c967086a3234681a7c0dae05dfa291cc7fc2479148e143c0b41863f10f1489ff046d2236d129c091e4c4b024d909642efe09640590117d0b67123712000c4b0bbf82002206931ec842824070d37036c1106820022479319c881a469fa10a00d1c08d6434b02538228c6114123c98cb469f21a811a340d1f06a301b600bc08bbf42e6102d8543263650de00e26073d813c5154c31ae123e8a86438083a38128e90060537031ad09e2921d0e7d0428103504004b4185b1048dc1001148e1683048da10a810348f2f03ce054691b5c8d1a06a3115482f0a2fb8308a18a042b0062580800891e42f022efd161405cc046da2359151e09ff025905a0c126c8d4646a3a34680d1c0d3e034c0246d109c081a445f23cbc0f384b2230ba18904280862580bc08bbf4881a35191a340a4730f50dae436c234681a3e0d46035011548523810012d06187a468d0351830e8081a479781e7030f88d3f435021a381a3e0d8e036c02b390bc09844177f048e4b93891b869f01b181b5c048e4567216982f041001123c986b02472246d0902084e049b2252846b424791a7e86a043470347c0d2c0d8e036c02b390bc08b96049b2114408b4235a0800891e420101070106c08db446b22a3c13fe048e469f21a811a340d1f069781b60177e84b2058f88be8217044482f0a198918e6063a196f0a4728790b9602e515958200224790af48af64bde060842ffc85610563060950d348d36469ba1a7128788d1a03470347c0d2005220346034ec0d400db2040d217810854048c425308fa8be4a2a3c0a0216832d7d0400455f01580302417c9454785a0c2dc8881a4350210a01a3e08d6436c02c282f0410010d348d36469ba1a7128788d1a03470347c0d2005220346034ec0d400db2040d21781085405cc047d048c820025f1c2fd0869a469ba1a7128788d1a068f81a40151e068c0350036c8177e97eb040d25df0085412320800841c05b3848c820025f25151e050104ff85a0c2cf496e4468d034fd0d408d2f03470347c0d2c0d8e036c01781177e96c30be7a1008106c08d645d508be820022069159c842805cb0114446b4100129d65efa08008d464352234681a3e069a0b3d23478151e08da4b8188db8200217850cc4897b025f025f81e5e079c020202038179605e80b9e85d15151e05440545829280a4005220bab05e6d1a8c8d4b468d01a480d8c0dae037602b390bc085ca09a8866e848f219891ffe1775424505df11b5c8daf46d9234680d1c069006d381b900d2c0d6a06c701b800d381605446d2236d11e40b4b0228a24d909d484b203112331c0ca82dba0bc08bbf42d30440d159c8d3643470d8e824625dc816ce2efe123c866247ff836b91b5e8db2468d01a380d200d2f06b781b841b1c0da606e301a70159c88da44af024d9172c0adb05b3022f90b5284f643222331c62b42479157c151a46d7236bd1b648d1a034701a401a8c0d3b034e0236911b6844e049b223e89aa450f0091c891b4b97248600a02167a49be111a848f234f91a7e86a0468d01a381a3e0d4606c701b600bc08bbf4a8d02b39172c40b6091c891b4b8da2c1c2cf48d1a06a305c910d1c0daf2ccf091e434b03638159c88f2049b2114412bc235a0c902ffa0f24951a46d7234681a8c59ca1676170f4346234791a340d1f035211e0820025c090d4086a1468f81a401a6e0d97046d2236d0af48af6421416bf82472246d23ca8d37468f83658b71c2afc57b439ed0e7c8e7e437801bc81bce0e2f038d03a2c143e865e432b0a0f82530936848fa2a19198c8a9a053f81500128e8ce745cf10868b6c05f48b70815e92d902bda0d928d96468d0347c1a8c06d82ccf099609e308c704d709fb873521cd90de00de7073d81d20200c31ba150c8e370525851e84cb022b8278c231c20b4206911de0906126d040042472246d0838042a1035040042c802b7811ac883610350400448f22b18157e081a4215010a0123688d6469fa1a810d1c0d1f034b01b6008a2894e0bc10401448fa22b8115e041644a3a231c12d40598421889fb823d081a848fa2a19198c8aaf49d5029fc19ce894742e80191833e417851974865c4605830282bfe8c862c4f06f0038c85128543217891cf6873e437801bc81c5e0e6a038d017d1132e0c9a2797068c468f234681a3e06a42cd30d9648a58347c0db02efe1a7c06c60364836b8091c8af642f021698b02c476822a8934a177f08ab062784f1848fa2a190e02138b2ccd0d3e06d7057302f0410051bbe0e1f038b0105909c84c4a0de00e1f038b013904fd4247d150c897604bb89478380a381d0de006f4071301c48139413c20802841648af088a84778936820021670a7f42a191bee8dfa437801bd01d1c07202c55054c44a5848e82f1218690be893570e7908ef0483881a868d034f824742cfc08c40c5f0637252604fdc1400130e4dae0d5c86b0468d01a400d180d460350960784e509df82df14ac88030aaf868d06da85cd85de8b0fa1ba10d2406a2020022479091c84722c1d05e143312197119748c0b0605032780c80066e4374a34680d5c06c603648137915e6898b159d0dcb4374234680d24068c06a301a88091c93ee12370400420e0ace859b015b82bd41ac50d241b3208008d3f4350a1a380d200d5703580365c137c84de4579a14001074263e08028a86451d228ed14f6042e13650a864535811f828943319200c4d2208008d3e06ab01ab8091c89be426f220dcae6c10010dd28dd64376234681a3e0692069f035580d5c0d1e06a581239123689be426f220dc27dc0500131f113e177f0dcb4ace0dce832e232e9193c0c7f0cdd071a143d06f007470401881641789198c861e061f063686cb25439216c0d1f052301b600bc08bbf45cb819890d9286ca46cba34680d1c06900374837181b9e066e4645959d8200a11009704377d1bcc8dea43780379c1bd60e7b03a4039bc80ac19f865b434681a3e06d802f022efd0b980b97048f219891a8c06e921510c9a0a25091e446da2369089c04b2126d0400448f217850cc48fff0aaa054fd08180eda0407017a02a34952e06d7236bd0db08db2468d01a381a3e06900697835180da20da7037081ba41bb606a0034e055201494048e448da4469120c054604ff824d90b98044e0479023590b4408be456d815e10af48b6b464f819680cdc8c57067921610860c10010bc284080204810282a5c15350a7d02f6d29f08c1b055f0af6848f22e9c1754093642270236d11ac89ff117d0cf20cdd040042f0a5491102e152e0a7d054d417b68c1b056f857a833121b691b6e8d1a068f836b81bac549e0cc486c946cb234681a3e06e9036c01781177e8b97209f14cb0a8c210010bc2855902ad015e11b2c8d1f036c0178121ea2efe0bc2950545478538017b68c1b0a87015e915ec85602a1b14ba0cc5040042f0a15c41814081a432e21a311a34372e080085e14a758443829f40bdb460d815e915ec857102b0081a855f8307c57b4178517b68c1b056f819440af486c946cb234681a3e12fa436c02e5c2f041a311a3c8d1a068f81a681b5c06a4220f040042f0a15640ab44376157e52fa0800891e420401118111c0806024903b5d11ac8a4a069b234dd0d1c0d1f069d81a809de41789198c8bfa06798c9b848f219890db48db7468d0347c1b5c06a406eb01781177e85cc05cb90a883312343c183e0af64364a36591b2e8d1a068f81a400dd206d806e781781177e865c45cb90ca85bf02dfc7e3c4d5c2fa44db840d43ffc0d5c0dba026e226f9098c309a274210060bc286e946eb234681a3e06ae06db82f6d0c22501e16743f2a26fe39ee1a1e0a9603e601ff81fec4d4e0800943c046da22681034868c468f234681a3e06a4236d05e2474721d210de00de7073d81cd8203231be1bcc931f200d0a8a054702a5823f693190374a1bb11a340692069f0352ca36436b90db08d1a068f81a301a8c06a0020022479091c891b4479011e89f5451550d0c0d0e054502a380a9211fb4374a1bb11a340692034d034f81a9608db49e1011389fdc17811b5c944b494a2346808b44d1a190c263e17f417d22298123a26621a82123c8dae46d9236cd1a3406900349035180d380d8b046da1138126c8a472513140a0bc3069c499b81a4098dc1001123c86da46dba1b711a340d1f034901a680d480691046d224d908b4206a080285e2459f02bf910bc1161441f82b98168c05f445fd0b5f8357036e826d60c26137f0429137d0bdb461321b691a3436ea0a62047802a62245d142e8514141d0d3f43470d77829804ea849b219b90a68053c0a9913ce0acd05fa137f137c0d5d04c6137f04c609ffa1371144e283a150c852808f311f282f0a13180a1885f6137f0400448f219890cdc93190374a1bb110348d1a034901a681a96138111b50400448f223cc08f0081a4240893682f0a4dec4dfc1001123c881a447d210a41296094a04eb93c0877381ef025128d864362236291a340d1f034801a300d40069c02472479448dc2dfc3f542dfc76bc17e817dc26fe1b9c32de0a22851245258a0f8378039a81d1c443e080085e1425f13b782002201c8aa41785137c84dc45f7898f847d048e841f8416865705f4846d222dc9b3c10010bc2897b09b90c5f02cf0636871721bc8747c339d0be892e10e91134f163506f01bbf0c5f26c10a86462f0150018d68aaf473fa1bd03904167858f429bc673c10b810b427da0c4c4c820a7424da198c8c4a0635a317894042e784adc1bc01cd448420bc48cc6430f030f81fb48fce493aa16800e4892c50c6d04e413ef0a7f128f0e464378039a81d1c1006242112960e7d0c6b44f909de86270ce7822d093686ef84168378071683780e37849b234686a344dac9bb44c2c9b9c236d261226fe261026fa0c202f6e16fe3cfa16fe3ede24a61002141e287e08008434026e2213c46d434680db42f6e0bc289bf460304dc86eb11fb82002247911b688da444d01138117440320802885a021709fb8543233190c5c0ce742e7029bc94d41bc073542b9c8514421c8034257824641524225847ee0ba82efe163c8638472721bc839f42efd0918927c0db10baa177f0ce743170c6e820021a300dd2081a48fd822680bc0927111b710870e8908db446d22268961434680dd247ee18be4aba0d38924c0348036c85dfc259d0a7819ba21101782206a35be0bc48cc6432403238807c247d150c84aa04ad0aaf8663219850cc0907a464701a040e6c8ce746f38748820f2123925a6349a1b6417821a8c24da0d188d1e468d0347c1b0c0dd625c50c4f13bd040144fd2217c4fbc2838286415311a34361a10348d1a0d190cab19cf0d37468f8d5f833e0ce78374a49bd1a34089a034d04b0846d43a390e9086f006f381d100e6c4ad60bc286d1036d0168817b68adf20a7066e48488dae873521bc00e884b7e168c2d7e133c0a7325d70ad717fd053004c3813710d5c8d5f468d0347c0dd206c408fd854c86f38736821f04168325066182002131009d886b646b721a400d240d4f06cf812a1083816260d1c34fe0800886b0439881a84cf029cc517421dc1236914c11b5081a44cf89eb85dfa1758962418409504379c73f4178122202efe0800891e422e022d81034868c468f234681a3e069a03520236d089c24da0bc486604956866186bd051a834703538254441e8637c2cf8637c19200cac17d219f4339e090c259e1cf68e7e43780379c1d1c0e8b210306f40e8d0e8a4379071a83070bdb848f219890a640a6621df06f01d37064c0cf905320a990d3643470d6a837903a5c33e410011b5c8db2468d01a400d18069c023622369113404341035091e4331214a814ac15320988159a16fe0b7b1fbf0b7f059d07ea8673a32580b9c19f2173e19f21a3e1a82130c13720988206a0a64089b13af0b3e093285e282d011fc8331219e019dc13b20d3886901b6504004374a37591a340d1f034d0347808d888db445b125282c0a16010ad40ae60be90e46472521bc00de80e8e03a310818200235190d488d1a068f81a681a3c08da421a010e040d440a03a3410050882087e082d06c40a99069a469ba34681a3e0d460350113e848f219890ba810f5091f234681a8c06e9226b091e4331234f81b540dcb048da12390b6804a608628cb7848f219890b940b960913024d9243e8d46433f034681a7c0dcb024722d3865bc24790cc484b005d70246d0cdc90911a7d091e4909066283790e2782cb21bc0394c431123f0138a113c050111b7044e11b712051cfd0a6719e50569082d05ca05cb10ef872321c910de00de70747039f89014160521920ad6082d0d1a1a7d048410350de70e1d055e169f050111b5063848188c6f828091038543225dc115411c2159e16060cc486860687066e8200a1789099404c902fa226a820b410050884087f082d091f45432331917640a5a052d824e8093c04bc155f05c0220b0400446da23690832084e1035069a069f112582f0a19890bcc0bce0cdd040042f0a291c0a0411b408db234680d1811c5435021a851a3e0690069b81ac011b488db44df226fd109e041a23450400448f21785091c891b48aa212c01a6e8936468f823bc1abe09be425f010a440d41a681a7c4552080085e146a321a911a340d1f034d034f80d5c0d1e046d2236d091c891b44df226fd10ae083b025f081a82002178517b40eb603bb03ea81f64080a04b9844c88c6c1b251b2e8d1a0348035180d4244fa080290184220821f880144610177e8dae436c236c91a340d1f0348035188ab445711a8c86a446a5a34681a3e0692069581a681a740d3e06bb036b80d7406ec02f022479148e050202472246d11b684a6087a8175008a286624337219e019d605ca0485023e9141c09870a190401420b2221d1bbe86f01bdd115002f021b611b648d1f034801a800d380a4702472246d0a04446a148e0502089f2440d21041a820d928d9646cba34681a3e069006a3034dc0db006a102f0244f9151e440e123c848e448da1298096024da123c866242eb02eac126c8b9a0cdd0b3f205906624343034380a920a96033721ba50dd88d1a034901a681a7c0d4b02472446848dc377d1bcc8dea43780379c1bd60e7b03a4039bc8164247911b488db44af0252849b430ac184e17d208b8089b126d0b460b5d0bab21e70b3e205906c946cb234681a3e0d46069b81b600bc09103177f0dea48069100848f2236921f4236e1bbe8de643780379c0e880748210304b204a70936868d0369c2db419485b7c2ea80ba8091e433121730172e093643372352d0d241bb208a4251e123c866246d7236bd1a34068e06a301ba41b3c0936433722e68585c2cf87cdc21e80af086c946cb2365d1a340d1f034801ba40db00dcf02f022efd0cc485240848218480cb88ceb033f066e82f1216010b02857421070ceb17370a86450504e183780e7b85d3842dd20542efe1cf68e7e43780379c1cd40e8e0745907485d38591848f219890d928d96468d0347c1a8c06e9036c042980bc08bbf45cb01728126c8bae0cdd091e425c025c849b41b602f0410050b400c6a473da39f90de00de706ef81c90082c85690b0305c902f022c2d206c36be0d92866e468d06e982920184815de8cba46cba1a406e7c1b290d1c369a1a3e1b620de03a3a191c19f219ce86460be9056a0be90d1f1a6f05e24663219850cc08c8e03240416c673c17890cc286604324106382a6229d849b441a8663433191cf68e7e43780379c1cd40e8e07459062862505f483302419c0d02339e0bc486614330219180c1017d20cc2905f06798ce782f1219850cc08bfa065505f48380a38190de00de7073d81cd8204e18e20cc48da7037482dad0ba819ba0be8856815ff091f4543233190c5c0c5f0673a18980c708e7b473fa1bc00de80701071d81c80128e8542029c0aaf8347036982d441728337434686d741a386cf4346834d4236d1b3c868e1a6d05e24663231280c4c403e175424da0c70902718df0dae468d06d0837a0e4a862d01789198c85f44312018b8673c18b80c4c339e0a60098709d905e2431c231bd18960c5b0be905e2430b018502fa41789198c86384637a312c189c05f443160ce786f58e6f840d224d91a3c8d1f0d490b8603f882a19198c8689068b0ce7820b239bd1bd637aa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19524 23619 == neg 8 ||| neg 12 ||| neg 20 ||| neg 32 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 20 ||| neg 32 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19524 23619 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b20 b32 b43 b48 b76 b90 b103 b107
