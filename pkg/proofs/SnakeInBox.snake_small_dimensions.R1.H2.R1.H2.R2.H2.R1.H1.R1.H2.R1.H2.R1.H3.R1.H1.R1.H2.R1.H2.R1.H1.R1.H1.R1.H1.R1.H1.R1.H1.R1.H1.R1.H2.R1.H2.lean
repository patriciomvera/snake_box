import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 738254851) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (leaf 20341837570051))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 78624276406403)))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 79791760605869319544422404)) (.fork (leaf 110511187370119) (leaf 110511187370117))) (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 24740957921293)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (leaf 1171471))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 43433863553039) (leaf 96217938911367)))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 1220629) (leaf 46730922074117)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668))) (.fork (.fork (leaf 1237015) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (.fork (leaf 119307280507017) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 6107144219) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (.fork (leaf 10671579283) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (.fork (leaf 1302559) (leaf 34636696870927)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (leaf 35736342749201))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (leaf 123708011454623)))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (leaf 1335331))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 88859811120685952352403462) (leaf 127005338427527))) (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 57727112241189) (leaf 57727112224777))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898317)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 95119232770189) (leaf 103915460059277)) (.fork (leaf 103915460010125) (leaf 129363770408741611182047396)))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131404458746027)) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416572945))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 132504104607919)) (.fork (leaf 132504104607917) (leaf 92487031319405306755432466))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 64325524299813) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995749) (leaf 134702859460787))) (.fork (.fork (leaf 134702322458773) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (.fork (leaf 8657575997) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 55531042021381))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 137221566956385805480247430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 128106595147973) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 128107668906181)) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274)) (.fork (leaf 121509793849541) (.fork (leaf 130306960629963) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 130306960629957) (leaf 121509793800333)) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 132506252353737)) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 135804250415303)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 123709622509769) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (.fork (leaf 1810525) (leaf 105181121531399715726917660)) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))) (.fork (.fork (leaf 123710025179297) (leaf 123709890961569)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (leaf 6913040483))) (.fork (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 57731273482279) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (leaf 66527500754985)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240)) (.fork (leaf 147498100659037338227769512) (leaf 1925227))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 1957999)) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773255855) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363561) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 132507057856689) (leaf 149916247450678124873580752)) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)))) (.fork (.fork (.fork (leaf 2039929) (leaf 70926621139049)) (.fork (leaf 70926621122665) (leaf 70926621024345))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905775554745)) (.fork (leaf 136905775456473) (leaf 136905641107641))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 8523833435) (leaf 8255332411))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607285))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (leaf 140204578824415))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4227341)) (.fork (leaf 4227345) (leaf 4292881))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4227365) (leaf 4210983)))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (leaf 4276531))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4276563))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (leaf 4211031))) (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4227433))) (.fork (.fork (leaf 4227437) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (leaf 4227453)))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4424073) (leaf 4456841))) (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4538761) (leaf 4440461)))) (.fork (.fork (.fork (leaf 4407695) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4473237))) (.fork (.fork (leaf 4407703) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (leaf 4473253))) (.fork (.fork (leaf 4407719) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (leaf 4407731))) (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (.fork (leaf 4407735) (leaf 4473271)) (.fork (leaf 4407743) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4473287) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (leaf 4407759))) (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (leaf 4407775))) (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4424169) (leaf 4473321))) (.fork (.fork (leaf 4555241) (leaf 4456943)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (leaf 4473333))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (leaf 4456959))) (.fork (.fork (leaf 4522495) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11678081070))) (.fork (.fork (leaf 12080734260) (leaf 483339)) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (.fork (leaf 1532043) (leaf 1597451)) (.fork (leaf 1138755) (leaf 1597579))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14228217940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (leaf 1138779))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 1925131)))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16644137080) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11275624488) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825761358) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (leaf 1335403))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 1990691)))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 95668786282536) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 13087653934)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 11677687854) (leaf 123156980039726)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 16308879406))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (.fork (leaf 12080341044) (leaf 123157382692916)) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 16308928564)) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 16308944950)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 14227767355)) (.fork (leaf 14228611156) (leaf 14362828886))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 1925179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13826023502)) (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 13422518344)) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (leaf 13422714952)))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))))) (.fork (.fork (.fork (.fork (leaf 131955086458956) (leaf 13691150412)) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (.fork (leaf 13825171534) (leaf 123159127523406)) (.fork (leaf 15772270670) (.fork (leaf 16309141582) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (.fork (leaf 131955623329876) (leaf 16309190740)) (.fork (leaf 14362042454) (.fork (leaf 123159664394326) (leaf 15772336214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 16309207126)) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (leaf 1990747))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))))) (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (.fork (leaf 136355548954736) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x327186e6889c616523c7184768b1c6776234718756891c6136e3871876e8a1c619b20d7c9838c2ffc40e329b11fd8cf7445f6334b11bd8caf444f630ad90fbb4eec610022bb185668cec62f5a23b186948f6c61b9a2db186808d6c615da25b186768e6c61222085894d8c35c463630ca310d8c3be47d630db71758caf446d630b0b1358c3c2c75630c531558c394c65630d731158c7dcc79631fd91658c5da4157134b18400892c6159a38b185ff8a2c63ffe30b19268882c67ba23f3195e88bcc63eee373185db89cc610ee3b31873b8acc612ee33318fdb88cc674a23d31857a8b4c61296353186a5894c6169639319b808a4c66a0231318629884c61ca63e3186a98b8c61afa363184be898c61ae63a3184398a8c612a63231876e888c6187a3c3187568b0c611da3431845e890c61e7a383186e68a0c6136e3031863b880c62f5a3fd185888bf46187237d1842c89f462ea23bd186348340257a30acd19e8c3c7447a3089d06e64f74610022dd186b88d746194625d18fff8e746161629d184458c74618a621d186a98fb4615e62ed186058db46169626d19d288eb4617ea2ad18ffa8cb461cee22d1845a8f346156a2cd1844e8d3461a8209649268c2b3471a30ebf1468c23dc61a33a511068c3c747ea3089d17a8cc58416953751858589d4619163b5186298ad4616a6335186b988d4612e63d5184ec87f625aa30c011aa8c2dc44aa30cab1ca8c2eac52a30e5b18a8c34ec42a309711f28c26545ca30ccd1b28c5f044ca3088907684e9461e8a2a519bb08328a64a30ecb05034894619a20c089e28c34d458a3093505f74d1461c6a0e1e9228cd40470a321911428cdc0460a30d7d1028c25f47f230ecb17c8c37746f230edd13c8c281c77233c9105b14ae461b9a3391868088e4615163d918fa985d4a5b23095b1ac8c3b2c4b230bcb1cc8c29ac53230a0718c8c3cec6c012191872d8fa461a762e9185bd8da46132a269186668ea4610aa0d7c9548c35f46523097d1148c3b7479230b3d07564b2461afa349184be892461bba3891865e82d8a51230f3d07564c24616c6209187568fc46120e2f1185e5826ea6e230ddd06be49c4616e23b1185358ac46140e3311860488c4616c63d1187868b4461bba351186be8944648220e549c88c3404522309e105784c44658820b629088c20047c230d711708c2d846c2317610bc84984616e23a1184fc8a8461bf20da49908c5f741af9221186ee8f046161a2c1186be8d0461aaa24119e1085dea70230a451408c350c60230b3d0589480461a220af09ff0c25f45fc30b3d05b14df861a060be293f0c5ffc1aed3be185358af8616d633e1876588f8610563de1869d8b786160e35e18fa6897861b260b629cf0c3d1453c30ca318f0c214c43c309531f70cd9845dc30c531b70c354c4dc3098315704eb8618520ee89570c212c65c30b4b1170c368c79c30c9312b04b3861e8a34e18651893862ee638e18fb98a38618a630e187298838610963f6186a58bd862f86376184498d6024ec308011db0c2b3456c3095319b0c3acc46c3088b1eb0c34045ac30ee91ab0c24a41b99256185fe87f0a72c31f9914b0c5e141b45316186e6885861aa6088a9f30c2ee45cc30d0506ec4d9864f420f449330c35c474c30f451530c2b3464c309491130c371478c30af11630c38cc68c30d331230c314c70c30d531430c212c60c3088b1030c5f0c7f431fc317d0c2e0c6f431ffd06e649e8610a63ba195608ae8618a633a1844988e86109617c29ed0c31c45b4339a107384d6861caa25a19e1082cea73430c0114d0c230463430bb110d0c29047d4308cd1750cb284159536a1850389a86150e3a209d50c233455430e711950c3cec45430bcb0fd54f286119a2ca18765834ea694308011250c2b34714308531450c29cc614317731050c2c2c7e430d011790c3b646e430dcd1390c374476431783075c4ac861396081a9990c281c16c5232184668f48672420f229690c36cc6a431fb31290c27a41b313921879d8a48617961ffa9890c35c442430ed31f10c34cc6c412e2186f082bc26c430af11310c37842f213a21858982d8a54430bbb1910c29044443082b0fe54f08613960cda9610c29ac68430b6b1210c3b2c7043082b1410c34ec60430f071010c2c1c7f831f4d17e0c2d8c6f830d251ea049f0616e23bc185658af065b820dca99e0c2dc447830abb1ee0c26ec5b830ecb1ae0c2f2c4b830d3b1ce0c25ac568129c186008c706174221c1875082f527d830d5306994bb062eca36c18fb689b0614aa08209d60c7d9416a92ac186518cb0610a622c184a98f30618a62cc186a98d306109624c185a58e306178628c185fe8368a61830b711060c3b6c7e8309db17a0c3b2c6e8309cb13a0c34ec76830e6b15a0cf60418113341876588d061a763c409ea0c31b45a830a6d05f14d50612da254185f683ab272830c0114a0c7f8462830bc107444850618023e4187908b90615420bd49b20c30044c830b911d20c3b5454830dd51920c26841d212241876e83ab278830ac904664b106148a0da49a20c375448830ed51c20c224450830a1d1820c7ed410292041876e8fe062f2a2f8187568de06143a0ed493c0c2a4477030e4506ac4ae062fba0e7c99c0c3b544703178d05b14f60619922d81878687d326b030c9306d14960618220e889cc0c377416c52981858682d8a63030c0110c0c2dc47d0308e11740c2b841ba9368185b889a063ffe3a818be38aa061bce0c089940c7e5c45030ebd056b4f2062f6e2c818bcb8d20641021fb69240c200471030bff1440c34dc61031f6f068048206173a3f01874e83ab25e030af506574dc061576270184dd8ec061d962b0185e58cc061a76230184b58f406120e36009680c2e0c1b99350185bd8940611f6390187658a4062f963101853588406140e3e01845d8d8025c030af5060f4d80616e2260184668e806199a2a0185868c8061e1a220185b18f006109a0c089600c200468030d711200c214c70030e331400c340460030a4f1000c7ebc15e1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb711f5cc7ffc5d730c0d1b5cc367c4d730ccd1d5cc22ec557317cb195cc23ec642122b98fff8f2e641722cb98bbb8d2e6176e24b9843b8e2e611ee28b985238c2e62f2e20a8905cc35c47e730f45179cc328c6e732bd1139cc2c2c76730f0b159cc222c66730a8b119cc314c7a730e53169cc354c6a731f53129cc5ecc72730d73149cc23cc6273098b109cc3d2c7c730873171cc34cc6c730bb3131cc2d2c74731753151ccf0e464730cf9111cc2be417893c3985b88b0e63ffe34399f8c890e6133e38398fcf8a0e614be303985e3880e619ae3fd984678bf6679b237d986be89f6616f63bd9847d8af661d9633d98be588f6614d63dd985038b766173635d9845d89766119a39d986668a7664db231d986d28876618923ed986898bb666d0236d9844682d8a4db30b711d6cc378c55b30a89196cc2d8c45b3084d1b404f3661e8a2cd986518d3663eba24d992ac8e36612fa28d985bd8c36611f620d987658fd662f962f5985038dd661176275986668ed66121a2b5987718cd6616c623598bf18f5661b462d598bfe8d566140a08e292acc35c472b30f4514acc328c62b31fff10acc30f47cb32799172cc30146cb30a05132cc231474b30805152cc2bc464b30da3112cc27a478b317e3162cc2f7468b309dd122cc2d8c70b30907142cc2f2c60b309bb102cc3ab47f3308bd17ccc3bdc6f330d110fcc49e661e8a3b9986518ae66178a339985ee88e6613ba3d99974c8b6661b4635998bfe8966611c6399984868a666199a3199869d886661d963e99855d89e425d330f451b4cc7ffc4d3317e31d4cc5e1455330b63194cc3bdc453309071e4cc22f459330bcb1a4cc26ec1d59249986b88e2661e8a289984148c266143220999df4838627e333319178cc95a46e332819138cc389c763317d7158cc3afc4151331984ab88c66185e3d1985978b4664c223519874d894661b36391985cd8a4662f36311987658846617963e198be58b86610563619855d8986612b63a19847d8a8661976321986be8886612fa3c1986668b0661dba3419842a890661d5a3819860e8225250330c01180cc95a4403337e91ff4c5e045fd30ba713d44dfa657d227e9865b8ebc277d3222906f44afa6415233e984d388fa649d23de992f48b7a6749235e986018377a4bd30d711cf4c2dc453d30f4518f4c301443d30af11f74c26245dd317dd1b74c35f44dd30b7b1d74c23ec55d30ecb1974c5f2c45d30a6b1e74c22ec59d30c091a74c3c34199924e984008e3a6180228e985148c3a61a0220e986108fda62fba2f6986be8dda616f627698fbd8eda61d962b6985e58cda61596236984ad8f5a614822d6987308d5a616ca099492b4c2dc472d3095d14b4c329c62d30d7d10b4c2dec7cd3177b1734c7dec6cd308fb1334c3b2c74d309cb1534c2f2c64d317cb1134c29ac78d30aab1634c7eac68d308bb1234c233470d30ccd1434c3c3460d30c091034c5e247f530e7117d4c31c46f530e61076849ea618023ba985b88aea61e8a33a9865188ea641523da986b08b6a63ec235a98670896a615c239a991088a6a63f8e31a98601886a659523ea99d248baa6140a36a986d189aa62fc63aa98bee8aaa616c632a986be88aa6140e3ca9876582dea59531fc91a54c5f74495308991c54c35f45153081b1854c272c2ef520a986008fca66a022f299b808dca61afa272984be8eca61dba2b2986ee8cca61d5a2329859e8f4a616c62d2985038d4a6120e252987658e4a61796292990c88c4a61b96212985308f8a61cc20a409714c80a46c530a1f1314c227c7453174f1514c347c64530dc71d78488a6170a2e209e14c35d458530af51a14c7dd4485321091c14c300c50530b4f1814c307c7f9120298fff82fba7f93080117e4c35c46f930f4513e4c328c77931fff15e4c7edc679309c711e4c207c7b932bd116e4c2c2c6b93088b12e4c322c73930c5314e4c354c63930b5310e4c334c7d930ad31764c5ecc6d930d731364c23cc7593098b1564c212c65930f4b1164c34cc79930bb31664c2d2c699309731264c370c719309831464c7e0c61930da31064c27647e930a0517a4ce9246e93083913a4c2f147693094115a4c7da46693082911a4c2d447a930be116a4c2bc46a930d890bc84952615ea0b4e9ca4c3cec5293364904664c526181221498418829027c930b6b1724c20ac160d36498fbd89926120e3d889d24c35c454930f451924c2b3444930ca31e24c2ffc58931fff1a24c2f1448930c391c24cdd44509309851824c3a1440930d851fc4c2bc45f130de91bc4c368c4f130e091dc4c2824571308e319c4c306447130dad066e4f6261afa2d899a04825f26b130f4512c4c2b14731309c514c4c3b0c63130cc310c4c2b0c7d1330891744caa246d130f471344c395c75130e4f18844aa26711232899a4488a2662123c8985238b2261c4e36089a44c5e5c491317d71b044e22618de28899b0485eda611308011044c35c47e1308f11784c33c46e130e011384c240476133a511584c252c66130b4b1184c314c7a130d531684c234c6a130ad31284c222c721321111484caf4418c1310998048f82242130af50ff74f82614ee2e0995048af426c133a511304caf447413216105a54a8261116320986a98882616963c0986678b0263ebe3a509a04c3b8c701124098bc48302270130e1305b14a026181a0ccc9804c8fc440131fcf1ff8c34fc5fe33a511bf8c2d2c4fe30d531df8c222c57e32bd10bbb4cfc62f820ed091f8c2ffc7be31fff16f8cc1c46be332f112f8cf74473e308f914f8c7d3c63e309cf10f8c28bc7de3092f1778c2d3c6de30af51378c2b6475e317dd1578cd4041af932f1856688bc617fe3cf18fff8b3c657a234f18fbb893c6176e38f1843b8a3c61cee30f184bb883c611ee3f7186db8bdc63f6e37719d2889dc615ea3b7184a58adc61a96337185a588dc66e023d719a808b5c618a635718729895c61aa6397185998a5c61ae631718439885c612a63e7187398b9c613b236718fec899c610723a718bd68a9c62ea2) (ReplayFast.packedGroup 6 0xacb131ac29ac746b1fab151ac2904646b0c09111ac2984786b083107384b0d61d96343585bd8b712486b0cbd1c1ac2d8c506b0a07181ac99e4406b0ecb1feac7e345fab0d3b04664df561ae227d587a28ef5619462bd585ff8cf562ffe23d58fff8f756178a2dd584828d7561c0a25d586d18e75615e229d586888c7562f2221d58fc88fb563fd22ed58bea8db561c7a1f98936ac341440493ad5906a8ab56193e32d58ba988b5657a23cd58fa982a2a59ab17911a6ac2c4455c924d586688960271ab0c09146ac2fa461ab0c11064c4835610023f558430891e25eab0af507734dd56179627558fbd8b71276ab2c4519aa4ad561a8a36a099aacb55446ab0af51eaac3bd4193d2d55932a8d55617fe25558fff8e5566caa295587638c5561a9e215584d78f95614de2e559312823ba6cab325516b24995617fe3a5586968a9567a4a0b7e992acd71444ab3c251dca4f15618022c5586e58d15612b62455877d8e1563ff6285584518c1561906205586b68fe564252099497cac35f46f2b097d13cac3b7475493b9585ff8ae567a2a3395980a88e561d4e3d95859b8b65613fe35959b80896566d2a0b1e9ccac2334532b0ccd18cac7e34432b178d1f4ac2c345d2b267905b14da561802269585b88ea56498a2a9587788ca56662a229586668f25616762c95879d8d2564af2249584e58e2561796289585558c25612b620958ffd8fc561e462f15958a8dc561d5a2715850e8ec5667e20894958ac359473c93315860088c56161a20149e8ac30045a2b0b711a8ac33f44a2b0ba71c8ac37fc522b32c5188ac8c84422b0bfb1f0ac5fec5c2b1ffb1b0ac301c4c2b0ecb1d0ac272c542b0bcb190ac20ac442b0a6b1e0ac2aac582b0f3b1a0ac31ac482b0ccd1c0ac3c34502b28e506044c0565eca2dc4900ac8f947fcb08cd17f2c2cec6fcb257913f2ce79477cb09cb15f2c5f0467cb0aab076848f9616e23de584268b7962f1235e585b18979664a226c49cf2c2cec53cb0f3b18f2c95e443cb09cb1f72c2f2c5dcb0aab1b72c256c4dcb0ed11d72c398413292ae585ff8cb962ffe22e58fff8f39615a62ce585f98d3962faa08509272c25ac71cb0f3b1e804a3962f1230e58638883961ce23f65846083b425ecb0b7b1bb2c7dec4ecb08fb1db2cd40456cb0ecb19b2c2f2c46cb17cb1eb2c99942f4d2d6585ff8d5963ffe256586cf8e5963f3e2965842f8c59614be21658be38f99619ae2e6584678d99648ca0e5e9332c281c74cb1ffb1532c22ec64cb08a31132c3c8c78cb08cd1632c333468cb0a1311924919616e23865856c8a1966d4a306585e5881963ff63fa584518be96434a37a585bd89e9611f63ba59e528ae961d9633a58be588e96110a3da585718b69614d635a5850389696117639a586048a69616c631a5842682332434b0d7d1f52c25f45d4b09dd1d524da961e7626a59ca483332754b09bb1552c7fec654b0ead1152c20741e453ca585bd8b2963ef634a5847d892961d9638a585e58a2962f9630a58503882963ff63f2585cd8bc9611763725845189c961b4a3b2584668ac96199a3325868988c9619c60b629e92c33fc5a4b17cd1a92c5e8c4a4b3cc51c92c5dec524b1f7b1892c272c424b0bcb1f12c2bec5c4b1ffb1b12c320c1145262596e28e8963ef62a259a808c896179622258ffd8cb12784b0bff1612c38bc684b0ad91212c5f74704b26111412c35f4604b36c505cd4809618023fc585b88bf1617fe37c58fb089f1619c23bc587538af1615b233c58bee88f161afa3dc59454832625b8b0ad919084d71616e225c585ff8e716181a29c5865f8c716199a21c5856c8eae27d8b08bb1762c35f46d8b17cb047d49b1619563ac585d58ab165f522d509962c23f4458b08a306ff4f31612ba2cc586ae831f2698b0ad9105449316180238c585b88a316628a30c58666883161a763f45879d8bd164af23745876589d1617963b4585658ad1614d633458fd588d1612b63d4586048b51611a2354585208951614c23945874a8a5161b420e7098a2c3004428b0b711f22c3c345c8b0c091b22c29ac4c8b096b1d22c3b2c548b0bcb1922cc4a45aa1224585308f1161aca09949622c35c4688b0b711222c3d14708b0ca31422c2ffc608b1fff1022c230c7f0b0a7917c2cd6246f0b357913c2c3bfc770b0aa715c2c3a9c670b0b3711c2c28bc7b0b0e2f16c2c23bc6b0b08bf12c2c32fc730b0b7f14c2c217c630b1f7710c2c22747d0b2bd11742c2c7c6d0b0b0b1342c222c750b0c8b1542c2a2c650b0af51142c314c790b0d531642c2d4c690b1f531242c5ecc710b0d731442c23cc610b098b1042c3d2c7e0b0d331782c2ecc6e0b0b4b1382c25cc760b17531582cffe4660b1ff91182c30147a0b0a051682c2bc46a0b0da31282c2624720b17e31482c99e4620b0b631082c2c347c0b083d1702c33346c0b0d3b1302c2cec740b25791502c3b2c640b09cb1102c29ac780b0cdb1602c2bec680b08871202c3024700b0be31402c2c24600b08831002c359416a93ff986b88bfe61e8a37f9865189fe617fe3bf98fff8afe6178a33f99dbc88fe619ba3df9967c8b7e61b4635f98fc2897e61b0a39f985788a7e613b231f984ef887e618063ef985a8820e25df30d3b1b7cc32ec4df30ecb1d7cc20ac55f30a07197cc5e6c45f30b631e7cc32141b492cf986008d3e62ffa24f99d248e3e611c628f985148c3e6121a20f992408fde6199a2f7986108dde61a7627799db483cea76f30bff15bcc7ffc66f3082911bcc92647af33a4916bcc5ff411b93579856c8e1e24af30c011cbcc34ec52f30f3b18bcc3b2c42f30bcb1f3cc2b2c5cf31fab1b3cc84a412e1267985b88e9e6140e2a7985838c9e61d96227984158f1e61a762c7985b58b3a268f30f0d0604491e63f420d009c3cc7ffc50f33c29183cc86e440f327b91fdcc353c5f7309af1bdcceee42f6d27b9915c8b8a277730c0115dccc6e4677317a511dcc7e947b730ec716dcc5dbc6b730eef12dcc2abc7373089514dccb6441cb531b9905c8b8a24373))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa409c6ec304c1e4528dd85868c3761bba20dd9f62833327ebb09431b504bd763f560c709baec3c8c4ebb0e431ec64ed761d060da295aec24c41481335d9b6a8368a46bb0f451eaece9445abb0bc51aaec22e41385255d84008e576159a295d85148c5761c52215d86808f97610d20dcc972ec321416c5365d8436837324cbb08011d2ec2b3454bb0ba9192ec36a444bb0dcd1e2ec24a41a012c5d8fff8d17670ba245d869a82fba70bb3a9d150e4a17616a6305d84d982ba240bb3a510be14fe7659c209b897cec5f846f3b08d1074449e76159a3b9d86518ae761966339d84d988e7618a63d9d85a98b6761616359d84a5896761496399d86e68a67674a2319d86d1886761bfa1fc29f4ec7f0c5d3b0b4b1d284da761d96269d8be58ac72753b1fff154ec2bd417dd329d868283692453b0d9d1e4ec2a741d592c9d873e8d2761626249d86368e27617da2e1c944ec34ec613b0ecb0535482761bda3f1d8bf683b525e3b0ccd1b8ec2f8c4e3b0b3b1d8ec272c110d2b1d8ff58cc762fd63e1c918ec384c7a3b0abd168ec23346a3b0d3b128ec2cec723b0ecb148ec272c623b0deb108ec206c7c3b0be9078c4b87610ba361d87568987614f63a1d876582aea543b0f45190ec7ffc443b0bef1e0ec96b4583b0b1d1a0ec8204483b1f9d1c0ec21dc503b0abb180ec26ec403b0e5f1ff6c3b2c5fdb0bcb1bf6c39e44fdb0e9b1df6c34ec57db0b7b19f6c25ac47db09071ef6c2b645bdb2dad1af6c23344bdb0ccd1cf6c3a3453db26d918f6c243443db3dad1f76c36945ddb296d1b76c2d8c4ddb17e31d76c384c55db0d8d1976c39f445db0e9f1e76c7d7459db0a9f1a76c2dd449db0f451c76c328c51db1fff1876c2de441db0d791fb6c383c5edb0d8f1bb6c300c4edb1f831db6c2f0c56db084b19b6c312c46db0c531eb6c394c5adb094b1ab6c232c4adb0da31cb6ce9446ab1296d87a28c5b61946216d8fff8f9b62ec62e6d87718d9b6111a266d873e8e9b66d022a6d854f8c9b6187a226d85c68f1b61d3e2c6d85ba8d1b616f2246d86bc8e1b61c1e286d86c78c1b61806206d8fc18feb617862fad84258deb618a627ad84a58eeb619962bad86d18ceb674a223ad86c28204a7b5b21d905b84b6b61e9235ad86648da024b5b30ad1cd6c3d24535b0cc918d6c2a94435b36811f56c29ac5d5b096b1b56c2dac4d5b0ecb1d56c2f2c555b082b1956c2dec455b09bb1e56c2c1c595b097d1a56c35f4495b344d1c56c2cf4515b338d05b14c2b6571a20ad87928fcb61c4a2f2d9b528dcb61796272d86e58ecb61b562b2d8fd58ccb612b6232d84dd8f4b610f62d2d9c968ef326a5b0ecb1296c34ec1999392d86008a4b616e2312d86bc884b6605a3e2d860e8b8b615ca362d84f2898b612fa3a2d85208a8b611f6322d8730888b62f963c2d84ca8b0b61176342d8be0890b6119a382d84388a0b62f120b309816c3004405b08951fe6c3a545f9b0ac11be6c2984148127cd84f282902779b0ead15e6cb334679b0add11e6c35f47b9b177b16e6c23ec6b9b09cb12e6c5f2c739b0f2b14e6c206c639b08bb10e6c33347d9b088d1766c338c6d9b3acd12a649b361da208709d66c3004559b0b911966c2844459b09c11e66c37043ed92ccd95268d33616e224cd85bd8e3362ef628cd847d8c3361d9620cd84e58fd362f962f4d85358dd36140e274d840d8ed3611762b4d85b18cd36119a234d86668f536109a2d4d9b408d5361912254d8fff8e53617de294d86008c53613ba214d874c8f9362eda2e4d86548d936132a264d844a8e93615420a409526c2b64649b36a51126c35f4789b0bcb1626c26ec689b09dd0756491361e6a0c749c26c384c509b098d1826c2d8c409b0dbd1fc6c381c5f1b09cb06bd4de3619b2278d845e825f2771b29210fbd4ae36531a202899c6c2b64471b0bdd06be4f6361e462d8d84518d6361486258d87018e6361206309094c6c2ffc631b1fff10c6cf8347d1b0d9f1746c7e7c6d1b085f1346c5f1c751b0cd71546c233c651b09af1e4648a3612b63d0c9e46cd234591b248d04ad4d2367a1a248d85e58e23615b236a49446c3004611b0bfb1046c301c7e1b0ecb1786c20ac6e1b0acb1386c31ac761b3d351586c2904661b0e611186c2b4412e13d0d86008b4361b96350d8fd5894367a6a390d85208a4361cc2310d84ca884362f8209709f06cf09458192e0d86008d8361576260d85dd8e8361d962a0d84158c8361756220d872d8f0363f9629b49606c3004681b0b711206c2ffc701b32751406c5e04601b1f611006c33847feb0ae117fac3a9c6feb0f0113fac9d5477eb0bcb15fac3bac67eb26d511fac2b647beb2dc516fac5f746beb21f512fac5dec73eb0aa914fac272c63eb081b044c487d61dba3ef586b28bbd61afa36f59208825524deb22f51d7ac354c55eb0d33197acbad471e922f587598f3d611162cf592ba8d3d657a224f585d482ba271eb0ed3147ac34cc61eb17f3107ace2d47eeb0d111bba4bdd657a239e09bbac3d144eeb0ed31dbac31cc56eb0cf319bac5fcc46eb0b4b1ebacc4845aeb3a511abac2e146fa9257585668e5d61d66297584458c5d657a221759d70837327ceb0f45173ac39246ceb2eb5133ac998474eb0d33153ac858457a132758600889d670ea3c758bd28b1d63f4a34758537891d62ede39b89c3ac2ffc50eb27b5183ac3cb440eb0b7f1fdacf3145f6b2db51bdac2f2c3ef527b585b88eed6636a2bb596da8ced6179623b5879d8f6d6501224e496dac30046b6b0dcb12dac7eac736b095b14dacf4d47ad131b585ff886d63fae3eb5937882cda5d6b0d711b5ac3d144d6b0e491d5ac252415e12ab587198cad61a6622b586298f2d61aa62cb586598d2d6111624b595e883ba2716b0d71145ac2ffc616b17ff105ac7ffc7e6b3121179ac2bc46e6b0b11139ac378469c93b35878d8acd61df633358581834e2466b0e11052c4f4d64a8a0c00969ac30046a6b0b71129ac34ec726b0f3b149ac95e4626b0ecb109ac2f2c7c6b0ad1171ac33446c6b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x350113c9cdc047b253b9387658ae4e2f963393855d88e4e11f63d9387568b64e1dba0d7c9ac9c2dc44b2717ff1cc9c7ffc53270c2d18c9c28b443270e2d1f49c24b45d2708ed1b49c2f344d2734931d49c303455270a0d1949c38fc45270d9f1e49c24d4592721c50fa64d24e2ffe24938fff8e24e7806289386ba8c24e45c6209385938fc4e1c2e2f13938982e7a6e271f5906bb49c4e190a3b1385b88ac4e2ffe3313870f88c4e1c6a3d1395318b44e53c6351384be8944e16f639138bbd8a44e3ef6311387658844e13963e1385e58b84e14d6361386f58984e18363a1385ad8a84e1db6321385038884e15563c13840d8b04e19b63413851d8904e3f56381385b18a04e1a0a301384428804e2fba3fe386048bf8e151a37e391f189f8e1caa3be385aa8af8e1b2a33e3858c8a4f247c70c011ef1c2d945bc70b151af1c29044bc70ed11cf1c20c43f6129e39dee8c78e586a0a0690f1c5ffc7dc709f51771c25fc6dc70d771371c3d1475c70e791571c218465c71fa11b1148b8e7ec63ce3857a8371a59c70f3d1a71c25f449c70b7b1c71c3b2c51c70edb1871c281c41c7238118c04fd8e5eaa376297b1c25843f61376397008f98a4ec71f59073b4ed8e18022b63923182dc266c70bd1160048d8e10023d6385858b58e1516356386298958e3ea639638fe98a58e2ea6316384588858e17a20d009f31cea745cc709351b31c97744cc723031d31c321441452a6385658c98e1b96226387658f18e17962c6385bd8d18e120e3fe09231c3cf470c7097d1431c2dec60c7177b1031c7dec7f4708fb17d1c3b2c6f4709cb13d1c2f2c774717cb15d1c29ac67470deb11d1c306c7b470edb16d1c2aec6b470a0712d1c2a1c7347081b14d1c7eac634708bb10d1c2d8c7d47178d1751c2c4c6d471f4d1351cf60475470a1d1551c810465470c091151c2f5479470b891651c224469470a411251c30047147293d1451c2f0461470cc10fd84828e65863f2397808bc8e6106372387a289c8e3eb23b2399918ac8e15ea0ae69991cc20c46470f451e91c21845a471fa11a91c95244a4723551c91c39e452473fc31891cb88c424736231f11c2bd42ead2e23857a8271a6c4708011311c3404744708531511c254c644717531111c314c78470d531611c7d4c684708f31211c212c70470d331411c2d2c60470a8b1011cbad45f853fc3857a83c7a5f870f451be1c2b344f870ca31de1caf4457873a5119e1c373447871fc31ee1c5f0c5b870bc51ae1c37f44b871fe306d14e70e1dea0f2e94e1c7eb41dd131c3877a8365a43870ef5055b4fb0e1e8a2ec386e28db0e5d6a26c38be18eb0e1c662ac386298212a65870f451161cb30c79871f5918414b30e610634c3857a8a50a49870a0b1c61c394c106528c386298c30e1aa620c384298fd0e1c662f4386d98dd0e3f66274387698ed0e13d23d0295a1c7f4c66870a3311a1c314c7a871f5316a1c2c2c6a87094b12a1c392c72872bd1102e4a50e195e3143878f8850e2eae3e4385a78b90e138e364385738990e68863a4396e28a90e16f6324387658890e140e3c4385b18b10e167a33029a21c207c48872dc51c21c3d1450870b7b1821c5dec40870ecb1fc1c272c5f070a6b1bc1c281c4f070a871dc1c2bec57070b6319c1c5f8c47070b3d1ec1c920c5b070c9f1ac1c39e44b070f311cc1c7fbc53073e7518c1cd20c430738111f41c263c5d070d051b41c20044d070a0f1d41ced545507279d1941ce78445070ee91e41c2ba459070a2917014d20e71060b709241cfc0c16e1388384268a20e110a0c089841c2bd43f6d208385c6830227e070c431781c348c6e0736a11381c320c7607084d1581c2c141811330386c68fd7246070af5048f4f40e10022d0386b88d40e1e8a250385888e40e2f3229038bc88c40e3f32210386d48f80e170a39109701c5ea41a01360385b88980e1bc63a0385428a80e3e9a32038fc68302244070ef5047f4f00e3ffe2c039b9e8d00e7dfa240395be8e00e114e2803868b8c00e2f3e20039f9e8fff6126a2ffd859e8dff6183a27fd946e8eff66d4a2bfd9a808cff616c623fd85e58f7f61afa2dfd85038d7f612b625fd87658e7f61a7629fd86668c7f610aa21fd844a8247a7dfb1fff177ec389c6dfb0817137ec267c75fb3f3d157ec24d465fb0b3d117ec307479fb28dd167ecda9469fb3501127ec2d8c71fb0bcb147ec35f461fb0a07107ec256c7efb0ecb17bec34ec6efb0ccd13bec215476fb0895060f4adf61802337d85b888df63ffe3d7d933e8b5f63ec2357d8670895f615c2397d8be38a5f61e02317d849a885f66d4a3e7d85e58b9f61dd6367d99fa8371a4cfb327d1d3ec2d9c54fb0e9714de4c9f63ffe227d92de8f1f6537a2c7d862f8d1f6126a247d9f9e8e1f651ba287d9b528c1f66a02207d859e8fef6183a2fbd85e58def61afa27bd85b18eef612b62bbd85038cef61d9623bd869d8f6f6199a2dbd842a8d6f6112a0f1e92dec7ffc737b20bd0fa74a6f6180231bd85b8886f63ffe3ebd985e8baf614a236bd872889af665ba0de69d5ec3cf4557b097d195ec2dec457b08fb1e5ec3b2c597b17cb1a5ec281c497b08bb1c5ec2d8c517b178d04664c2f658ba20bd849a89bc27e7b0935179ecd40412f9373d8bff89cf63ffe3b3d85938acf61c2e333d85cf88cf67fba3d3d8fbd8b4f61796353d8bff894f61c3e393d871a88a32527b0c01189ec20d4427b0c4d1f1ecda845c7b0a1d1b1ec38744c7b0bd51d1ec9e04547b0891191ec2fa4447b0a411e1ec204411312c3d85b88d0f612e2243d87388e0f61e122408941ec5ffc607b0e29101ec34141a1d3fdd8bff89f725fbb090705b14df766eaa228c93eecd1445b893bdd859e8b97257bb0bc104b84cf76180223dd84ca8f7761d2a2ddd85b289f326bbb22a905b14977617f639dd8ffd8a7761d9631dd85e588776140e3edd8fbd8bb761afa36dd84be89b7613c62fe09d6ec3a1417892add84cb8cb76126a22dd9b528f37617962f5c966ec5f2c69bb08bb04664937615a2) (ReplayFast.packedGroup 6 0x351b86008946e16e2391b970d8a46e14a2311b87288846e11023e1b84c08cb4a5c370c011b0dc2dc44c370c851d0dc2f8c54370da5190dc312444370c091e0dcffac58370a411a0dc7d9448373f331c0dc365450370cd5180dcefac403708231ef54ffae18022feb8ff08dfae16aa27eb8be083a2277d717e515f5c347467d70e6911f5c25a416893deb926a8220a5bd70c011af5c5e944bd708651f994e7ae180229eb97758c7ae139221eb85e48fbae190a0f189775c3ab46dd70ac91375c7d3475d70b711575cc3ac65d70c851175c2f8c79d70d6d1675cfccc69d70b551275c365471d71f8d1475c3044181130eb8600883ae16e23f6b85c88bdae14a2376b872889dae11023b6b84c08adae12c2336b8fd888dae3f8a3d6b87128b5ae17c6356b86b6895ae16da396b9f998a5ae1b2a316b856a885ae19aa3e6b878c8b9ae17d2366b86bc899ae16d20d589d35cf1ac54d70ac9146e4c9ae1802226b9a5982dc278d72fcb1635c229468d71fc51235c389470d736a51435c2f2c60d7092b1035c7eac7f570eeb17d5c256c6f572a2b13d5ca6ac775735ab15d5ceaf4675735ab11d5c24b47b5720cb16d5cdaac659535ab93c5896ae108e39ab863389bc253570c0118d5c5e9443571fa5044a4faae183a2eab859e8932a6d570c011355c2dc475570c411555c2204655709811155c27c479573b8b1655c2f3469570b911255c5f7471572dc51455c2dec6157177b1055c23ec7e570ecb1795c272c6e5717cb1395c22ac76570deb1595c306c66570a071195c206c7a5708bb1695c26446a570b631295c333472570b3d1495c2de462570aa91095c3a647c570f191715c31546c570be91315c22547457091d06ac4a8ae1802322b85b8888ae17223c2b90128b0ae4de2342b8528890ae1ca2382b84408a0ae1302302b84b0821c24057081d1fe5c320c12452fcb86008df2e5b9627cb8bd28ef2e3f4a2bcb87638cf2e19ce23cb9f058f72e112a0aae96e5ce72c6b97084712e5c319c78e539cb99058a72e609631cb9aa58872e56963ecb85648bb2e6d4a36cb85e589b2e1dd63acb84ad8ab2e419632cb9f9e88b2e6a023ccb860e8b32e167a34cb86be8932e112a38cb85b18a32e10aa30cb9a968281a41970c011fa5c2dc45e971f611ba5c33844e970ae11da5c3c0467e92b4b86008cd2e16e2234b85288f52e1ca22d4b856488b726a97394b12a5cc78c16c5394b859e8a52e12fa314b8fbd8852e17963e4b8fd58b92e6496364b95258992e1a4a3a4b90128b6ca54970dc71a804c92e1802224b85b88f12e17222c4b85288d12e1ca2244b84408e12e1302284b84b0829c260970ac91e694812e18023f8b85b88be2e3ec2378b8570825524f173cf31dc5c300457170a5b19c5c256c471709bb1ec5c3ab45b170edd1ac5c35944b1723531cc5c35f45317099518c5c2a8443170b7b1f45c23ec5d170ecb1b45c5f2c4d170a071d45c22ec55170b631945c2b247115228b855d8f22e13762c8b87658d22e1796248b92d98bf727117350b1445c233461170d8d060a4822e66163f0b85b18bc2e140e370b848389c2e1d963b0b85e58ac2e16f62f949985c2cf446170c431e85c25f45a173b8d07914d42e6d4a250b85e58e42e1376290b87568c42e1dba210b995e835f27c170e5b1705c256c6c170ecb1305c2f2c74170a6b1505cd4cc6d49320b85158882e12563c0b87658b02e1796340b855d8902e140e380b8fbd8a02e55220b629805c5f146b25200b8bd08ffce7be62ff385d28dfce158e27f384738efce16ae2bf396d98cfce5e0223f39228832ba7be70c0116f9c2dc46be73af312f9c294473e70e5114f9c2d9c63e73ef310f9c35d459653ef385648bbce6d4a36f385e589bce3f5608709d79caacc65e52af39c3a87d5a65e73c731179cd3cc1b8d3cf385e58b3ce159236a49a79c2b2449e72c0d1c79c3894404928f39a398c3ce78e620f387a38fdce1c4e2f7386d38ddce1b8e277395d98edce3f8e2b73906a8cdce10a6237384a98f5ce2ea62d7385648d5ce18a6257386a98e5ce3ea6297396068c5ce1096217385a58f9ce15162e738fbc8d9ce16f226738bd38e9ce128e2a739d288c9ce57a22273860187f0a78e70ac913784b1ce63660b4e9a39c300448e717a51c39c3b1c50e70aaf1839c265440e70e5b1fd9c256c5f670ecb1bd9c2f2c4f670a6b1dd9cd4cc49c92bb385238cece2f2e23b38fdb8f6ce48a22db386928d6ce114a30b292d9c2dec73670bfb14d9ce37412f931b38564882a243671fc31f59c2b345d670ca31b59c2ff44d671ffd1d59ced741b992ab386ba8cace4a922cb29159c3b2c79670a6b1a994b2ce5c0237329a59c7d8449670ae111084e2ce12720aa89459cb0d4157530b39a99882ce446629329f99c37745e670b0d1a884dcce7f862733857a8cf4a76670b7b1599c23ec66670ecb1199c5f2c7a670a071699c2e6c6221353385b8894ce1e92393386648302252670a6b1899c2dac42670ecb1f19c20ac5c670b7b1b19c2c1c4c67097d1d19c35f454670edd1919c377477212233855d8f0ce13762c3387658d0ce17962433874d8e0ce16f6283384838c0ce12fa203386be8ff4e1bba2fd385b18df4e122627d387098ef4e1b4a2bd387a48cf0267a7235511e9c230c7ba70f4516e9c7fbc6ba71fb712e9ceb5473a720d514e9c39e463a739e110e9c7dd4103d3ed385d58bb4e3f5636d3876589b4e17963ad3855d8ab4e3ef63d929969c2e445ec522d38be58356a79a71fff1669c834c69a708471269c319c71a70cd71469c24dc61a70cb7105e4834e18023f5385b88bd4e3ffe37539ea989d4e14a23b5387288ad4e1bce3353858b8ab7246a70d65044a4f54e18022d5385b88d54e3ffe25539b298e54e3ec2295386708c54e15c221538be38f94e194e2e5385d38a5f26ca71fff1329c894c74a709af1529c5dbc64a70eef105e4894e3ffe3c539e288b14e60a6345395c68914e6f2638539e628a14e5f6a0d1e9829c7ffc40a70a5f1fc9cdf74113d2f9385e58b6d26f27)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fe785598df9e1ca627e787798ef9e14162be7855a8cf9e116a23e786a8825927bcf35271d354b79e149635e787258979e16a639e78fa98a79e136631e785198879e15d23ee784588bb9e10d21fd09b73c2b344dcf2b671d73cc39c55cf0dcd1973c21b445cf08b51e73c302c59cf0a0b1a73c314c49cf0e531c73c5e2c51cf0c4b1db34c39e161620e787858fd9e18a62f6787298dd9e109627678fc58ed9e108625a695b3c2b3466cf296711b3c37347acf0b0b16b3c8d8c6acf0c5312b3c354472cf1fd306584a59e159a316784368859e12523e67845a8b99e1816366785058999e18a63a6787298a99e5802326784198899e17a208b09e33cce9c10012c6785668d19e175a29c29233c200470cf0acd1433c212c60cf0a4b1033c314c7f4f0b5317d3c214c6f4f0b0b13d3c26cc774f0dcd15d3caf44674f0ae911d3c3ba47b4f17a91e2e4b69e180635a798d38969e1b8639a785e18a69e7ba22bd098d3c2b34434f084b1f53c292c5d4f0c531b53c2d4c4d4f0b0b1d53c26cc554f0dcd1953caf444e3522a78fe98f29e14662ca795a18d29e18a624a78fa98e29e161628a784a58c29e1c9620a795e88fc9e74a221b29793c25e46539372787a289c9e19463b279bea8ac9e178a332784f488c9e140a335c9e93ce9445a4f0c5304a54d49e1e8a2527982d8e49e5eaa29279e838c49e1c5a212784968f89e54c62e2797808d89e570e262786e38e89e169e2a27860f8c89e1e3e22278bf78f09e5b662c2794bd8d09e3f6e242792a58e09e167a282784be8c09e16f620278bbd8ff1e3ef62fc7847d8df1e1d9627c784e58ef1e17962bc78be58cf1e14d623c786f58f71e18362dc785ad8d71e150e25c7840d8e71e19b629c78fd58c71e117621c797c38fb1e1b2a2ec7840f8db1e46aa26c786008eb1e16e22ac787a28cb1e1cf222c790238f31e7b022cc79c088d31e181224c784c78e31e3fde28c786a28c31e7cea20c79c2d8fd1e1c3a2f4790a38dd1e15ee27478bee8ed1e1ab22b4785c48cd1e1e22234785208f51e10222d4784aa8d51e158225478fe08e51e2f822947874c8c51e1c4a1fb090a3c3d147c8f09991723c9bd46c8f0b111323c3a14748f09a91523c2fa4648f17dd1123cb484788f0c531623c2b4c688f0cb31223c5e44708f08e91423c3b84608f1fc9044c4811e2fba26ba9fc3c86cc2f852f8785b88de1e6606278786c68ee1e1a8a2b4095c3c2dc4670f2ce311c3c3cf47b0f2db316c3c25f46b0f0b7b12c3c5dec730f08fb14c3c3b2c630f09cb10c3c5f2c7d0f0a6b1743c37ac6d0f0c1b1343c316c750f0edb1543c2aec650f0a071143c206c790f08bb1643c2d8c690f178d1243c7d34710f3d811443c3024610f0d451043c9b6c7e0f0e1d1783cd1046e0f20411383c9e04760f1f951583c2fa4660f3b631183c389419313d0797808b41e155e350785a78941e1dea390792a58a41e1802310785b88841e2fc63e0793bd8b81e197a36078bc68981e12fa3a0785bd8a81e2ef63207847d8881e1d963c0784e58b01e2f96340785358901e3ed6380784f58a01e1c363007844d8801e18b63ffb876d8bfee157637fb84fd89fee10363bfb8fdd8afee117633fb98c088fee7b023dfb9a998b7ee181235fb8fa6897ee1a8a39fb936d8a7ee688231fb8fca887ee172a3efb8bca8bbee75f636fb84e489bee179208989d7dccbec1d592afb86548226265f71f75117dc3d0c79f7245b167dc30c469f73b33127dc292471f70a91147dc224461f70d69107dc2ee47ef70dd917bdc38e46ef70a390fb649dee183e3b7b87a28adee3eae337b86e388dee1e3e3d7b864f8b5ee7da6357b96d9895ee3fde397b98bd8a5ee3eb21fb698bdc3d1442f71fb71f3dc39e45cf717dd1b3dc35f44cf70b7b1d3dc5dec54f708fb193dc3b2c44f709cb1e3dc5f2c58f70acb1a3dc22ac48f70a6b1c3dc7dac50f70deb183dc386c40f7089b1fddc2d6c5f770abb1bddc27ec4f770c2b1dddc2aac5777081b19ddc336c47771fbb1eddc2bec5b770b9b1addc22ec4b770d951cddc3ab4537726bb18ddcfaec43773e7510e94faee3eea2ebb840f8daee1e6222ba935dc2dc475770e4d155dc2134657728eb06aa48aee62b63cbb8fa68b2ee7b0234bb84c4892ee1a8a38bb97ed8a2ee70b630bb855e882ee15ee3f3b85f48bcee4e76373b85bc8ca724e770d711d9dc3d1456770a0f199dc3c0c4677263b1e9dc29245a772c3b1a9dc38944a770d791c9dc3c645277098f189dc7f2442771f831f1dcaad45c772adb1b1dc301415e1263b86008e8ee13622a3b84188c8ee1d62223b85208f0ee19522ec0961dc300468770b71121dc2e4470770b89141dc364460770b01101dc3c847fb70ed10fd84bf6e150637db87a189f6e48b63bdb86188af6e1b4a33db868288f6e141e3ddb86ec8b76e76aa35db86018976e177239db85e18a76e1d5231db942e8292a43b70abd1f6dc2aec5db73ca904be4db6e56aa0c08936dc32f475b7178d1c2d4ab6e1ae232db87a288b6e19463cdb87428b36e135234db84748936e196638db85598a36e1d6630db86298836e1ca63f5b86a98bd6e1c66375b853989d6e2ee63b5b84a58ad6e16e6335b867988d6e15e23d5b855c8b56e1b46355b85e28956e1db2395b8fb18a56e16a20c3898adc2dc442b733c11f2dca4cc5cb70ead1b2dc30244cb70edd1d2dcfb147b012a5b85038c96e120e225b87658f16e17962c5b85bd8d16e13763d92922dc35e41e85385b84be8a16e795236a0982dc2e8c40b70ddd1fcdc2c345f37326b1bcdc35f44f370b7b1dcdc5dec57371f7b19cdc23ec47370ecb1ecdc272c5b370bcb1acdc5f2c4b370acb1ccdc29ac533709eb18cdc37ac43370c1b1f4dc2a6c5d370b5b1b4dc2aec4d370c7b1d4dc5dac5537081b194dc216c45370cdb1e4dc2bec593708871a4dc24ac49371fab1c4dc2e6c513708bb184dcb7ac413739eb1f8dc24b45e370bcd1b8dc2b247635271b871483ba276371f4d158dcd46c66370e25118dc2f8c7a370e23168dc2de41105) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2eef86d18dbbe471e26ef8be18ebbe3fc62aef85008cbbe1c4222ef85e28f3be1e522cef840c85e4269df08011277c35c471df0f451477c2b3461df0ca31077c2ffc7edf17ff17b7c7ffc6edf0df513b7c2fd476df17f515b7c7fd466df080d11b7c309c7adf0e2716b7c205c6adf17d712b7c373c72df0c6f14b7c28fc62df093f10b7c34fc7cdf08bf1737c2afc6cdf0ebf1337c5dc474df1f711537c2a8c64df099f1137c7e4c78df09351637cb9dc68df0ac91237cecbc70df340f1437c8cbc60df258f1037c37147f5f32af17d7c7ff46f5f0dcd13d7c2c2c775f0f0b15d7c2a2c675f0c5311d7c394c7b5f1f5316d7c32cc6b5f0c0b12d7c212c735f090b14d7c7e2c635f175310d7c2ba47d5f0ee91757c5f0c6d5f238f1357c210c755f09211557c2c84176932af856688abe3f863caf84258b2be189634af8525892be18a638af87298a2be16a630af8585882be14163f2f84d98bcbe1b9a372f845a89cbe10da0ee89d97c2c74565f0c1f1997c2bd46989232f87a28f4be159a2d2f9a078d4be4b1e252f85c78e4be1af2292f9de78c4be1966212f85598f8be13662e2f86298d8be1ca6262f85a98e8be14e62a2f85858c8be1ba6222f85b98f0be14162c2f85258d0be13b2242f86e68e0be3ffa282f845a8c0be156a202f8fe18ff3e10da2fcf87328df3e3ea227cf84e287f62779f080115e7c2b34679f0ae911e7c3ba47b9f34cf16e7c314c6b9f085312e7c3ccc739f0e0b14e7c2c2c639f178b10e7c37347d9f265d1767c7ff46d9f086d1367c29a4759f08b51567c2484659f0b211167c282c799f0bb51667c394c51cd34cf84008933e3ffe38cf86698a33e15a630cf84e98833e18163f4f96a78bd3e116a374f855a89d3e16823b4f9a478ad3e3ea2334f871088d3e10523d4f85f085e425a9f08011aa7c2b344a9f0bff1ca7c7ff4529f0dcd18a7c3c2c429f0a8b1f27c394c5c9f1f531b27c37cc4c9f090b1d27c2e2c549f17531927c8e3c449f0c211e27c36a4589f09211a27c2c84489f0e211c27c34f4509f0bb51827c7d54409f0bdf1fc7cb8045f1f095f1bc7c34c44f1f24e51dc7c2634571f0bcb19c7c7eac7b41238f84008f63e691e2d8f86808d63e12820cb492c7c2004731f246714c7cdc3c631f0ae910c7c3ba47d1f17a91747cc23c6d1f0c531347c274c751f0c0b1547cd23c651f08b51147c32d4791f0c031647c25043ea1348f84008923e159a388f85a08a23e10da2b909847c2b34411f08531f87c2c2c5e1f3c6706e64dc3e159a270f86598ec3e15662b0f86298cc3e1ca6230f85858f43e14162d0f86e68d43e135a250f8ffe8e43e116a290f92d38c43e14ca210f8fc18f83e183e2e0f85ef8d83e15ea260f92728e83e6e022a0f85e58c83e1d5a220f90408f03e12b62c0f857282252681f3bf71207c26cc701f0b531407c292c601f37f71007c5e0c7fef277717fbc300c4b4d37f785c789fde1af239f69dfbc2ba457ef0ba919fbc27dc47ef0cd91efbcb8045bef37011afbce9ac4bef2081060f4e7de100229f786598c7de18a621f785e98fbde1c162ef7917b8dbde17be26f785c18ebde2f6a2af786da8cbde1a4217d0917bc300479ef1f75167bc34c469ef24e5127bc2f2c71ef0dcb147bc7eac61ef0c71107bc39c47eef08c117bbc29046eef0a61060f49dde1e8a3b778bc18adde3f523377857488dde19663d7784d98b5de18a6357785a9895de14e639778bb98a5de14963177876c885de2f863e77856282ae25cef0f451b3bc2b344cef0d491d3bcb95c54ef09fd193bc7ff444ef0c031e3bc243c58ef36d71a3bc373448ef2bd11c3bccedc50ef1fa9183bc2ba440ef0cb31fdbc26cc5f6f0c531bdbc2d4c4f6f34a11ddbc30cc576f0d5106584cede100223b797eb8f6de18a62db785e98d6de13e625b787058e6de546e29b785ef8c6de796e21b785748fade1dd22eb784348dade580226b78fe88eade1aa22ab785a08cade116222b79261832d2796f0801165bc2ffc696f17ff125bc7ffc716f0eb3145bc26cc616f0d53105bc2d4c7e6f0ed3179bc5fcc6e6f0c33139bc22c4766f1fd1159bc2884666f0d21119bc7e447a6f17d5169bc307c6a6f1f55129bc5dd4726f0a3d149bc27dc626f0cd9109bce9ac7c6f2081171bc26ec6c6f3701131bc2f2c746f096b1a994a8de159a323785c1888de2f6a3c3785e88b0de1b6a34379600890de13da383786a88a0de15d230378658880de13663fd785a9830ca5faf08011bebc2b344faf1fd31debc32cc57af08b119ebc32c447af0ae91eebc35445baf0eed1aebc27b44baf08691cebc340453af0a5318ebc394c43af17d31f6bc242c5daf0db50fe84db5e100226d785858eb5e15162ad786298cb5e3ea622d78fe98f35e19662cd78ba98d35e116224d786588e35e12a228d786a88c35e46c620d786808fd5e17be2f5784908dd5e1ba2275785748ed5e11d22b5785c78cd5e163a2357860f8f55e3f922d5784bc8d55e2eea25579d358e55e154a295784928c55e49ca2157859c8f95e17960f1a972bc7ffc6caf2457132bc227474af2bd1152bc2c2c64af0c53112bc7f4c78af0af3162bc302c68af33e706584915e792e385785c78a15e5f2e30578bc18815e3f523f9798ed8969a5f2f24671bcbc969c4f2f2d971dcbc314c572f1fd319cbc32cc472f08b11ecbc32e415d12d9785668d65e10a6259785858e65e1b9a29979e338c65e1566219784d98fa5e1ca62e9785a98da5e1416269786198ea5e156a2a9784588ca5e1aa2229786e88b002792f0f39164bc945c692f36e7124bc3ba4712f0cb3144bc2acc612f09b3104bc314c7e2f0e53178bc2d4c6e2f178b138bc282c762f0c33158bc292c662f0ab5118bc22c47a2f25a7168bc35446a2f336304214945e159a391787668a45e542e311786298845e1c163e179a0b8b85e1706361786da8985e4b4e3a1784f68c76a542f0acd190bc32cc442f084b1e0bc2ba4582f0eed12d34d05e159a24178fff8e05e17a6281796f38c05e4b4e201787768ff9e15d2) (ReplayFast.packedGroup 6 0xda33160c360c138542c187a29f30611265cc186c185f0ad9836d4106d25330616e274c184649530616920c08b260c7fe489830e253c60c3494601558c18bee8c352d1830f452460c5ffce18317a12860c8354c18317532060c387cfe831f532fa0ccf74de830a8b27a0c35d4ee8309f52ba0c23d4ce8321e323a0c25fcf6830cdf2da0c5f7cd6830ec517ba52d061cb6734184ad94d061d96634185e590d06140e7d418fbd8ff82ba830ecb05155b5061afa4d4185bd9d5062ef655418765995061396454185359e5061bd6594185039a5062ed6494185759c50610365141866d98506110e414185b89f9061e8a5e418bff9b906c7024e4186bb9d9063eb25641bbc09990616c64641b0209e90618125a4186229a9061c8a4a418bc79c9061bee524185f49890613524241864c9f1061e325c4184089b1063f924c4185549d10611d2544185ec991061966444186299e1061b6658418fd99a10614e648418bb99c1061b165041876c8d0fac0830c8d2020dee04ff030be32fc0c3044df030e9927c0ce2cc1d11778185b895e06128a678186a28e3528f0317ff070f5ee06191a3feaadc0c3d14d70317ff1b8952e061b6673818fd994e0613d20b98b1c0c3d14870317ff3ec0c39e41aed5d8190a09b60619ca0a94a6c0d7c04eb030d2f2ac0c26fccb031f7f22c0cff0c74d579818fc6966061daa698186ea9260611220814b8c0c2dc4a3033d8130c0c375483031f8906045fa061d365e819dc982e6add030c012740c5f74ed032dc52b40c2deccd03177b2340c23ecf5030ecb2d40c272cd50317cb2540c2b2ce50308ab2940c37acc5030edb2140c2aecf903081b2e40c336cd90308bb2640c3554e9030e552a40c7d34c90308112240c3494f1030a412c40d0204d1030be92440cd904e1030f192840c3cf4c103176d0756502061d7a7f01864883752be0347013780c287c9e030d1f3b80c5d3cae033de73380c35d474d54701ad809ec062ede7500ad80dd404d60309632580d4c04e6030af51c3a54c061cc6630184b190c06798a7d019a9997406613a0b7ab680c3b749a030d651a885d40617fe55018fff994065ffe450184569e406195a590186319a40614c6490185d39c406132e51018516984061dfe4101852f9f806113e5e0185649b80615ea4e01856c9e802ec0332c52b00cf454cc0308072300c8b4c51197a019b299680618026a0185bc928062fba720186be9480616f662018bbd908063ef67c01847d970061d966c0184e593006179674018be595006159664018555910063f56780184ad96006117668019816920065ad270018666940061482600187869000614c23fff86d089b325fff0bff1bffc7ffc4fff30ff1dffc231c57ff176719ffc255c47ff0d4f1effc233c5bff0e2f1affc5d3c4bff0ac91cffc2bd453ff298d18ffc3c9443ff2dc51f7fc30045dff0b7b1b7fc7dec4dff0ecb1d7fc2f2c55ff0acb197fc26ac45ff0abb1e7fc7eac59ff095b1a7fce4b449ff2d691c7fc3ab451ff224505204c3fe17fe20ff8fff8fdfe7cfe2f7f87a38ddfe16ce277f872b8edfe1c9e2b7f8fa78cdfe139e237f85178f5fe169e2d7f92a48d5fe58e6257f8564884fa72ff0aa516d94a5fe1b2a0e5498bfc3c1442ff0b0d1bf04f9fe15922e7f913f8defa6cff0bff133fc23bc74ff09ff153fc2c7c64ff1f791c3a489fe17fe3c7f8fff8b1fe1bea347f8713891fe102e387f86378a1fe117e307f84cf881fe183e3fbf931f8befe15ea3abe9bdfc2dc44f7f0bff1ddfc7ffc577f39bf19dfc5fc4477f0de71edfc225c5b7f0ee71adfc2bd44b7f0ad91d354e6fe16e229bf85ff8c6fe3ffe21bf955f8fafe10122ebf8be38dafe1d4e26bf949f8371a757f0f251d354aafe747e32bf965f88afe143e3cbf857a8d712597f0c011a5fc2ffc497f393f1c5fc2cdc517f08ef185fc2c7c417f0af51f9fcdc045e7f24e51b9fc2f2c4e7f0dcb1d9fc256c567f302d199fcb5a4467f0a411e9fc29845a7f09e51a9fc26544a7f0d6507564e4fe7c7e293f857a8c4fe74d6213f87928a6327c7f26f1171fc35d46c7f0ad91a93498fe15ea27b49d1fc2ffc547f1fff191fc367c447f085f1e1fc335c587f09af162e4d0fe1e8a243f85ff8e0fe1352283f937a8c0fe1d0a203f84f48ff7e15722fdf86cc8df7e173227df86c18ef7e1622093c95efce9ac67bf0af51ef348f7e17fe3ddf85968b77e1e5a35df86538977e162e39df85bf8a77e798a31df868f8877e3f1e3edf8fbd8bb7e159236df857a89b7e1af23adf85e588a3255bf0d71196fc3d1445bf0acd1e6fc328c59bf17ff1a6fc7ffc49bf231f1c6fcf97c51bf1ffd186fc2ff441bf0dcd1fafc2c2c5ebf088b1bafc314c4ebf0d531dafc23cc56bf0d0b19afc212c46bf0d331eafc2d2c5abf0d0d1aafcbad44abf3a511cafc368c52bf0d0918afc5f0c42bf1fe305e24f97e1e8a2e5f912f8d97e1366265f93ce8e97e16a62a5f84498c97e14961fc2912fc200478bf0d71162fc2b3468bf0ae9122fc3ba470bf2a9f142fc314c60bf0853102fc38cc7f3f0f3317cfc2c2c6f3f094b13cfcc23c773f2eb515cfc3734673f265d11cfc95747b3f3a5116cfc21b46b3f092912cfc29a4733f1fc314cfc2484633f0c4b10cfc22c47d3f0e53174fc374c6d3f0a0b134fc3ad4753f0e090fa84aa7e1002329f86b888a7e1e8a3c9f8bff8b27e3ffe349f85698927e1a16389f84258a27e3f86309f86e28827e74a23f1f86498bc7e1696371f868689c7e1aa63b1f84848ac7e4ec2331f871085e42463f0f451e8fc2b345a3f321f1a8fccabc4a3f3a511c8fc224c523f094b188fc2d2c423f279d1f0fc314c5c3f0d531b0fc3ba44c3f0c0b1d0fc222c543f365d045a4c87e1002221f87a28f07e159a2c1f86518d07e3ffa241f86018e07e17fa281f86e68c07e1616201f84458ffbe15162fef86298dfbe1aa627ef8fa98efbe15a62bef85998cfbe196623ef84798f7be18162def84258d7be1a6625ef85a58e7be2ea629ef85748c7be1dd221ef975a8fbbe74a2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f51869293d46190a775186ca95d4616c66751862691d4615227b5193c096d4616266b5194e092d461492735186dc82da2a6a30c0131a8c3b8486a308113ea8c5e44baa30a4136a8c38449aa30d593aa8c2e84aaa30ca1054a59546180245518fe49e5461952595184749a5461482495187549c546d0c2515186ca9854643ea415187709f94612325e518bc89b9461c220e58a728c3004eca30b712b28c5ffccca30df72328c2fa4f4a32cd52d28c3b84d4a30c992528c2554e4a32afb2928c3214c4a308852128c3654f8a30a412e28c2d8cd8a30c092628c3134bb017451840095146159a64518bff91146187a7851b988961463f926851b4c8921461bee7051bbd0941468b226051868290146507a7f91868797e461b9a6f91851493e4616167791878595e4611166791854591e4618a67b91872996e461aa66b918fa992e4615a67391865994e4610e66391869990e4617667d918ba9976465d6a6d9184f4936461a027591ae30956461b526591858e82ba28b236da13cc8dce84b323208106be5a6461802499186519c6462ffe519184cc986461d7a4191855e9fa46d6225e91b7309ba46163a4e9190409da463f3a5691855d99a461376469185dd9ea4612fe5a9187659aa4617964a9184159ca463fd65291848398a463f964291acd09f24616c65c9185749b2462ec64c9186429d2461d325491866f992461022449185209e2461842589193b09a2461aa6489185a59c24674a2509186d1982469e22409184259fc4648ce5f1186299bc461e660a68a788c7f0cee2317c32b88d0b04ce233eb32388c29a4f6230f0b2d88c394c11656b1184c992c46bac27ca0b988c2b34a6230bff3188c5ffc862352e13e88c3ab4ba2320813688c26b49a230d653a88c3734aa230b0b3288c3c2c8a23088b3c88c2a2cb2230c533488c394c92230d533888c7d4ca2230ad33088c32cc82230bf33f08c3a2cbc23084b3708c22cc9c2308733b08c34ccac230bb33308c2d2c8c2317533d08c3ba4b42308e93508c327494232eb53908c27a4a4230ea93108da384842308a93e08c32a4b8230d0f3608d8f8498230a253a08c2c94a8237ca13208c281c88230e073c08c341cb0230ecb3408c272c902317cb3808c7faca02308db3008c286c802317eb3ff0c7d6cbfc37be137f0c3af49fc30d953bf0c2554afc30ee133f0c24648fc323350bc85ef862ffe5be186fb9af8617d24be19e819cf86193253e187708ab92c7c3080121f0c3004fbc30d712ef0c2ffcdbc317ff26f0c7ffcebc32a5b2af0cb714cbc30b7b22f0c3b2cf3c30acb2cf0c2904d3c30c2124f0c3404e3c34ee128f0c37dcc3c33d0320f0c5f54fdc32ae52f70c7e44ddc309e1100853b86194676e18bff95b86133266e1855e91b8614d27ae185b196b862ec66ae186d192b8619be72e186c18bfdaa5c317ff3170c2aec85c309bb3e70c3b2cb9c30bcb3670c2dec99c309073a70df284a9c32dc53270c2c7489c31f9d3c70c3ba4b1c359a104bf5a386161648e187859c386111650e185459838618a640e187299fd861aa65f618fa99bd8615a64f6186599dd8610e65761869999d86176647618ba99ed861dd25b6184f49ad86163a4b61ae309cd861d7a5361855e98d86dcc2436184c99f58616c65d6185039b586120e4d6186839d5861d96556185e5995862f9645618ff59e58611b65961861d9a586137649618fad9c5868f4251618756985861b2a416186b29f986151a0e54af30c2a8413296e61952d939865b8a766185b19598616f666618bbd919861d967a6184e59698616b66a61855d929863f76726186ca949861d5a6261b680909861aca7c61867187db2b8c317ff3630c37dc98c377a13a30cf40ca8c32a5b3230cb71488c30d5f3c30db684b0c30cbd172e5a18616e2486186489c1864f02506186ac981861cb2406186049fe86128a5fa1848c9be8616c64fa1864682d52ef430b252bd0c264ccf430a932dd051e86110a7ba1860883a62b7430b6335d0c281c9743369d06835ce86157653a184dd98e861d9643a185e59f6863fd65da185f58f872db430b7b26d0ce4742ef575a18bff9568611da65a185e6916868d4279a1874e8387ab3430f4534d0c5ffc93430cb338d0c26cca343279d30d0c314c83430b533f50c224cbd430b0b3750c252c9d430a4b3b50c5f0cad431fc33350cfacc19bd46a1b6509ea868f025aa1856c9aa862fba4aa1a1509ca8614fa52a184c998a86152635dca150d9304f0417ca184c99728615260b62b650c5ffc99430b3d3a50c3cf4a94308bd3250c307489430d5f3c50c37dcb1430b113450c387c91430c013850c5ffca14376213050c27d48143097f3f90c2b64be4317dd3790df8849e430b253b90c264cae430b633390c281c8e4309073d90c341cb6430ecb3590c2f2c964317cb3990c7faca6430dcb3190c5fac86430be93e90c3c64ba430c993690c7f249a430ee13a90c2044aa432ab53290c29048a432eb53c90c3084b24317913490c2b4c92430ed33890c314ca2430d533090c2c2c82432bd113b05f88653c64a20af10c2f2cdc43208b2710c7dec6e217621ad1095886179666218483918864eaa7a2184c982d8ab4430dcb3510c256c60594a218bff9c88613ea522184bf988864eaa422185e59f0861b965c2184ad9b08613764c2196e29d08652665421847d990862f96442185cd96f02f04317ff2c10c25f4d0430b7b2410c7dece04308fb2810c3b2cc0430bcb2010c5f2cff830acb2fe0c29acdf83095b27e0c2e6cef8351c12be0d2f04cf835bc123e0c25fcf78309f5181656f0699826bc1af609c70297830c0139e0c5ffca78309e531e0c2b9487830a413ee0c5f7cbb834cc136e0cb5a49b8309f53ae0c337cab83097f32e0dc7048b8317ff3ce0c35e4b3830b7934e0c5e3c93836ac106875c7062fba6cc0a8e0c3004c3830d7520e0cc0b4fd8309e51eb457b062ffe6ec1981693b061af276c185bc95b0611ea66c18bc791b061a1e7ac1866f96b062fbe6ac18fc18b69a95830ca33960ce944a583) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b89332450526b4927e4985bd979263ef66e498765939261796764985659592615764c48b324c5ffc8c930e1f3d24d2924df115a4986be9a9266f1a4108a524c35d4e49328b32924cb714c4930b7b2124c7decf8930ecb2e24c2f2cd8930acb2624c3004e893333f2d1055126f312644984d291126f9427849850396126120e684987659212617967049872d941262ffe6049b3c49012668a27f898bff97e261c3e6f898bff93e261aee7789bad095e26f36247d0b3c4c5ffc8f130d753dc4d8a24b7133d0d070f5ae261d4a7988a5c4c396ce713095b29c4c3b2cc7130bcb21c4c2aecfb131f7b2ec4c35f4db130edd26c4c3774eb134b410756556261096658985a59162615164988bcc4c2b64a311598985689a62619a23148a4c4c5ffce3130d753b50546261e8a61898bff90626b7027e89a14497a26179a6e8986bb93a261cf27689a18495a2616f666898fbd91a261d967a8985e596a2615966a8984ad92a26c5127289870f94a261aca6d08b144c5ffc68a142898bee9f226d6125c8984769b2261e8a4c898bff9d2261aee5489873c99226fe124489870f9e2261c6a588986be9a22616f648898fbd9c2261d96508985e5982261596408984ad9a302fe1317ff2f84c387cde130e352784d0a84ee130d7d2b84dd684ce130c1d2384c7decf6130d752d84c2f2cb4416b098bff92c261d5a7309855d94c261d96630985bd97422861317ff3e84c3b74ba13345106be5b426a2124d09bed89d4262f425509906a99426132a45098ba99e4263ea65909847a9a42619be490985459c4265eea17dea884c3004c2130d7538185042654b64030bf04c3004bc130b713704c9e049c130d593b04c3024ac130c913304d1e848c130ca905205e8264f020c08ad04c2dc4d4130e452504c3164e41358c106045482617266209b2f8908262f427c098bff970261c3e6c09871a930263f3a74098fbc9502613ea6409b9f891026154a7809a2d8960265b6a680985e5920263ef67009848394026d7e26009875690026efe27ff1879197fc6103a6ff1862193fc673020c7cbbf8c2fecafe3080733f8c3b2c8fe317cb3df8c2b2cb7e30d5b19ee5afc61dba4bf186b2989c2e7e36db129f8ca4ccc7e34cc121f8cb6d4fbe30bcb2ef8c7decdbe30d7d26f8c3b74ebe30ddd2af8c822c1d5965f18bff917c6d3e279f18fce8387ab3e30ebd15c05a7c6f9e249f18fdc9c7c61e8a51f18bff987c61aee41f1843c9fbc618f25ef18bc79bbc61a1e4ef18bff9dbc668a256f18bff99bc61c3e46f184fa9ebc66eba5af185fd9abc6100e4af187659cbc62f9652f1853598bc61ab642f1a6608a232f9e30c012e78c3d14d9e317ff2678c387ce9e30e352a78d69c4c9e30f252278c7f14f1e30e252c78c5de4d1e30d772478c7d64e1e317dd2878c35f4c1e30b7b2078c5decfee31f7b2fb8c3b2cdee309cb27b8c2f2ceee30acb2bb8c2d6ccee30abb23b8c281cf6e30aeb2db8c336cd6e31fbb25b8c256ce6e3417129b8c2f34c6e30d6521b8df6c4fae30d752eb8c8d4cdae374b126b8c2654eae30a412ab8c3304cae30f4122b8c7db4f2e309552cb8c308cd2e30a0324b8c3654e2e308d528b8c2d8cc2e30cbd1b50505c61d5a7e718476979c6eb426e71bc10939c6183a767186ba959c6117a6671844a919c616ca7a7185549b682b4e30f453538c5ffc94e30d773938c7d64a4e30ad93438589c618fa4271a6389f1c61e465c7184519b1c618265db0a638c3004e8e30bfb2a38c201cc8e30ecb2238c5f2cf0e30acb2c38c356ce0616871b7d8921c611da707185e6941c6c9826071bad0901c6f0427fb186ba97ec6bc423aa4b7d8c5f749f630d7d3bd8c2decaf631f7b33d8c3b2c8f630bcb3dd8c2aecb7631ffb35d8c3ab497637db139d8c35d4a76308a331d8c280c876309031e2a5f6c6f3624fd0aed8c280c16c56db1855d936c6451675b18765956c61bba65b185bd835f28b630e3533e85e6c6180259b18bff9a6c615b249b18bee9c6c6ca6251b1bf40986c61afa41b185bd9fac62ef65eb18fbd9bac61d964eb184e59dac6179656b1856599ac614d646b1855d9eac610365ab1866d9aac614764ab18fdd9cac612b652b1875698ac61aca42b1b8589f2c612fe5cb1b2589b2c614824cb184fa9d2c6180254b1af3088d4ac9630ca92258c2044f1631f6d2c58d1e84d1630b552458c280c151970b18566942c62ffe60b1878e902c6f6627f31857497cc61dd26f318fd493cc617527731877695cc62f1e673186fb91cc6108a6b30bd98c32ccb6633d2739185acc62ffe4b318fe49ccc63eda533184fe98cc61786433184259f4c618a65d3184299b4c616164d3192ae9d4c61a1e5531a6608bc9aca6317ff2298c3c4cf2630b932c98df284d263097f2498c281ce26309072898d0f44c2630f1d2098c3b2cfc630bcb2f18c5eecdc6309bb2718c3ab4ec630d652b18dc8c4cc630ae92318c3ba4f4630ba92d18c7f24d4630df72518c3af4d62172318651948c62ffe62318659908c613667c318629970c616a66c3184a5930c6149674318be1950c63f8664318741910c613fa783186d1960c63eda68318bfe920c611520d0eb818c8d4ca06309953018c2a847ad14031876e9ff461bba5fd187569bf4643b60b62a7e8c5ffcefa30e1f2be8c2b648fa167d184fa8b8328fa317dd25e85ef4619165bd1859a9af4616a6080aa5e8c5fa4e7a3745129e8d9744c7a37ca121e8c281cfba309072ee8c3b2cdba30bcb26e8c2deceba309bb2ae8c820414f965d185b891746159a79d1873e9674616f669d18bbd927463ef671d1876594746139661d185e59074615967ed1853597b463ed66ed184f593b461bd676d1860d95b4616b666d1876d91b4615767ad1850396b46150e6ad1840d92b4619b672d184ad94b461d5a62d1904090b46135a7cd186b2973461b9a6cd1858593346111674d18629953461aa664d1856991346196678d18699963465d6a68d1a72892346caa270d1a3d094346181260d1872290346a6a27f51874c97d4612aa) (ReplayFast.packedGroup 6 0x4259971b9f1661d5a5c599e409b16612da4c5985369d16615d254598754991661592445992729e16617965859848d9a16619364859b4cc9c16616c65059855e981661826405984899fe6615ee5f9984d49be66131e4f99918e9de661af25799973085ee2cf330d7523ccce9acf7332e372dccc2ef4d7330ded25ccc8204e7330ead29ccc7fbcc7330a6d21ccc2dd4fb33081f2eccc2b24db3324e526ccc2f2ceb330a5b2accc2f6ccb33083b22ccc3cd4f33371992cccc2d8cd3330b0d24ccc32145e3971998600946661b1a619986099066618ea7e99873a97a661b421fe4b74cd62649d330d753b4cce9acad332e37334cc82048d331fef3d4cc2dd4b533081f354cc2b24953324e5394ccd404a5330bcb314cc39f485330bdb3e4cc20ecb9330edd364cc377499330f353a4cc3ab4a9330b63324cc2fb4893317ed3c4cc363418e958998bee9dc62d1332bdf244cc8204e13309bb284cc2f2cc133096b204ccd4ccfe330af51b8057c661e8a6f19872493c664cc221d2bb8cc3004ae330e7d338cc2dec8e33177b3d8cc23ecb6330ecb358cc272c963317cb398cc29aca6330e1b318cc226c86330b5b3e8cc27ecba330a87368cc216c9a330cdb3a8cc22ecaa333533328cc36548a3336013c8cc2bd4b2335701348cc7fbc92337aa9388cc7edca2330ae9308cc3aa4823372193f0ccb874bc330bed370cde8649c330b633b0cc2c34ac330e55330cc35548c330dc10fb25e86616e25a1985d19a8664d764a199ec08db6ae4330b71290cc2f34c4330e6d210cc3954f8330b0d2e0cc3c34d8330e4d260cc2d8ce8330c092a0cc3514c8330b13220cc7dd4f033245b2c0cc3d0cd0333b33240cc30c47cc170198bff940663f7e6019853f900661a4e7fe9850b97fa6106e6fe985e793fa61cde77e984b795fa6147e67e9a90491fa612fe7be9b39496fa6c7026be9b9f492fa6f7520cdeb9f4c3d14a7d317ff31f4c35d487d353693ef4c3894bbd3371336f4c5ffc9bd36ec93af4c2c74abd30d7732f4c5ffc8bd30e1f3cf4c38d4b3d3208134f4c3a7493d30b9d38f4c2aeca3d30ebb30f4c26ec83d30dbb3f74c2eecbdd30ecb3774c272c9dd30bcb3b74c5f2cadd3082b3374c236c8dd30b7b3d74c33ecb5d30f073574c7f6c95d30dfb3974c25aca5d3175b3174c5f6c85d31fcb3e74c3004b9d30b713674c5ffc99d30d793a74c2de4a9d3178f3274d81a489d30df73c74d67c4b1d30d953474c5f7491d30e7d3874c2af4a1d30b633074c2d0c81d30cdf3fb4c3cd4bed3088337b4c2dd49ed30be33bb4c5f7caed30c8d33b4c30248ed30a313db4c25d4b6d30ee535b4c285496d30a4139b4c204412a9536987a298da62ffe4369bcc49f5a6163a5d6986bb9b5a63eb24d69b1449d5a61802556985b8995a62ffe4569870f9e5a64102596985ce9a5a61576496984dd9c5a6177651698765985a61796416984159f9a617565e6986759b9a63fd64e69874d9d9a616f6566984b5999a617d646698fe59e9a699825a69b4349a9a6a4d24a6985689c9a619a22a34a934d21a4c4d317dd2134c39f4f8d36f292e34c3004d8d317ff2634c37dce8d30be92a34d81a4c8d3178f2234c2264f0d370a92c34c20446f9968699b3c8300290d30c013834c2aa4a0d30e6115ee581a61e8a4069937a9fea613525fa987429bea615d24fa98bee9dea6196657a9873e99ea618a647a9861e92e02f7535b812dd4dbb24d7530b1d25d4deaa4e753080129d4c2b34c75317ff21d4c35dcfb530ae92ed4c3ba4db53628926d4dd684eb534fd12ad4c7ea4cb530eed22d4c21a4f3530ba92cd4c387cd353178f24d4cd984e3530df728d4c8204c353084520d4c3404fd530abb2f54c26ecdd530a292754c3b2ced530bcb2b54c343ccd530e9b2354c25acaa617aa9865996aa613666aa9862992aa616a672a9858594aa6129662a98525962a28553084b1f4e5f2a62fba5ca9868283a62d9531fd32654c28cce9530c532a54c7d4cc9530b0b2254c252cf1530e4b2c54ce9447f0d68a98bee91e8291530be92c605c2a6180250a985b8982a61ce240a984b89fca61c625f2986189fb22de530abd2794c2d8cee530c852b94d68241b49672987a291ca62ffe7b298bd096ca6fb026b2987a292ca62ffe7329b19494ca66e266ec8b194c5ffc86530b1d3e94dc0a4ba530d773694c3d149a530acd3a94c328caa5317ff3294c7d648a5320d53c94c214cb25309533494c5d4c92530c533894c354ca2531f533094c35e482530b793f14c32ccbc5308f33714c212c9c530d333b14c2d2cac530a8b3314c5e3c8c530d0f3d14cbad4b4533a513514d30a4945308033914c5ff4a4530dcd3114c368c84531fa93e14c3614b8530ce93614c5f6417894c2987a29d0a6159a542984e1990a6958244298bc19e0a6140a582986e69a0a646ba48298714833a2e0530c012814c2dc4c05317ff2014c35dcff9320d52fe4c387cdf93085327e4c254cef9317532be4c8204cf930c5323e4c354cf7931f532de4c2aecd79309bb25e4c2eece793084b29e4c2d2cc7930a8b21e4c3b2cfb930bcb2ee4c20acdb933a5126e4d2624eb930bab2ae4c25accb931fcb22e4d3304f3930e712ce4c25c4d3930cdf24e4cfe1ce3930b7528e4c5f7cc393093120e4c28c4fd930a412f64c234418116ec98bff93b26d71276c9a4a495b268a9266c99a2891b262ffe7ac9870f96b26b1926ac9bcc492b261e2672c984d294b26f94262c986bb90b26120e7cc9906a9732617966cc984299332612a674c98ba99532618a664c986a9913263ea678c9aac488a32b1930f453464c5ffc91930ca53864d2e24a1930d773064c8354819308533fa4c254cbe93175337a4c314c9e930d533ba4c7d4cae930d7933a4c2de48e9308f33da4c212cb6930d3335a4c2d2c96930a8b39a4c5e3ca6930d0f31a4cbad486933a513ea4d2624ba930cdf36a4c300c9a934ac13aa4d0524aa930a0532a4ceb741bed45498bff9e5261aee594995e89a526472220d4a4a4d5124e2930ca528a4d8a24c293))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5385a84298e1616c6438585039f6161c0e5d8584839b6161a0e4d8585839d61654b655858765996161396458585e59e6162f96598584159a616177a49858ff59c6161a76518584759861613b6418586e59fa1613765e858bf59ba1616d64e8587569da1617d256859a9999a1612da5284a342c3d14f50b0bbf2d42c7d7cd50b0e791a7752a161dd27285bd2c82ba2a50b0c013142c2dc4850b68a93e42c2264b90b0f193642c2044990b0c093a42c5f14a90b0a413242c7e34890b08913c42c7d34b10b0a493442c7e54910b0da104ea5c2161e3e5f04a842c3774c10b0b0d2042da014fe0b73053b8257c165c026f058bab93c1615ce33d2bb82cb244ae0b7bf93382c2dec8e0b6cb93d82c3b2cb60b0cd53582c2aec960b6d0107565cc168a0a53059a9998c16bc0a430590409f4161a2a5d05855d9b4161d964d05846d9d4161a765505872a9941619aa1f4ca282c29acf20b096b2c82c3b2cd20b0bcb2482c236ce20b09bb2882c3ab4c20b0e6d2082cb084fc0b0cd5072a578166a666e05b102938163e9a7605869d958161676660587659181613967a0586f59681615766a05840d9281617d2720587569481612da3eeab102c2dc4840b1f8d3e02c3354b80b0c093602c2a14980b54053a02d82e41d5954058736990167a824405872a9e016190e58058be582b6ad00b0a072402c241ce00b0b072802ca96cc00b0ecb2002c2f2cfff3082b2ffcc34ecdff30f0727fcc26eceff30b6b2bfcc3ab4cff3353323fccd80c7a817bf9964896fe6190a6bf985bd92fe62ef673f9b65c94fe61d9663f984e590fe63f1a7df9866a977e610b66df9866d937e6110e75f99388957e6eef26258b2fcc2c1c8bf3082b3cfcc2dac6a6559f985bd9a7e6edf249f986129c7e66a6651f98735987e616d641f984e59fbe610565ef987439bbe6160e4ef9964e82d8aedf30d3b2b7cc2deca2f166f98fc695de28df30c1b3d7cc286cb5f30ecb357cc272c95f30d3b397cc39aca5f335331cca58be6453a42f9855d9f3e61d765cf984dd9b3e65c6e4cf987659d3e6139654f985e5993e6144644f985bd9e3e61d0e58f984839a3e61cfa48f986ee9c3e616c650f98bc6983e6678240f986a282c4afef30ca32fbcc5f0cdef31fc327bcc260cde71777986b682f8aaef30b7133bcc5f748ef30e7d3dbcc2decb6f3177b35bcdcce496f30ecb39bcc272ca6f3094d31bcc393486f30a6b3ebcc5dacbaf3081b36bcc216c9af30cdb3abcc3024aaf368a932bcc30448af308853cbcc25b4b2f339411d605a5e640163de6a4bcc20b4e2f3092d042e545e63e9a61798bca839f282f36cb9073e5f9e6b8f25e79a33c9b9e61cfa4e7985bd9d9e6d97256798765999e6161a3320a33cc3b74f4f30ddd2d3cc2d8cd4f30a07253cc381ce4f30ecb293cc272cc4f30a7b213cc276cf8f3209d042e571e617466c79a83c931e6e6727479873e951e61dba6479a0dc911e61d9678798535961e61db668799a99921e6413a7079badc89392a0f353b9303cc3b7480f30e7d3fdcc2decbf7308fb37dcdb2e49f730ecb3bdcc5f2caf730f0d33dcc29ac8f730edb3ddcc22ecb7735ab935dcc3b549773718139dcc7ed46d4153b9a0dc98ee6cb7243b987659f6e67b025db9876d9b6e61e764db9904e9d6e6179655b9873d82172cb730b7122dcd06e4f3730ecb2cdcc29acd3730c5b24dcc3b6ce3730c0928dcc3514c37334411b50506e614f67eb985bd97ae610ba6eb9849693ae6413a76b986ed95ae6618266b98be591ae61a8a7ab984c38b272b5730b71355cc29ac95730c5b395cc3b6ca5730c09315cc8274f30142b9872a9f2e61cfa5cb985868e242d9730b7b265cc23ece9730ecb2a5cc5f2cc9730a6b225cc22eca17178b985b8962e61e1a68b98bca922e6181270b9ae80839f2a17335330fa6582e6157640b987659fce63f365f39846d98962de730dfd06d153ce65c6e7739b99c95ce659022dc4b39cc31f48e73330311205ece6131a0c74ad9cc3004d67309c9259cc2f241e31733985bd94ce645663500b19cc236c86730cdb3e9cc3b2cba7309cb369cc29ac9a730b3b3a9ccd4cc6c0155398600994e61e8a4539b46c9e4e62f4a59398fd29a4e610ca493986329c4e61c5a51398557984e6175e413986d79f8e62f6e5e398fac9b8e69bb24e3986ba9d8e616ea56399d35998e62f5e463985649e8e649ca5a399a809a8e617964a39841d9c8e62fba5239873e988e6187a4239b96c9f0e6d0725c39867b9b0e6198a4c39975a9d0e616225439937a990e69fb24439842c9e0e6126658398729821cad0730c3d241cdcb64e0730cf7281cc2c44c07326f5201cd3f64ffb30ae92fecc32ccdfb328c3075953f661e8a77d9865195f66135267d985d491f661b527bd9874796f664ec26bd9869892f661aa673d9853a94f66176663d9863990f6616967dd99c269776613d26dd98bb18e5829bb36ca93aecdeaa4abb30ae932ecc3ba48bb35cd93cecc5f74b3b371d934ecc2bd493b346d91d355c7661e8a51d98566987661c9241d9975a9fb667d865ed993309bb661a664ed987769db661aa656d9956f99b663fe60b34a36cdf964f5b30cf72d6cc2b24d5b33501256cc39f4e5b30bbd296cc2af4c5b30b63216cc2c34f9b335a106665736610a66cd984a9933662ea674d98629953661aa664d98fa991366109678d985a596366151658a8b46cc3d1491b37f59386cc7d64a1b31fb7306cc84dc81b30d75344c5fd66dd325f59b3cc9bd66d1324f59ab809dd663fde575985de99d661bda4759bd549ed6684b25b59af8c9ad663eea4b59840f9cd6673c253598fdb98d6615d2435987749f5665c3a5d5987369b566f4b24d5985079d566fcb25559857b99566157a455985b19e566161a595998bf9a5661e0e495986439c5661d9651598be59856616b64159856d8a5fafcb308012f2cc9974dcb30da9272cc2c2cecb30d012b2cc314cccb30e41232cc2b4c59a97a598601969664aba6a59858592966111672598629949661aa642a8b12cd58641801) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4695842b9ea561a725a9586689aa561e0a4a9586049ca5616c65295853598a561b1a3ca0a14ac300c98517c9584fe9725616066c958bb192b02992b0d793a4ac2de4a92b0c57324ac215c892b4c293c4ac300cc949589586009a2562f0248958fc09c2561c4e5095a10a98256c94a409585ba9fc5669e65f1584139bc5641024f15855d9dc5613765715876599c5617964715869d9ec56120e5b1586669ac56119a4b1585869cc561b1a0b62a98adf454c62b5d15218ad23942f4d7d15a472833faba2b0c01368acb8dc9a2b24e53a8ac2f2caa2b095b328ad64548a2b17a53c8ac7e94192959159d799a4563f3a4915875b88202e22b0bff288ac7ffcc22b0d61208ac361cfc2b17872f0ac2d1cdc2b0cc7270ac2f1cec2b0a272b0ac3c9ccc2b0aa7230ac269cf42b2e232d0ac271cd42b0a35250ac7e4ce42b0ac9290acdc04c42b20811a62508561e8a7c1585ff970563ffe6c15906a9305610a6741586299505610966415ab72910563f727815873c9605610f26815863c9205646aa70158564940569bca6015b6f290056113e7fe5858f97f96193e6fe5877393f961a3e77e58ba795f96155e67e585f791f961b8e7be5850f96f963eae6be584c792f96141e73e5849a94f966e0263e5927290f96453a7de585e5977963ff6375cb6f2df294cbc94de585ff9d7962f2655e58fc9827facbcb0bff22f2c7ffcf3cb48e52cf2c33fcd3cb09ff24f2c37bce3cb0b9728f2c397cc3cb0dff20f2c5efcfdcb08af2f72c5e9cddcb0eb72772cdc04edcb208113da55b96596666e5b83291b96db4a7ae58bc996b9615926ae585ff92b963ffe72e5a47294b96113e62e5858f90b961dce7ce5868f973962e9e6ce585579339617de74e586e395396143e64e58fab91396126a78e58fbc963966e0268e5914e8919291cb7ca530725c396132a50e599ee894fac1cb0bff2072c7ffcfecb1f792fb2d9d94decb416527b2c217ceecb0a5f2bb2c7e7457196765860091d9616e27b6585ff96d9614a26b65872892d9617e273658bf894d96162e6365844b90d96132e7d6584b89759675426d658fce93596175675658fd59559618d6656587659159617967965841596596140e6965879d92596180e71658666945961e4661659a328228a82cb0c013f32c2dc4bccb0bff3732da9949ccb17813b32c7d84accb0ce13332c2b848ccb0ea73d32c3c04b4cb1f9d13fa5a996b8ca4a658fce9c996531a5265845698996195a426586319f19614c67600ae32c2ffcd8cb0eff2632c2cdce8cb0e2f2a32c23bcc8cb0cbf2232c2dfcf0cb367f2c32cdc04d0cb099d2432c5e741d5970658566941961946606585ff901963ffe7fa5ab5297e9616fa6fa58bbe93e963efa77a586d395e961d2e67a5869791e9615de7ba584df96e963efe6ba5857f92e9618be73a5878f94e96178663a58fc990e96126a7da5856497696163a76a4b6d2c2ffc9b4b1fff3ad2c33fcab4b09ff32d2c37bc8b4b0b973cd2c397cb34b0dff34d2c5efc934b08af38d2c5e9ca34b0eb730d2c327c834b1f933f52c24d4bd4b0ac93752cdc049d4b20813b52d6c9451e556a5aca499a96b9b264a4a352c3334f54b0d3b2d52c3cecd54b0ecb2552c2f2ce54b0acb2952c2aecc54b095b2152c820498917ca585ff972963ffe6ca5869a93296146a085eba52c2b34a94b7f7916805929617fe44a58fff9e29617ce58a5846f9a296159e48a586ef9c2961dbe50a584ef98296153e40a58fe39fc96175e5f25876b9bc963fde4f258fc99dc96126a5725856499c966e02472590409ec9640165b258792898fad64b0ad92a9252c9616d673259df094c9610566325858690c96160e0b62be92c328cba4b17c33692c7f0c9a4b098314605d4961dea79c4aa92dae14ca4b71252292cb88cf24b23032c92c9524d24b2f012492c2bd4e10971259f11944961e8a6125ab12904963eb27e2585bb9789614ce6e25862393896804a7625b31287edaac4b7a25184159896b84a4625bae293f12f44b2b232d12cb88cd44b62252512c2c74e44b0af52912c247cd2f16225ae6290896804a7c25afe2970962fba6c25873e9309616f674258bbd950961d96642584e59109614d678258503960962ed66825857592096103670258443940966a666025a92297912804b0cf53fe2d8be4d2f15fc5bae29bf1615ea5dc4a7e2c5f74ef8b0e7d2be2d0f44cf8b0b7b23e2c5decf78b6cb92de2c3b2cd78b09cb25e2c2534e78b0a6b29e2c5dacc78b0aeb21e2c206cfb8b08872f2257716d2f26dc58bee93716cdf24178bae2c2c34ab8b0e4d32e2c35348b8b69c53fc25e716194659c584d191a12d38b17dd24e2c39f4e38b0b7b28e2c5decc38b08fb20e2c3b2cfd8b09cb2f62c5f2cdd8b0acb2762c29aced8b1f6b2b62c37accd8b0edb2362c2aecf58b0a072d62c206cd58b08bb2562c2fa4e58b0b632962d4a14c58b0d452162cda84f98b354115ef57316c08a6cc5a8229331611fe74c58bee953161cfa64c585bd913162ef678c5847d963161d9668c584e5923162f9670c585659431614d660c58fb5903161bd67f45862d97d161db66f45850393d162ed67745857595d1610366745844391d1611767b459a9996d16bc8a6b45858692d161c9a7345bfc294d16a48a634585b190d1615be7d4585f4975161a8a6d45a942935166d4275458fe495516150665458774915161366794585a99651614966945857a92516178671459a2094516180661458fca90516161e7e45868283262bc8b0b713722db2e49c8b1f8d3b22c5e34ac8b0c093322c2d8c8c8b68a93d22c2214b48b0c113522c2f8c948b0b6d3922ce5049f0152458586989161c9a4245bfc29f11615225c4587229b11618024c458fb59d11613d65445860d991161db644459b509e1161492584593c09a11617aa484586d09c1161c3a7350a822c230c4405604587a2901161cf22202bfc2c2dc4bf0b0f0d37c2c39349f0b78b93bc2c3024af0b33c133c2cc3048f0b0ed53dc2ca4ccb70b0e153f3c5ae16197a4b85879e9ce161d7a) (ReplayFast.packedGroup 6 0x488d848f9c236138e5700a846c2ffcc11b1fff2046c5e84fe1b650d2f86c3974de1b08a72786c345cee1b0e372b86c20bcce1b0b6f2386c2cfcf61b0d7f2d86c5dfcd61b179f2586c7e4ce61b09352986c2b24c61b23032186cb8dcfa1b24e52e86c247cda1b20812686c2f2cea1b2db52a86c3c946365650dbf7a91436b41a1fb6bc86c24d47be5590d86009a43616e2490d961e9c4362f12510d86d2984361812410d86899f83611a25e0d95ae82932dc1b0ddd2706c2c341ca9760d860095836b3120b70b306dd2942f85460d855d9e8361d960baaad06df294d41b0af52506c2ffce41b57f52906d0834c41b1f930fbb5083617fe7c0d8733970363eee6c0d8fff9303612ee740d843b95036176e640d852391036e01a780d8bb7960361dde680d9a39920365c6e3c80b806c5ddca01b08f73006cb8dc801b24e53ffac2f2cbfeb0dcb37fac256c9feb17973bfac8204e1c957f584d299fd6154a47f587339efd63ffe5bf5843b9afd62f6e4bf585ff9cfd6176e53f5a1fa98fd6197e7df4a1fac25dcdbe97df585ff977d63eee6df58523937d62f2e75f59a99957d614d665f584b5917d61d9679f585e5967d616f669f584dd927d6a3ea71f5847b907d2a3eb095d30fac35741cf941f590408b6cafdeb0f452f7ac7d64ddeb7115277ac8354edeb08532b7ac254ccdeb1753237ac314cf5eb0d532d7ac7d4cd5eb0cb3257ac23cce5eb084b297ac34ccc5eb0b4b217ac2a2cf9eb73b52e7ac2b24d9eb0c01267ac3d14e9eb0bff2a7ad85d4c9eb0f13227ac3294f1eb1f932c7ac364cd1eb0e93247ad3794e1eb0aff287ac3bfcc1eb0ea7207ac225cfeeb0b372fbac38bcdeeb08ef27bac22fceeeb0cbf2bbac2dfcceeb0b6323bac39e4f6eb59492dbad5a94d6eb2eb525bac281ce6eb090729bac2c1cc6eb0ecb21bac2f2cfaeb082b2ebac2eacdaeb0dcb26bac2daceaeb09712abac39c4caeb70a922bac213cf2eb64a52cbac2dd4d2eb429524bac20fce2eb088f28bac24c449b9617585ff905d63ffe7e75a5da979d6113e6e75858f939d61e3e7675860f959d61dce6675868f919d62e9e7a758557969d617de6a7586e3929d6143e72758fab949d6126a6275a10a909d65d6a7c759272971d617966c7586e5931d63f567475b23a951d6d5ca0c9eb23ac3d1488eb0e793c3ace944b0eb5949343ad01d490eb0d79383ac2de4a0eb098f303ad1254141d407584b89fed61ce25fb5b2529bed618024fb585ba9ded6103e57b5849899ed61a6247b585209eed6131e5bb585689aed6852a0a0ea5dadf294c76973b586ba94ed65c024214b1dac3004876b0f453edac2ffcbb6b1fff36dad82d49b6b0aff3adac3bfcab6b0ea732dac225c8b6b0b373cdac38bcb36b08ef34dac22fc936b0cbf38dac2dfca36b085f30dad0854836b2eb53f5acb8dcbd6b24e5375ac2f2c9d6b0dcb3b5ac7eacad6b095b335ad31248d6b0b1d3d5adc2d4b56b0e79355ace944956b44b5395ada1a4a56b0e71315ad9294856b0b753e5ac20fcb96b0931365ac34c4996b0a413a5ac213ca96b0ad1325ad0a54111d44b585ff9e2d61af258b585bc9a2d6109e48b5a24a8223ae16b0bff285ad239413fd60b58fff902d6b46a7f3584cf97cd61b3e6f358fcf93cd618be7735852f95cd61bce6735866b91cd6119e7b3584d796cd6842a6b35975a92cd6a66a7335a4728397aa66b0f45319ac39e4866b3a513e9ad6524ba6b64a5369ac7ffc9a6b0b753a9ac3a7caa6b6935329ac35e48a6b0b793c9ac363cb26b429507075a4d616e2493594c69c4d641025135855d984d61376413587659f8d617965e3585d59b8d61a764e3584b59d8d612e256358738998d6199a463585189e8d611123680ad1ac3004d46b0b71251adef54e46b0841291ac3104c46b0a51211ac3944f86b0bf12e1ac5fc4d86b0b17261ac265ce86b08712a1ac2eacc86b1fab221ac21acf06b0ecb2c1ac2f2cd06b17cb241ac2aece06b0a07281ac3cecc06b1f7b201ac356cffab20812feac3334dfab08cd27eac2654efab0b0d2beac2154cfab0b6323eac384c18f97bd5860096f561e8a6bd5b96a92f56115a73d5865694f5616fa63d5863190f5614c67dd585d3977561d7e6dd5a10a937565d6a75d5b2529575695aa65d5873c9175674a279d5aca49675616ea69d5861f9275698aa71d585e5947561b9661d58fd5907568daa7ed5b43497b561ce26ed5849893b561a6276d5852095b56189e66d585689ab528dab0d793d6ac2de4b5ab0c4f356ad0a54191d4ad5a472837fae5ab6555296adc554c5ab08c7216ac255cf9ab0d4f2e6ac373cd9ab0c2f266ac34bce9ab42152a6acbad4c9ab64a5226ad6354f1ab48e5045756356180268d587a2923561cf270d59d2894356b29260d585ba903561d9e7f55b6aa97d56531a6f55904093d561576775585dd95d561d966755841591d5617567b55872d96d561a766b558fe592d5612e27355873894d56119a6355849890d5610ea7d558520975562f820c94b6aac35e49aab0b793aaac2a3caaab429504075955616e2455586069e556124e59558feb9a55614de4955879f91a92e2ab0f4528aad4c54c2ab08c320aac39e4fcab77952f2ac2cb4dcab0f2d272ac329cecab0d3f2b2ac7dfcccab4215232acbad4f4ab3a512d2ad6524d4ab64a5252ac2dd4e4ab1fdf292ad3154c4ab0bcb212ad6154f8ab0d792e2ac2de4d8ab4f950fc75315616e2745584b5951561e766455866691156119a785587868820ab0ab0c01342ac372c90ab1fab382ada1a4a0ab0e71302ac24c480ab0d313fcac2904bf2b1f8f37cac2b449f2b429507875de5618025795ac4a99e565c6e479592729ee5617965b958fd59ae561e364b9584ad9ce561df65395a28a98e561802439585b89f65675e65d95858e9b656173a4d9590409d656139255958be4996562fae4595845b9e656842a5995975a9a65674a24995a64a9c65612e25195873898656c94a419585ba9fa5613ae5e9585189ba561a624e95933c9da5618ae5695be4a99a56852a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe99218ec2044fa3b0a412e8ec3b44da3b09310438534761802751d85b89547612e2651d8738914761462791d8498964764cf2691d852092476aa72711d846894476732a611d944e83022823b0c013f0ec2e74bc3b0e9d370ec2b649c3b581d3b0ec9394ac3b6fed330ec2f2c8c3b09c93d0ec3204b43b0eab350ec7eac943b17dd390edb074a43b5b39310eda2a4843b0e253e0ec3414b83b0ed104b85b0763fd64c1d840d9d0761d96541d84e59907614d6441d85039e07616763600ac0ec3004d03b1781240ec7e04e03b1fc7280ec8204c03b0b75200ec2aecffdb09bb2ff6d5c54104d6fed860093fb65c6e77ed927295fb61d5a67ed85e591fb62f4a7bed8fd296fb612b60c94b5f6c2dc497db09f939f6c37e4a7db17f931f6c255c87db0d4f3ef6c2cbcbbdb174f36f6c82049bdb0abb3af6c3b2cabdb0ceb32f6c7fac8bdb0e9b3cf6c2b64b3db0da534f6c2de493db17dd38f6c3264a3db0f1930f6c204483db096d05545fbb616e25eedbc769bbb613f24eed85fc9dbb6165e56ed8fd199bb615b246ed85679ebb6b9b25aedbd549abb615d24aed87749cbb63f9252edbd2c98bb6101e42ed85bc9f3b64c225ced84cd9b3b61b364ced84e59d3b6179654ed858d993b6766a44ed8536834e2f1db0c012c76c2dc4d1db576d2476c2104e1db0c412876c2944c1db0e512076c265cfedb08712fb6c2eacdedb0ecb27b6c2aeceedb2081077355db6ba5a676d8baa91db6b8da7b6d845696db6195a6b6d847e92db61dfa736d85d394db6113e636d86ef90db69e9a7d6db654975b6b9b26d6dbd54935b616f2756d969a955b615d2656d8774915b6119a796db8ec965b63f92696dbf2c925b63fee716d866c945b61a0a616d869c905b61a367e6d858d979b61d966e6d84e5939b61596766d8535959b61c76666d8bd5919b613367a6db434969b6b21a0e70b536c300494db4c553936c2f2ca4db0dcb3136c7eac84db68693e36d45d41ce15c6d86009b1b616e24c6dac569d1b6173a546d874e991b6eb5a446d8bc09e1b63f02586d84709a1b619c2486d8fe39c1b64102506db654981b6b9b2406dbd549feb615765fad875d9beb613764fad85749deb61dd257ad876599eb6139647ad85e59eeb61d525badb8ec9aeb6fcb24bad869d9ceb6143653ad848398eb61c8e43ad84669f6b6199a5dad866c9b6b61cb24dad87098a602eb5b0c012ad6cb8dccb5b24e522d6c2f2cf35b1fab2cd6c256cd35b71ad24d6d14541d5971ad8566946b61dae61adb654906b6b9b27eadbd5497ab615d26ead877493ab6e3b276adbd2c95ab6fcb266ad842b91ab63f2e7aad85bc96ab619b26aad873892ab612e272ad866894ab6a95a62ad84da90ab61a627cad862b972b678ce6cad93bb932b61b9a74adbde88ab7aa95b17dd3256c3414895b744d3c56cac84b67158ad85579a2b61b8e48ad8fab9c2b63fde50ad9272982b6d95240adae6c9fcb6f5525f2d85e59bcb615d24f2d87749dcb61b96572d8fd599cb6e3b2472dbd2c9ecb6fcb25b2d85079acb615ee4b2d85bc9ccb619b2532d873898cb612e2432dbfac9f4b67c92760cae96d7734da5b7acd2696d78b4ea5b0dc72a96c7fbcca5b17ef2296cd404f25b6ca92c96d7364d25b7aa92496c2ba4e25b0ee92896dc764c25b7e592096c2bdcfc5b0cd92cf8578b618026e2d85b8938b6985a762d8bc0958b63ec2662d8fe3918b641027a2dae6c968b6f5526a2d855d928b615d2722d8774948b61d96622d8fe4908b6f4b27c2d8ff5970b6128e6c2d856c9f2a2985b0c013a16c2dc4a85b2e373216c9394885b20813c16c2f2cb05b0dc93416c3b5c905b0ad73816c7eaca05b6ca93016d7364805b7aa93fe6ce654bf9b46f937e6c2ba49f9b0ee93be6c34ecaf9b71d933e6de9648f9b7e593de6c3b2cb79b085735e6c7e5c979b328139e6c29aca79b0b7931e6c3364879b09713ee6c9e0444a15dcd85b89b736115a4dcd86569d73611fa55cd877e99736174e45cd844f9e7361bbe59cd8baf9a7369e9a49cdbd549c73616f251cd969a987361dd241cd84669fb36199a5ecd8fe49bb363f1a4ecd87869db36181256cd853599b361d9646cd868d9c132f59b0c012d66c5e94d59b1fa52566c2194e59b0ec72966d72341b5d62cd873390b3611ee7ccd8bdb97336176e6ccd852393ce2999b0f453a66c35d4a99b0af53266c3bd4899b1f753c66ca5ecb19b09c73466c7edc919b75253866d1d34a19b1fb93066c2de4819b0f1f3fa6c327cbe9b1fef37a6d5d34141d4f4d86ef9dd36191e574dae6c99d36f5524a84a3a6dd494f69b174f2da6c3d14d69b089f25a6c3b9ce69b0f1f29a6c2abcc69b0dc721a6c7d5cfa9b1fef2ea6c207cda9b0c9f26a6c39e4ea9b5cd92aa6deaa4ca9b0ae922a6c3ba4f29b6a4d2ca6c7f24d29b7a5924a6c2bdce29b0a0f28a6c3364c29b7a4d20a6c5d54fc9b68d92f26c281cdc9b0e072726c3b2cec9b09cb2b26c7faccc9b0d052326da2a4e8997a4db59285fbab49b0ebd073e5a93617524a4d86d49c9364cba524d93b0989361616424d86a99f13618a65c4d85a59b13610964c4d9d289f492e89b0b712a26c266cc89b093b2226c3694f09b09452c26c3914d09b0c092426c29349649704d8682834e2a09b7e8d3026c32b4809b0a633fc6c2e9cbf1b099737c6c28b49f1b578d3bc6c2bd4113d578dbdc699e3615b23652a3c6d3804113d7b8d85b896e3616f26b8d96e292e3616f6738d8bbd94e363ef6638d847d90e361d967d8d84e59763617966d8d8be59363614d6758d8555956363f56658d84ad916361176798d846696636199a698d8786926361812718d8bc49463610e2618d8768906365ad2089ebf46dea34bd1b08c73746c5d9c9d1b09573b46c353cad1b468d3346ca7fc2e9d468d857a85d3af51b428d2d46c361cd51b0d172546c96fce51b0d752946c2bd4c51b0ad934bc50a36527e7c8d856c92232b91b39953646c34ec991b0b3b3a46c3b2ca91b09cb3246c3b6c891b0a073c46c336cb11b6e0d3446c90d46701) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a0384b09c80e987a085ca901de00cc40717672101c255cf8070b2f2e01d1a34d807668d2601c5d3ce8070c012a01c3984c8070a612201ca88441017803b4019600e610662ccb401d9ff4900708173801c5f5ca0070ebf3001dfff480070d753a925fff65c6e5ffd92729bff617964ffd86e59dff612b657fda1528307acffb0c0123fec2dc4f7fb0b912dfede3f4d7fb084125fec2944e7fb0e5129fec265cc7fb088121fec2604fbfb2f552efec96fcdbfb7cfd26fec31c4ebfb0f252afec3894cbfb0b7922fec5f74f3fb4efd2cfec2584d3fb208124fec2aece3fb09bb28fec3b2cc3fb0bcb20fec33acfdfb0d3b2f7ec2decddfb0907297e53bf6145676fd871595bf6125666fd876591bf613967afd85e596bf6140e6afd857592bf61e7672fd8fbd94bf6827a62fd866690bf6bc7a0e7cbe7ec2e44b9fb0bab367ec21ac99fb0ecb3a7ec5f2ca9fb0abb327ec34ac89fb208104b05e3f69cfa58fd86569a3f616fa48fd847e9c3f61dfa50fd8516983f6ef1a5b7ca07ec2dc4fefb0a7b2fbec39ecdefb0ecb27bec2f2ceefb0a6b2bbec3ceccefb08cd23bec3334f6fb1f8d1a3c56df68f1a6b7d858e92df6c6fa737d86ff94df63f3a089eb1bec300486fb0f453ebec39e4bafb089f36bec39849afb0a613abec2904aafb0ddf32bec2b2c8afb0dcb3cbec3b2cb2fb0bcb34bec346c92fb4c5538bec30fca2fb0b7530bedeaa482fb4f4d3f3ec3ba4bcfb0b79373ec7f24e0994e7d86009d9f6f07a567db11e999f6e672467d971b9e9f649ca5a7db60e9a9f617964a7d86e59c9f61256527d8755989f63f56427d864d9f1f612b65c7d85ed9b1f610764c7db85e9d1f61cc2547da152991f61392447d86e49e1f61792587d8be49a1f6116e487dbc5e9c1f6c0fa507da45e8e9aac0fb0f45203ec2454ff7b0f152fdec7e74df7b0eb727dec39e4ef7b56bd2bdec7e5ccf7b0ad923dec5f74f77b47a12ddec3c64d77b3eeb25dec39f4e77b0e2529dec5f14c77b0d0521dec3b44fb7b0f352edec3b5cdb7b0c7126dec2744eb7b7ebd2adec2d8ccb7b0c1322dec384cf37b17b92cdec31d4d37b0c5724dec275ce37b09a928dec3a14c37b1f8320dec2dd47f397ebd85b897af6140e6ebd933c93af61d9676bd8bc48bf52ad7b0b71335ec33648d7b17dd3d5ed1e84b57b0f19355ec39f4957b0e25395ec5f14a57b0d05315ec2af4857b54bd3e5ec3b44b97b2ef9365ec99e4997b0c713a5ec5e24119954bd85de992f6157a44bd94c090672f17b0ad92c5ec5f74d17b3eeb264e522f61e4a2af2b85edc8f4a17b26f1305ec3d14817b229d3f9ed38f4be7b0f1f379ec327c9e7b0e793b9ec2b64ae7b0b71339ed54e48e7b0a073d9ec381cb67b2679359ec3b2c967b09cb399ec3bc4a67b0d3b319ec2334867b0b8d3e9ec207cba7b1fef369ec2dd49a7b3e753a9ece784aa7b7aa9329ec2ba48a7b0ee93c9ede964b27b7e59349ec283c927b0af7389ec2de4a27b0d053a26584f61bda0dbca09ec3004fc7b0cc120f6578f6161a6e3d918e82d8a9c7b39953b1ec34ecac7b0ecb331ec37ac8c7b7e2d3d1ec2fa4b47b0ad927ee5a8f616c64a3d8bc68da82e47b0c01291ec2e44b079623d86ba908f615ea7c3d877a970f63eea6c3d8bd8950f2987b097b3a1ec20ac1655543d87a2990f61e3e434ca21ec2b6457bd783d858e8e4fab07b0c81341ec360412c1483d84539c0f61a2e503d871b980f6105e403d85b79ff762efe630cafeec3c9448c96fdd914e8b7129fbb17dd3beec39f4afbb0ded33eec90d48fbb5205170e5ef76a09a5bdd858e9af76abba4bdd84539cf761a2e53dd871b98f76105e43dd85b79f7762efe5ddd91819b7765c6e4ddd90408247aebbb0b0d1ea055776999a65dda0ee9177616fa79dd86d3967761d2e69dd845b927761a5e71dd8577947765c6e61dd904083c7a83bb7add3f6ec3584bdbb0d87376ec5e1c9dbb0b473b6ec331cadbb09a7336ecb8dc8dbb208104e35eb76acba5addb96e9ab762f4e4add8fce8371ae5bb44dd296ec255cc5bb0d4f216ec2cbcf9bb08af2e6ec8a74d9bb1f79266ec2aece9bb0ecb2a6ec3a6cc9bb0ad913085137616e278ddb9ae9637611fa68dd867e92376132e70dd86ff943763ef260dd85919037617f67f5d8ffd97d76180e6f5d876593d761796775d841595d7614d6675d879d91d7618d67b5d846696d76199a6b5d873892d762f123478b9aec3004a6bb0b7131aed957486bb08413eaec3104babb0a5136aec39449abb0b973aaec21c4aabb460d114e595765c6e455db8ae9e5763f3a595d85ce9a5761d3a495d875b9bfb2e2bb0aaf28aec7d5cfcb9615d8604905764cf27294bf2ec8a74193d5e5d86009b97616e24e5d84b89d976c3920e70ab2ec3d14ccbb08c3232ed8b34f4bb1f592d2ec39e4d4bb6c5d252ec389ce4bb0817292ec5f5cc4bb0dcf212ec31bcf8bb0ebf2e2ecb8dc4bed6c5d86009317616e2745dbf7695176d7da645db94e91176115a785d86569617619fa685d857e92176174e705d84cb94176113e605d86ef9017616ea7f9d861f97e7698aa6f9d85e593e761b96779d8fd595e7612b6679d841d91e76953a7b9d8bee96e76cd3a6b9d864a92e761dca739d852094e76833a639d878690e76a33a7d9d86049767614d66d9d86b5936761d96759d8be59567611b6659d869d916763eb6799d8466966761b2a699d843a9267612aa719d8760821c2a33b0b8d30cec28c41ce9419d86669fa761a765e9d859d9ba761d964e9d84e59da7616b6569d866d8a5facd3b0c01234ec2d94f53b0a152d4ec2904d53b093104ba52a7611ca7b38b94ec3004a53b0b71314edd274853b08413e4ec3104b93b0a51364ec3944fed94c9d921a839f2e93b411d2a4ec371cc93b7339224ec9394f13b6c1d2c4ec2f2cd13b0dcb244ec3aace13b1fab284ec39ecc13b4979204ec2abcfe3b1fef2f8ec2dd4de3b081f278ec2b64ee3b0c012b8ed3474ce3b0e25238ec2de4f63b17dd2d8ec39f4d63b0ded258ec2174e63b096d298eda2a4c63b) (ReplayFast.packedGroup 6 0x4fe387659df8e2f9657e3853599f8e117647e39a9982332f7c70f452df1c2ffcd7c717ff25f1d278ce7c70b5929f1c7d64c7c76de321f1c2dfcfbc7087f2ef1c7e4ccd856de385ff9378e3eee75e38bff9578ea9c60d76b2f1c29f48bc70b7b3cf1c3b2cb3c70a0734f1df284e03149e385ff9c78e2ffe51e3bb719878e131a41e3843f9fb8e18fe5ee3b7649bb8e1c3e4ee3ab5188202edc70bff2b71c5ffccdc764e32371c3574f5c70b5d2d71c2dfcd5c7087f2571c7e4ce5c70d1f2971c2394c5c70ed52171c3b6cf9c730c12e71c3b2cd9c70f4917ea5338e798a74e3a9809ab0aa9c71f93279c5938e17fe44e38bff9e38ec34658e3863f9a38e94c648e3b5319c38e11ca50e3b2b19838e134a40e387499fd8e1b265f6385b19bd8e140e4f6387039dd8e120e5763876599d8e1396476385e59ed8e1cb65b63869d9ad8e13b64b638fed9cd8e17b6536384dd98d8e112a436391a99f58e2e9a5d6385ca9b58e1d5a4d63879a9d58e1daa5563840e92a72cac7516322b1c9394f2c70bcb2cb1c372cd2c7095b24b1c2f6ce2c7083b2d315458e6a66616387a49058e14d67e6387359798e12d66e6393e09398e1d96766384e59598e17966663872d9198e3fb67a6385ed9698e8f460e94b531c2ffc163d4a63858e9c98e9746526385e69898e1cda4263a3119f18eac465c63862e9b18e11ca4c63bfd19d18e6a66546387a49918e14d6446387359e18e12d6586393e09a18e1d96486384e59c18e17965063872d9818e3fb6406385ed99e8aff4724e52fd1c2f2cdf470dcb27d1c256cef470bdb2bd1c20eccf470c9523d1c3004f7470f352dd1c29d4d74708a11f1452e8e8c4673a3971b94e8eac4663a3875690e8e14ba7da385f69768eb3466da39a999368e1cd675a384b59568e139665a385e59168e3fb679a385ed9468ab34724e534d1c2f2c93470bdb38d1c20eca3470f35254e5868e2ffe41a3b3919fa8e89465ea3b5519ba8e1aee4ea3bad09da8e1d5a56a384dd99a8e179646a384839ea8ef9425aa3856c9c062d5471f932551dcce4e5472e372951c3ab4c5470de52151c3cf4f9470bed2e51d328cd9470aa515c05328e49ca74a385e59528e17b664a3841d8913289476ec93c51c7e4cb14773393451cb8dc91473a6b3851c3ab4a1470aa53051c209481470f3d3f91ce654be470c7d3791c34ec9e470ddd3b91c3b2cae476739199059c8e1dba4723ae919ec8e3f265b23b99c9ac8efa464b23b1919cc8e74d65323855289bc2c647096d2191ccd04fb857d23866c96932ba4717ff3691dbb249a470b9d070f5d48e17fe55238bff9948e3ffe45238bd09e48eca1a5923843f9a48e18fe4923873f9c48e164e5123870b9848e186e41238be79f88e12de5e23871f9b88ece520b9ea711c3174ec470bcd052e5588e14f666239159903f28c470bff3d11c3294b44709a53511c3a4c94470d933911d2c94a4470b633111c281c84470e073e11c241cb8470ecb3611c272c98470bcb3a11c2eaca8470d3b3211c7f6c88470dcb3c11c2f6cb04709df3411d736490471f773811c3004a0470b713011c2ffc8047174d3fe1c3c34bf8709df37e1c3cd49f870c093be1deaa4af870ee933e1c2ba48f877a593de1c28c4b787088f35e1c29d497870c7139e1c2f9449b953c384319fd0ac78708db21e1cc944c6717dc385359770e1bd66dc39a999370e17d275c3b60e9e2f2ab870acd32e1c214c8b8709533ce1c5d4cb3870c5334e1c354c93871f5338e1c32cca387084b30e1c2d2c83870a8b3f61c2ba4bd873a513761c5f0c9d871fc33b61c3bb4ad872c6706e659b0ea3ea46c38fba9eb0e131a5ac385649ab0e59ba08faa561c218ce5870c633fa154b0e2eee62c384bb9fd0a85870cb33e61cf49c91855cc384299b30e12a64cc38ba99d30e18a654c386a99930e3ea644c384259e30e169658c385459a30e74a2660ca461c26cce187279d2861c2d4cc1870b832061c292c2f857f43856496d0abe870b7137a1c2ffc9e8717ff3ba1c2024ae870b2733a1c329c8e870ea73da1c2b249a855b438fff9ad0e9a864b4384cf9cd0e2f3e5343862f98d0e14be43438be39f50e1bce5d43866b9b50e119e2c3ea6a1c24d4ea877bdd2aa1d20f4ca87764322a1c3584f2870d872ca1c5e1cd2870b4724a1c331ce28709a728a1cb88cc2872e3720a1c9394fc870bcb2f21c372cdc87095b2721d0a94138d764387a29590e8c8666438fac9600a8c870c013d21c2dc4b48761833521c5e0494871f813921c2384a4870ce13121c2b8484871ff13e21c389cb8870da73621c2e9c98870f013a21c3a04a8870a473221cf38c888725bf3c21c2e44b0870b1d3421dfe0c908717a73821c8a74a0871f9d3021c2aec80875d4104b05fe0e1e8a5f83873c9be0e1b8e4f8390409de0e1e2a5783ac0e99e0e15764783875d9ee0e13765b838fe39ae0ef5524b8391539ce0eb9b25383876598e0e1396438385e59f60e15d25d8387749b60e11b64d83850d9d60e120e558387549960ee3b24583bf2c9e60e40965983b7069a60e1c8e4983843e9c60e16c6518384a282962c3070c0120c1d480cfd0717a52f41c7e94dd0708652741c2ab4ed070ce72b41c353ccd070c6f2341c2bbcf5070eef2d41c2a04d5070b812541c7f34e5070e2d2941c5edcc50778832141d720cf9070d75221e5720e17226c8392729320e74d6748385e59520e1e4a648384959120e531a0960bc41c2dc4b1070f453441c2e4491070b1d3841de80ca1075c8d3041dcce4810724e53f81c2f2cbe07092b3781c25849e071f9d3b81c37bcae070e793381c2b648e0717dd3d81d54e4b6070e7d3581c281c96070e073981c99e4a6070ecb3181c272c86070ef13e81c236cba070d3b3681c286c9a070d7b3a81c2554aa0708cd3281c21348a070c493c81c2124b2070b8d3481c2ebc9207613d3881c5ebca2070b753081deaa482075cd93f01c2ba4bc070ee93701c3aa49c077a593b01c2964ac070c0f3301c34648c070b793a265e80e17225a03857a9a80e1dea)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cb2cf9d570cd3e7413324f9c29ace3e70c1b28f9c22ecc3e75fe320f9cd4ccfde70ccd2f79c3c34dde70edf2779c3024ede722a72b79deaa4cde70c492379c2124f5e70ee92d79c2ba4d5e709592579dc764e5e77e5905fb54bced9e662f3bfa190bce143e7cf38564973ce15ea6554b679c2dc499e717f13fa15d3ce163a54f3a561993cec1e644f3850f9e3ce1a3e58f386e39a3ce1dce48f38ba79c3ce7bce50f385528f8fac1e70b712079c3d14fee74c732fb9dd404dee70d5d27b9c5d74eee70e632bb9c258ccee70ca723b9c2c5cf6e70ad92db9cf314d6e7530125b9c5ddce6e74d8129b9c2decc6e708fb21b9c7d64fae72bd12eb9c7f14dae70af526b9c3b2ceae717cb2ab9c2c2ccae70f0b22b9c222cf2e74ce32cb9c29acd2e70c1b24b9c22ece2e70c5328b9c394cc2e70d5320b9c3334fce70ad32f39c23ccdce70bf32739c21ccece70d332b39c2ecccce70b4b2339c3c34f4e72eb52d39ce944d4e70c092539c2124e4e709592939c2fdcc4e723df2139c2c44f8e70b792e39c3a14d8e737270787531ce16be4932ba39c2ffca8e717ff3239c7ffc88e717553c39d41ccb0e717c73439c2c9c90e70ea73839c7e4cbe85507385ff981ce2ffe40738fff9fecee7665fb386cf9bece173e4fb38fcf9dece10be57b3852f99ece1bce47b3866b9eece119e5bb384d79aece186a4bb38fc98e172e7670b7129d9c2ffcc76717ff21d9df0ccfb6755b32ed9c5fc4db670e1726d9c2c5ceb675cb3044b556ce180265b385ff916ce2ffe79b3b559966ce2f4a69b38432926ce1a9e71b38537946ce12de61b38bb7906ce11de7eb3877797ace3f266eb3855793ace15b276b38bee95ace15ea66b3b99c91acec7867ab3bd6696acecbf242b8b559c2ffc956717ff3959db2cca5671fd73159c30dc856709373e59c2cdcb9671f933fa15b2ce17fe4cb3bf199d2ceee6654b3877f992ce1c5e44b3865f9e2ce9e667432ac59c3004d1671f4d2459c34ece1670b3b2859c3b2cc16709cb2059c2b2cfe670cdb2f99c2904de67081105aa53cce15ea6a62bb99c2dc4ae671f933399d64cc8e670c0d3d99c2834b6670e0d3599c358c96670f3f3999c36fca6670df13199c287c86670ad93e99c5f74ba676e813699c82049a670abb3a99c3b2caa6708db3299c34ec8a670e553c99c345416995933b8999a4ce185e7f42a499c2c745ffd7133a9e1944cee8666133b592904ce15ea0d1ebf19c2ffcbc6717ff3719c21fc9c670c7f3b19c39fcac6717cf3319c38fc8c676ee33d19c3d14b46717ff3519dae2494676ec93919c5d64a4670df73119c3af4846717dd32f15f0ce17fe5c338bff9b0ce3faa4c33841a831fae8670bff2a19def8cc86742132219d5b4cf0670ca52c19c3a94d06709a52419d474ce0671f932819c3a4cc0670d932019c20fcffa70b632fe9c281cdfa7090727e9c2c1cefa70ecb2be9c2f2ccfa7082b23e9c2eacf7a70e5b2de9c372cd7a709bb25e9c2dace7a77a5329e9c3d14c7a70bff21e9c2c74fba75cc32ee9da98cdba71f7726e9c7d64eba70bff2ae9da1a4cba759d322e9c223cf3a7674d04ef5674e180269d3bb069274e15a271d39be6839c2a3a70bff30e9c5ffc83a70c7f3f69df34cbda717bd3769c7ef49da77ca13b69d0f441c3d56d385ff99b4e2ffe46d3a6699eb4e18fe5ad3be699ab4ec5a64ad384dd9cb4e179652d3848396a8ac5a717ff2169c82041c3d7cd387a29734edd926cd38fac9d78a99a70f453a69c2ffca9a764133269d8f0c89a746f93c69cb8dcb1a740933469c20fc91a750d33869c7d643eed50d3b7299834e154a40d384129fd4e124a5f5387929bd4ed83a4f5392729dd4e732a575385e599d4e1a76475386e59ed4e1d565b5384ad9ad4e1df64b5387659cd4e1bd65353850398d4ef4a64353b5319f54e11b25d5385f49b54e4af24d53969a9d54ed2a655538fee9954e12da4553854c9e54e18225953840883b42d2a70ead24a9d794ce2a70ded28a9c2fb4c2a76a3d20a9c2c34fca7083d178e5794e5a6a0882b729d694c9ca70ac93b29c9394aca70bcb3329c372c8ca7095b3d29d3124d4c55a5385ff9a94e163a4a53ae619c94e15925253b60e9894e49ca42539cca9f14e17965c53869d9b14e16764c5386e59d14e1dd6545387659914e1396445385359e14e1bd65853876d9a14e140e48538bb59c14e110e50538fbb9814e17fe4053ae499fe4ea3265f938bfb9be4e17d24f93a9c99de4e16c657938bf199e4e8586479387749ee4e15d25b93bf2c9ae4e4cba4b93975a9ce4e7d82088aa9c9c3004c7270b7121c9c2c34fb270c852ec9dd774db27083d26c9cfbaceb270c992ac9c3ab4cb27589322c9c2704f32717ed2cc9c37b4d3270c0924c9c2904e327089105ea5464e8326619385869aa4a83270b633f49c5f8cbd2709453749c26f49d2742c33b49da8f4ad270ae93349c2fb48d270ea93d49c3ab4b5271fdd3f045aa4e16e24a9386429ca4eebba5293875698a4eb126429386f69f24e3fda7a08ae49c2dc4d9271f8d2649c5e34e9270c092a49c2d8cc9270a852249c3c34f12775dd2c49c3044d127083d2449c3a24e1270e992849c2f8cc1273feb1c595024eda267f13856c97c4e74d66f13909b93c4e962677139a9995c4e8a266713853591c4e17467b13865e96c4eb8f26b138765967e2962759f13989ce654a6270d3b3189c3b2c86277dc33e89c5f74ba27096d37095b44e3f1a4d138bc69d44e5b8a5513856c9944e9c26451386929e44e6a66591385359a44e16d6491387659c44e1056511387839844e160e411385b19f84e1bba5e13baee9b84e51220e7ca709c2dc4ec2759f12b09db074cc2739952309c99e4f4270d3b2d09c2d8cd4270ecb2509c29ace4270deb2909c3214c42748a906045084e17fe7c138bff9704e16fe6c13843f9304e3f267413b2099504e15b251f4b209c2dc488270b7b3c09c23ecb0275fe33409c3b2c902717cb3809c7e34a0270a6b3009c22ec80270c093ff1cd4cc69d15fe385bd9bf8e11f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e372975dcce4c5d74ddd2175c2b64f9d72db32e75d2e24d9d70d7d2675c25f4e9d728dd2a75cde4cc9d73eab048f513ae159a78eb8651963ae17fe68eb8bff923aeeed670eb84e6943ae1d4660eb864b903ae137e7f6b8fbf97dae15fe6f6b853f93daea11a5cb2bbb5c2ffcaed717ff33b5c7ffc8ed75a6b3db5c23e4b6d70d4735b5c3d1c96d7096739b5c2d9ca6d70e5731b5c293c86d70e4f3eb5c7d3cbad709cf36b5c2f3c9ad71fcf3ab5c28bcaad7092f32b5c7e4c8ad709353cb5d05acb2d7666b34b5c2b6492d73a6b38b5c35d4a2d70ad930b5da264d2f1416b8bd09f9aeccd65e6bbc869b9ae154a4e6b87929d9ae4a92566b993a82d3accd70b4f2335c8204f4d72549171b569ae17fe6a6b8bff929ae3ffe726bb7d5949ae174a626b8563909ae11ce7c6b85ab971ae129e6c6b8757931ae10de746b8737951ae1ade646b8fb7911ae19de786b8fc9961ae126a686b9780921ae5c6e706b8564941ae49ca606b85e5901ae1b967fab84ad97eae854a0caeb7d5c2ffc9f5717ff3bd5c7ffcaf5749ab33d5c31448f570b873dd5c7e9cb7570d6735d5c7d9c975709e739d5c7f9ca7570a1731d5c245c87570f173ed5c2a5cbb571f9336d5c24d49b572b233ad5cb8dcab570ae732d5c82048b57550d3cd5da6acb3570aa532255a6ae83ea20a8a4d5c3d14e35762ab28d5dbaacc3570d7520d5d412cfd570e792f55d1aac4fc16eab87a293aae2ffe76aba95595aae1cf266ab86bb91aae17fe7aab8fbb96aae3f2652c2b555c2dc495570c0d3955c2834169952abb6559412ac55717ff2155c5e84f957650d2e55c349cea456cab85ff932ae2ffe74ab8fff952ae889664abafa5912ae1dfe78ab8753962ae112e68ab859b922ae1c5e70ab8477942ae197e60ab85bf902ae18fe7f2b842f97caecc566f2b865293cae134a772b86c995cae1d26672b85b191cae140e7b2b848396cae160e6b2b876592cae1796732b841594cae1956632b85d590cae1a767d2b86e5974ae16d66d2baa95934ae107e752bbfa5914aaaa570bff3295c2dd413bd452b85ff9e4aec256592b87869a4ae163e492bb4349c4aebcba512bace98dea2c2570c012095c2dc4fc570bff2f15c5d34dc570b8d2715c3024ec570b1f2b15ddf2cd0d1662ba065918ae5c6e7a2b8564968ae49ca6a2bb60e928ae1796722b86e5948ae3f56622b84ad908ae17b67c2b841d970ae1cf66c2b965f930ae9c46742b8600950ae16e2642b85ff910ae1e6a782b84ef960ae16ea682b841f920aee796702bb434940aef796602bb3e5900ae199a7fcb869d97f2e1d966fcb853593f2e181277cbaf2e95f2e11a237ccb3e5c2c348f970f0d3f655ef2e14625bcb85c69af2e14ea4bcb87728f682e7970c0129e5c3c94c7970e2521e5d7b2cfb970b0d2ee5c3c34db977ecb26e5c28c4eb97519d2ae5c2e34cb970a7522e5cd504f3970bed2ce5c3b94d397091524e5c3ab4e3970a4128e5c21c4c3970c6d20e5c3b041d317ecbb0ae82dc2bd970c013765c2dc49d970ccd3b65c34ecad970b3b3365c3b2c8d9709cb3d65c29acb597176b3565d932c95970c093965c3044a5972f9d3165c3a2485970a413e65c2ac4b9970db13665c3b94999709753a65c3254a9970bed129f5932e146244cba8ce9e32e171a58cb85f69a32e14ea48cb87569c32e142a50cb87729832e18da58b2a065c2ffcfe970a35058f57d2e2ffe6f4b8fff93d2ef296774b843f95d2e1cfe674b859391d2e1c2e7b4b861b96d2e2f9e6b4b84b792d2e1c7e734b85cf94d2e2ffe634baaa590d2ef9427d4b84839752e17966d4b84dd9352e1c3e754b90409c62aaa970f4532a5c5ffc8a976ad329945e52e3ffe594b8fc99a52ef896494b87319c52e12c6514b86539852e162e414b8fcf9f92e126a5e4baa099b92e16f64e4b87659d92e14d6564b9a999992eb496464b8fef9e92e16ea0edead25c2dc4d4970b7b2525c23ece4975fe32925c3b2cc49717cb2125c2e3445d17c4b8fff9712efe866c4b860b9312e1b7e744b86cf9512e126a42f2b225cbe4c49c9444b85ff9e12e2ffe584b85139a12e1a4e484b87939c12eb9660aa6a825c2ffcc09717ff2025c7ffcff175b8b2fc5c3584df170d8727c5c5e1cef170b472bc5c331ccf170bc723c5c289cf7175615069356e2e1e8a6b8b85ff92e2e2ffe738b8fff94e2eea46638bba3990e2efd167d8b843f9762e18fe6d8b873f9362e164e758b870b9562e186e658b8be79162e12de798b871f9662e173e698ba3c09262e9dc6618ab8c5c3d14a31717ff30c5dae248317371324a45fa2e17fe5e8b8fff9ba2eae164e8b86529da2e134a568b8fc999a2e1d26468b86c99ea2e1dfe5a8b87539aa2e112e4a8b859b9ca2e1c5e528b847798a2e197e428b85bf9f22e10be5c8b85b19b22e140e4c8b84839d22e160e548b87659922e1796448b84159e22e1756588b86e59a22e16d6488bb5319c22ef94a508b857a9822e1e8a408b85ff9fc2e3eee5f0b8fac9bc2eee164f0b858e8b6d2ee1755c33ae955c2e1e8a670b85ff91c2e3ffe7b0baff996c2e1dfe6b0b875392c2e112e730b859b94c2e1c5e630b847790c2e197e7d0b85bf9742e10be6d0b8fbb9342e3eb2750b85649542ed4c6650b857a9142e17fe790bbe529642e5c6e690b92729242e1796710b86e59442e3f56610b84ad9042e13be7e0b91539782eb4166e0b975a9382e1c66760ba6249582e18a6660b858e9182e19667a0bb8ec82ba2b4170c013505c2ffc94173e7f3905c2c74a4177aa93105d73648417674d3e05c3ba4b8170ae93605c223c98177e593a05c3414a8170b793205c5fdc881775d33c05da1a4b01708d93405c39ac90170cd13805c2b44a01709cb3005c29048017744d3ff9c2984d4d95ff38fff9bfceafe64ff386cf9dfce3f3e6342abf9c24d4cfe774f323f9c2dc4f7e70f452df9d2b0cd7e752f325f9c3574e7e7175d29f9c398cc7e7096321f9c329cfbe70b172ef9c2b64dbe751f526f9c5ddcebe70b7b2af9c23eccbe71f5922f9c3b2cf3e7) (ReplayFast.packedGroup 5 0x48db8fdf9c36e14fe50db86939836e164e40db850b9fd6e1c2e5f5b861b9bd6e179e4f5b8be79dd6e1cde595aabadc2ffcceb70aff23adc7dbcf6b70d7f31ad56d6e17fe6b5b8bff92d6ed236735b84ff94d6ee8b6097eb1adc2ffc86b717ff3eadd256cbab70c7f36adc349c9ab70b273aadc285caab70e1732adc30dc8ab70bcf3cadc5f3cb2b7096f34adc28fca411495b85ff9c56ee8b6515b87539856e112e415b859b9f96e1c5e5e5b84779b96e17fe4e5b858f9d96ef94a565b971b9996ed0ca465bad2d9e96e114a525aad2dc9394d4b70bcb252dc372ce4b7095b26245496e17fe625b858f9096ef94a7c5b867a9716e1592644ab62dc2fec98b72fb30ffd5d16e3ffe545bb48d9916e8f36445b84ae9e16e1aba585b87319a16e12c6485b86539c16e162e505b8fcf9816e19fe405b849a9fe6edf365f9b877a9de6adf370aa527cddc2e46a65779b8fbc95e6ed236679bb5328347a8f37739b3dcdc7e9cb7370e5735cdc2d5c97371fd73fa15ce6ebb36539b863198e6e152e439b84979f66e19de7f42aecdc7ffcdb37459b26cdc367ceb3709e72acdc7d3ccb370eaf3fa15166ed236799b849a9666ee636699ba14d9266e18a2719b85c39466e1ace619b8fb39066e3fce7e9b86cb97a6e5c6e6e9b914e93a6e72fe769b927295a6e1796669b877d91a6e3ff67a9b923296a6e1e4a6a9b8bbc92a6e6f26729b9f9e94a6e51ba629b85e6880aa8537691b3e4dd126cb9370ba5364dc2b1c993708e73a4dc253ca937086f324dd946c13dd449bb48d9e26e9136589b87979a26e2f7e7f42a44dd3c6ce13708f9284dc3d1cc1370b67204dc393cfe3709cf328d57c6ee6726f1b971b9bf729e377f433b8dc29bcae376aab338dc34ec8e3708bb3d8dc3b2cb63717cb358dc2aec963708fb37ee5cc6ed236531ba18d98c6e1dea17bea18dda46cfa3731c32e8dda46cda3739c3268dda46cea377f432a8dc3bd413dd651b971b9146e453a791b9d359646e154a5fdcb48dc328c92370bff388dc5ffca2371fff308dc230c8237601b3f0dc37d4bc3709a3370dc389c9c3717e73b0dc205cac370dd7330dc5f5c8c370dcf3d0dc7ebcb4370c6f350dc28fc94370d3f390dc22fca4370ebf310dc267c8437508d3e0dc7e4cb8370935360dde06c98370b593a0dc2a94a8370e77320ddfff488370d753ce25e06ea036581b86ba9a06e1e8a481b93b19c06ef38a0e76a80dc84dc183d601b85ff9006e2ffe7feb8fff97faed3d66feb876493fae3f0e77eb843395fae14ae67eb86ab91fae11ae7beb85eb96fae106e6beb851b92fae1a6e73eb879b94fae3f2663eb849a90fae7c467deb971b977aee67279eab6f5c2a949bd724e53af5c2f2cabd70dcb32f5c256c8bd777f50bab5e7ae5b8a59eb904085d5ad3d70bff24f5c5ffce3d71fff28f5d13acc3d70e5d20f5c229cfdd70d172f75c38dcddd7082f2775c2dbcedd70b3f2b75c35fccdd7177f2375c7efcf5d7179f2d75c7e4cd5d709352575c8c0ce5d7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2f012b9dc9524a119673b8fff91cee2f3e7b3b84f396cee11ae6b3b8fa792cee1d5e650cb99dc2ffca6770a97319dc3cdc8677092f3e9dc33bcba770eff369dd4234e8b54d3bbf1d9d4ee2f42553ba49d994eef876453b8ff39e4ee17ae593b84e79a4ee10de508ca49dc3974e2770917289dc28dcc2771fcf209dc35bcca197e3b85ff978eeec766e3b851b938eee8b60b7ebb1dc2ffcac77691b331dd48ec8c770ec93d1dc7e1cb4770867351dc295c94770d57391dc2f5ce9b5523b85ff988eee8b6423b865f9ab6af8770bff2e1dd90ecd8770f17261dc34dce8770a2f2a1dc7dbca119643b849a910eef3b6783bbeed960eea7b6683babed920eeffb6703ba7ed940ee11f2603b86b3900ee129e508cbfedc3144bfb70b6737edc239ca1194fdb971b9df6ed8b67bdaabedc2e94cfb71f6723edc393ca1197bdbb48d96f6ee0d66bdba6ed92f6e1b2e73db879794232a7b70b8731edc3d1c87b70ac728465f76e3f4e5ddb872b9b76e16ae508ca6edc8a74ebb7397f2aedc9394cbb70bcb22edc3becf53579dbb48d9676e1d9269db8fc39276e10ce71db852b9476e1aae61db855b9076e5c6e7edbb62d97b6e453a6edbb6f593b6e72fe76db946e95b6e6f2666db9b5291b6e41167adb85e596b6e1df65a9ab56dc2ffc95b717ff396dda46ca5b744db316dc3b2485b71f873e6dc219cb9b70a57366dc355c99b708373a6dc34dca9b70ab7326dc24d4be3544db8bff9e36eb6b658dbabad9a36ee8b6) (ReplayFast.packedGroup 3 0xbff2dddc5ffcd7776dbb25ddda6ece77708f929ddc359cc7770a5721ddc253cfb7717cf2edddb4ec1c5d6dbb85ff936ee2ffe75bb8ff3956ee17ae65bb84e7916ee10de79bb871f966eeda760cbeb4ddc2ffc937717ff38ddc7ffca377691b30dddf2ec83771fbf3f5dc21fcbd770c7f375dc29fc9d770e7f3b5dc349cad770b27335dc285c8d770e173d5dc20dcb5770c37355dc2f3c95770e6f395dc25bca5770a3f315dc2e7c8577520904bf5f2eee6765cbba85d9b2eec9764cbb8fff9d2ee11ae54bbb85d9f8eac9770bff225dc7ffcf177745b2c5dd6d6cd177085f245dc3bd4fc7570bbb48d8870aa177691b305dc5e848177673b3f9dd34ecbe774f3b379dc870cee754f3bb48d8c70aee77)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x587b863f9a1ee14fe487b873f9c1ee1a4e507b8593981ee142e407b870b9feee106e5fbb861b9beee179e4fbb8be79deee1cde57bb84b799eee147e47bb871f98aeaf777) (ReplayFast.packedGroup 0 0x5c7b85ff9b1ee2ffe4c7b8fff9d1eed236547bbddd991ee9bca447b8fdf9e1ee10fe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 4 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125)) (b8 : f 8 = true) (b36 : f 36 = false) (b76 : f 76 = true) (b84 : f 84 = false) (b86 : f 86 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b113 : f 113 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 72, 153, 168, 173, 193, 212, 227, 251] := by
    by_contra hno
    have : (neg 8 ||| pos 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 72 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 227 ||| 2 ^ 251).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h72, h153, h168, h173, h193, h212, h227, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b76 b84 b86 b96 b106 b113 b125
