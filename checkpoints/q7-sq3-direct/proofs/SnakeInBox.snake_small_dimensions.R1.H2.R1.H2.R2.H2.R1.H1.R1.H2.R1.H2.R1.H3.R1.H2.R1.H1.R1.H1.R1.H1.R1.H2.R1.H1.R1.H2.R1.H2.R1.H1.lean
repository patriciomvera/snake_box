import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 11545476112387) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 113809185431687)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 26939175854093) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 17044108140551) (leaf 47830433718279)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 1253401))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 127548389367904913555996806)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57728185999399))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))))) (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128104984289447)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 130303739125925) (leaf 130304812884139)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 103915996881045))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239))) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259970569))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59928551710733)) (.fork (leaf 51132458639373) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871693) (leaf 139035177109791426989342916)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751)))) (.fork (.fork (leaf 131406606508239) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 53331750395921)))) (.fork (.fork (leaf 53331750363153) (.fork (leaf 132505178595533) (leaf 132505178595529))) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 64327672045637) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470319253) (leaf 134704738771093)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (leaf 65427317907527) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 135804250415303)) (.fork (leaf 135804250415255) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116164759) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010313297) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630956))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107217)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4506093) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 116559775957036))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffdb0da8b4a0200214a50a5485cc47ff03ffdb0da8c9b067d96380b7b088170254812a812ac0e6e039c03aac1d5c077a077b01e040f040784078503c390f1007892df9a297c143e0a1b050f15cb41dce8ef24777a1df913cd48b6b0dadbe20773a180420dc5be62df5add66616c14a51ffed8172c36a33ed0d8414a50a6211c14d7e899e8294a14a91ffed86d464d833ecb1c009e609a815952984410010a52852a42e623ff81ffed86d6c7016e8514f40a7b029f029f80e880e8b03b103b1c1df607c407c583eb81f5e07da07db03ee90fbc0fbe040502e7cb76c079144f3041b812953d760a52d86d450f8180420dc052947ffb61b519f6055e46b321ad11ad48d060685834381a5c0da6036201b44238337fa08f885294655a3ff8b0dadb7f4243014440a240a2603a083a181d7c07ca07cb81f391f3e5b89450f814a51ffed86d467d8252aa49c14a91e3e89e60294a3ffd1294052947ffb61b519f752ba0a528ffe07ffb605cb0da8cfb2d8903fdc0ff80e9f03a803b6c0edc0f0f07cf01fc81fcc0fef03fc01fb1b48c8a5e052f8287c14360a1e2884a3cb90f828f6e4467814a50a548b9a47ffb61b519360cfb2c7001570b66e8539029d029a814dc47cb42c201a091a0c0d8605cba16c4169e1a610d340d87411ce44f94a80929187a1a0dcf437521b600db80e0a03901663d134e5b15050ba2fac306414a517348fff6c36a326c19f658e002c2141390d048d0606c302e59172e8b7702d882d3c34c208e70bb23287d1b9e86e8437521b600db406dc071781c580e405b150306217d817d616861734854c05e785948655b605cb1225afe4307019781d34074e076b01db01e160f9a07f903f59b456052947ffb6380129405849e330cab6c0b96b3918ac0cba03a883a981dbc077003c501f441fe60fda4294a14a91ffed8172c36a33ecb5b01ed846cf234181a5c11c12c5916b8513cc21ad1e5f052947ffb605cb0da8cfb10d683ffdb1c054c01e5f05294295361b5b1c00a1f050d828781e5e87c26d5a0f6f823e214a50a548cab6c0b961b5b1c05a9645ad02d6c0e940e97076781da41e0c0f9607ef81fd00fd2dab3450f8286c143c079443df21ed113cd520e0a52852a47ffb61b519f65aaa44ed02798af361e520a528fff44a5014a50b988fff6c36a326c19f605c946c321b11a9e00d06068581a080d6806d002c20fff695856a000a52852a47ffb61b5b1c05a8443a103afc0ec2077c07cd81f48b48c8a5f050f81e4113cd5302b4fa8752076f84d42cbd423e9091c0ea70200a14a50a548fff6c36a326c19f65a46452f8287cae5a5a694413010c80e6c0e9e073b23a3d13cc0b0aa9cd04004294a3ffdb0da8c9b067d96380b4ac5a5b4407839ac1d360e8e483755c4ac70165e908a80ed72c5007588200a14a517348fff6c0b961b519f604ac04ad0256c1cde0756075781e180f00d969ad8d13500200211f11ffc58c52d15210c81cd60e6f03a103a581d360e9f43a90201811fc58b20747214a51ffed86d464d833ecb1c05a2c02c255c4ac56d86dac704c2487ff16600b446873903be03c1cb2f43c3e1ffc58172cd601d400edc0f9e07f301fe00fd88ffe2c5901f99b42a58cf1e5d5a1344ed59548294a14a91ffc58e02caa213b80f588f4745a7869a034fe93cb0d30967f514de0534051d1272589f2844c0238952086e7c10051734d8e02cef367bc09a884c404c382efd1054854c05e7021f8119d2c9a0802852a45cd363800968096a0a131671910548bbf453582738156e08e6227ca215d3c18373e080288fa429522e69b1c059cb425a025a8b38c882a45dfa29ac0a4c08e605f5054040920d4bd44659b958200b638009a8d9ba44c3a1f68200a2e69b1c004b404b50509810548bbf455b8225c11cc0bea3491040145cd3638009a889bb42620261c1bee8bbf4415236dc0a9808ce06df0420832b36244b34e8666074f597aa1849668c1cec0790b2f50401447d214a913cc59924435810d810dc048e0294a3ffdb0da8c9b067d963800b084ebfa891597a47ffa1612aef410051734d8e02cc282efd1316064c050ba135911d450520802d8e0025b031ec9492135a0cac8ffe0332033281d4e07fc4200a14a517348fff6c0b961b519f6594e42560256812b60eaf03c303c580f00d96924ff8efe829523ffdb0da8b4a2cb12279893701dd20a52d86d458516564b2a88a1b050f03bcda78a1de20a5284ee077723bad0c34cdd20a528fff6c36a33ec0b084ebfa09d052a45cd21959b1e4593543170317818be06302c9cb56541ffed86d45a5014a51ffed86d467d9638016145548ab23052947ffb61b519f7564e0a528fff6c36a33ecb246d92e24ff8fcb87ffb61b516940b0a0294a3ffdb0da8c9b067d963800b09517a0a52852a47ffb61b519f659102c679646913cd631a0a528fff6c36a33ecb1c00b4a265683c99a6128580a9630ace0294a14a91ffed86d464d833ecb1c058f844ed02798b202106e05a502c2aa30c14a5b0da8a1f0294a3ffdb0da8cfb05a5152caa59c14a51ffed86d464d833ec169556c20a52852a47ffb61b519360cfb076d01dc4b19e075944f302d2820dc55b00294a3ffdb0da8cfba6550b9a47ff014f0177c0e8a076303be81f1407d807db81f701f768fbf03f004d400a54c695b19b0fff64dbd86d8294a3ffdb0da8c9b067d82d28a90b56ca93fe3c9a0800847c47ff1605c08a80906039b01d581d7e0ec603b403b5c1db68edf0403811f80eccd8a02c58875885675895ac36b628898484a3f0300841b80a528fff6c0b961b519f609de02188be3069c352321ffe8b4ab0db052a47ffb61b513cc0b4a0294a3ffdb0da8c9b067d841ba984414a51ffed86d467dd4848294a19591ffe85ac066703a580e98076803b501e081e0e07ca07d781f640fe007f107f503fac1294052a47ffb61b5b0f089e624db8f2a8294a3ffdb0da8c9b067d82d28a96ed30942c002c18aa061f920a528fff6c0a03ff8b02e585407fb81ff00ea00edb03b703c381e1e07ce07cf03ee81f7607f207f303fbc0ff007ec47fd22d5826a12a520ab8583007d301ff81fdc07f607fd81dc80ff40ff603f083e9c0fc40ee603c603aa81e2e584109a8571c8266014a50a548fff6c0b825280b0843094218827780b440b4607a5a13c893788ace23bccb2382953605c0d02581a2468a12a40eac0ef703be03bec1e0c0f0b03c301e281e2c078045ab0cdfc927a495c460b1246c3ba414a51ffe8f0794a70fff42c502d1ec09439bc129525fe0a528ffe07ffb5f6919ee0cfb0298014c814cc4bb4264415884992e57f743ab01df01df60f07078581e181e1e878a078b01e3166fe5375460b4a8187ff15f70afe6cb2a1fdf106e2bf435224995c47c5259a95234965e4c8903f11268eb11c3ff81fee07fc076d81db81f3c0fba07dd81fc81fcc0ffa42d54a4e87ff127143fc411f10a528cab47ff03ffdaf588486028881448144c0741074303af80ec0077a077b81f101f1407ca07cb81f300f9c8f9f03e815ebd1936094a02c2014a9af6c5493078fa2798af6e8acea20b528f1f1d0529429535cb4143e0f8e478fa279a922414a51ffe894a992f047c4655a3ff8af1a8b5a05ad81d281d9e0781078303eb81fbc07f247f3814a51ffe894aaf35106e92410fff659aa17251b0c86c446830342c0d0406c6035a03ffd663e05849ed5052947ff15aed14bc0a5f2bbc03fdc0ff80e9f03a803b6c0edc0f0e078783e781f740fbb07f303fbc0ff054bfac690529429522e690cacd75f45dd8177818ac062e062f0317c0c600664066501d481d4e0edf03b881e241f7c0ff224db2287c0f3089e6aa910529429521959ae908cce074b01d300ed0076a078381f640fe007f107f512949ae5a0c9b050f81f911e5489e6287621602a81c14a50a54d6d42b6d95ce50c1c0e9a03a703b580ed80fb703fd2287c1e5689e6ab5f572d2b9b01dcab96414a51ffe8a1f2b9621cd81d8c0ede076521612b4942b3a67d55c990e840ef607c581f44a97f3372ae360ffb25da13220ac420ff603f081f881dcc41d62b0707998294a14a90b988a1f2b86a2eac0ea20ea603b803efc1fe60f2f44f3041ba79a410010a54d7004204810c81cd60e8a074d81ce913cc106e2886a2b3a947d5bf51e140fb6a97f052a6b7721600adec89e603c883b9ea5fd5bc50a780e8b076394a903c8d4c1c1614077ea97f052a47ffb5b8ca97e8738075703be81dce89e627b4b540e2f1414a91ffe853c074583b1c0f2289e62adc4f698254839bc0eac0efb078581e28a97e1e3208028b9a464d93220ac4247c54256025680eac077c077d83c2c0f0c078aad8b4cfa1dfd052a47ffa157083e6c30902c2017f00ee8d62044f355ad8294a3ffd12940400423e23ff8ad1e840a040b01150120c073603ab03afc1d8c0768076b03b5c1db68ede076f932b91936106e2952a2b38ad2484cc2b4c814a513bc04311df6217f298fc14a913b4053902188efb10bf83ac9a5cb052a43ac2279a8f1414a90b988ffe2ad6159b5175605d603a883a980ee0078a03e883efc1fe60ff76597a7b611b3c86d046830342c0d04106e2b39b59d513cd59d2a6121a3c1e5f566e298483cbd0a5289de76c109da767104004295217311ffc0fff6b20a205c095204aa04ab039b80e700eae077b03be80f040784078503c3999108c9b2b2883b9d13cc508a42c002c1ca9ee1dfa09985647298381df9086256482a81a27686f8e133a3598ef460b00052a47ffa2c1c0efccc2eaa070ffe2afd92ed0ac42563103b703c3c1f3c0fba07dd83f981fde07f807fd216a894e51faeac56877c077d83c1c1e165625abf94b2a23e29322499b84a522b1222c2ab0c532b43f452944a1d81e661cdf25feac388efb07859302077f52ca88f8a4c89260407e8ab0592ca8938a497f23e293224a91a07e22b0710c243ccc14a91ffe89e6a96b0401429522e690958095a073783bec1e16078603c6357f1a6ea89e6060b1446c4d5532b477f414a90b988cab47ff03ffd193655d742ea01838183c0610074d01d380ed80f0b07cd03edc0fe00fef668703f29abc484cc04f30161279a414a91e56aa572796421c87ff03a1c0ec2077c03e303e6ca6323e7a0800847c47ff157050812043204330219c1cd60e6f03a103a281d2c0e9b074fa41b8a21a8ace24b7014a90e7489e6a51f040042e623ff8ab5c8a7a053d83ed81f74906eab6f0b07ab67052a6a73b53c10c024d6aaa061f520f8c0faa45855503883750ecaac80fffa88c89aa829522e690cac8ffe05dd8177818ac062e062f0317c0c600664066501d481d4e077103c483ef81fe407fc64db35651ab2484f21e954c261f9f49ff1f9f0b0a2abe558f82c250ef8200a14a51ffec30902c201e619d7e504e47a5213b80c340f5b4d612391d1c9486d806db836bc0ded18520bf8557921848798aaa781ee10a528fff6ab6216109d7e504e47a5213b80c340f5b4310d4078294a3ffd0b084ebf27390fff4a09c8fdb427702d3c92ea8f5b46e7a1b601c140e2f273303e19640c86d04368a342c1a1c06c406b502e590ac28b77054f859e87ffa16109ce40fdb47a52259c169f26c20a528a5e050f828781436079843dc23e19aa5c85fc07ffb07cc0b080fdb68272233c0d048d0606c302e59172e8b7702d88239c169e4a4a167f052a6a901542daa3a8daf436ca14d80a7006d8036d01c081c1609ff6308850a84c5011c87dbc48860a54d50b46d7a1b651b6c86d8036d036dc1b9e070203848382c1bb410de1993a14d01494119a66c704014a0c220a91bd6846604b581b681c0c1402080085296a77a205c0e700eae077d01e08a9ee8a1f0773a41ba84553cac1ffe8584298483b9d35980431777b05fca9d354e6429e03a2c1d8e0fff6a5aa22587ffa16129c1c47482af410051734d4bb42a0015040e8c076403ec814a520dc54c9287793afc0facd04e427701e791e9e861a05a781884a80e157503142391d215886d802e1011319dfc14a514bc0a1e050d941390f6487bc5bc794f143eb41612876441b87ff7413a112e04c813ad54b443a601da8a96c43091e550fff42c253098837545eaa40d3a8aa438fff87ffa16109ed3518e08f88cab47ffa1448144c074103b001de81dee0f8a03e601f40992e8c9b2a4d83e3999f40b072a49d10b8294a2b38a92c8a1f29220f1faa4983c7d20dd4a3e0a5289de0a63a9b844dae9a4d0d5947c51dcd2f1817cc246926ff42e690bbd26da0b045311927d0ace05834c22a91fce3f836c3149823e214a50b988cab47ffa1a091a0e8d0a4687aee141a0c0684068581a200d580d8606cd036780d8406d4036489818671806524328a2eb97ca03e4a03208c2e46374326ca7d6079829f1130887934100511f485294295350f910d60436043703a78a8a689e6a87f54404294acd10a890bffb275fa1d25143c0a1b073f342b43a0414a5a09c873c452f013b8a6e48e7b4d3b33098294b4fa873b42e690cacd3e2430903098184e0614076d150cca7d2542d1faf0529429522798a7ca8796450fd3118294b4fac0f2cd4072a1194139a8180f464277150107abc14a51ffe8682675fa341814bc068e06c302e59172e8b7702d8925d51b9e86e8436c01b681c4c071202bf215c9110e043808a10529682723d1909dc53fa1eaf052a453b0f09486f410053c208e47472521b601b6e0daf037b048858c2426be0a54c97545a78373d0dd09fb4036c01b680c508dfa06fb014d80a7004ea44d318548294a287e9714de3c0a52d04e452f50ef82952279892e61e5a0a52852a69db22978143e0a1e050d94f350eb28eba43af22798a7a2152168272ffec169e3b3a1b9ecc2c436c038d9984c5104a61249d0478f34efd0bf841f30793a233c169e08e70aba85d913736f2d67724bffd5ffd8ce801e4e90de24d8925d5201ef2d6a74e852a697101d6513cc537242fe0cc251c6cce72036c03b391b9e0b4f2a433ffc937353a569711441a9b934c240bf852e229cb2f910204ea26b1f58038d91c7686d806dd8373c1b754e1e0a52cebf27390fff41e348f275f0c2186809dc0f1b45a7818842aea06285e3f538682d49a24886f0391d7846392a08028b9a695114dc9095204ac04ad01d580ef80efb078394dcda6ea8b0aa6e943090ee9511b13574c221dfd040145cd34d290a780a7f02a081d181d8c0764077d01f180fb007d929b1930887d542c289d7e535f297107928294afff4a1de3b9243eb21e7909dc511b030d03d3d135ea1fe4d61213701c8e86d806eb8396821bc100f0d5cb7698200a23e9a66c886b021b021b8091c091e039b01ce01d160e97288034b881cec8b0a275f8fff47724d11b8bb308fa698fa11501234091b075703b1c0ed252e203acb3afca6524c221d9705295ffe8ee491d6c84ee05851446c0c340eb768871a7aa98c23afc1dec0f8b07cb14b88a1d81e42a60a85ac03b401e081f5e530929710f2a8341234291a1e8d06068581a201b0c0d9ea5af04cca11504cca5550ace264b4c22a96094b14444a040042e634b51771e52e5297ba10100ba00ee74d66010c5765414a5a5c44ebf28778fff41e4e8b0a1f0c23c69672e33a002770186821bc0f1b4d61239291b6ef0820a52875844ef41c68294a27789a2249734341234291a1e8d06068581a201b0c06d403648981a6ff410010a5285cc6964212a812ac0eab0773a1df96eb2060104ef099ea9529308886123c9a1d9e078107d710c243ca41330a54852aa476781e04511e8d864362234181a160682036301ad00da005cc5ffe8cc7c0ac285624328a194917cc0bca4465040067b4a1028a54a8acea3c54c221d95076207d7508a8200211f1101e04080204810c810cc08670485839ac1cde0742074503a58a21a8ace24b701ce90998047c4294a32ada420851205130289c0e82077a03e214910a4f085fc060b8cc250e38d24d46db813b80e5c079c43d32403da85c14a50a548656692783d7da4b8100f2933a13b80f3887a6430d06309831e0c3e0310080aa083414a514cea1c143562356d18d60d06068581b180da0331f0ca50529472d33ccc0db007a646f5013b8135e8a6750e0a25781ab48c6b36114dfd6526100f90e0a14a514ce86ac46ada34181a160682035a41ef8294a287814360f5f691687ba8200a23e90a54b309471b21c711c7686d806db836ec1b9e0dea0384837680e5c0dba086f0403e89bc23e90a548b0a19a2147e5181e06041984a38d91c6e871c471d238ed0db006da06db81b701b760dde0381039381c4e073406ed01cb80e020dba086f0403e7074100108f8852968762219810ce043428fc2297814ae0a1e050d811410e7c8e7f4347234180d480b0a18b28d20c3d3e3309288dca1f8294a2c28a3d851e90228213b81cee8e7a430d12e450c421e9f661305fc19cb93d3073bc1a391a3e869046830342c1a1c0da6a23b0400423e23ff81ffe840a040b01150115408ab022b022b8120e0484075f81da01dac0ed7076da3b7c08fc048027949444d0bf80c0f03020cc251c6c8e37438e238e91c7686d8036d036dc0db80dbb03708373c1bbc0dea037d01c080e1207110723839380e600e27039a037681be4072e0380836e821bc100f289f9452c172c8b9768a8016c41614516968bba34180d5006c106d3137f91b3e868406bd946041654052a4655a170194824dfa03388339819d407664f15b36cc140e0b1b451b83aed150c0a7744738eabd6e7c330f6297052a4655a19590c62066a0330219c4199eb162051b86708655a35fc1b3c4dfe4329219451b4e866a067301a100b6c86c2031a1269c2e041d71a2c48d0606bf836780ca48c6ba23d06c106d3137f91b3e868406a78195916544a4102e021d9918fc067106358333d62c409f645170670a52081d996f2a34fd48d5d12d82e6236190d888d06068581b181b4c06d00329329040eccca4776eb0401447d214a50a548a1e050d81d711d7688e718a5a11981194082a424822628149404d444fd8a7782e6232ad1ffe8d6606bf836181b3c0b974329219a80b6c8634058b02eb90aa2157a18ce16da0da00d8a9bfd0dea4d003b5786f521bd90db00db7072d0392a889543e68884403c1614cd6616144f4c0eb506213d3f04004204510aa4e8d105a6110e8e87ff03c381fde49ff0fcd074103bd01f101f2e4b861f1d0432039c03a181d160e9703a7127fc747c36bd1b6c8dba436c036dc1b760e470397038ec201e57fe1ffece726106331f847d214a50cac8fff68452145014540a2b028b03bd81f160f9a03e88331c99b88cfb286d127fc7c7c3ffd16940c9b0294b4310a19ccebf685aa2878143607b066160f768294afff41e74861a1dc9213b880c08f4e437b25550d61417f066128604071b238dd0db006da037d0382c0e30072807ffb426c172c8b77a15705295ffd93afd0f928a1e050d81ec11eec88cf05a797648294a3ce90c3437710c2a21ec1134c101c42ad02398143c05082739032680f928b4f0b43052946c321b111b148d060685834380d0406d003480fff41e74a26d430d0ddc414bc49d50f6108fa4294a19591ffecf6942d702d7816be05b003c103ebc0fe00fea048b0245c198c4a52464d833ec93a2504c42fe0cc250c085047471b238dd1c7686d8036d036ec1b9e0711038c01ca01b740b0a2826a1005a0b84e7203f522a681054855a05a7a2208200a14a514bc0a1e050d907cc1ed48f7e43f52233c1534082a423902d3c23d4fff5dc94ec1056fc1570a08e8b0a27fc141183f552eec3f242e69a0608daf436ca36e90db006da06dd837a80e220e27071d826bd135cd03628198bbf85cd230b817b42b7e1734861e05fb0afa8200a14a91734d00846f5237ad0dec86d8036d036dc1b8c0e26071b01b880e2406e420d0a14d814ec419e280aa2a680a98082a45dfa2ad80c3c2bea08028b9a456fa15c10c340c2e062301101177e857e440d020e86eea226a135e89ae67e8940049fb286d8071b4fda8200a2e691534054c04152ee4c10ac04281f330bbf82c50de3c23a44f6e252201f919ee20b0a27da93f249fc4852946f521b601c4c415e454f8fff415f4c1424310813b83d5426bd135ccfd127ed238d90db0070c20cecfd98a2e87a18200a1bc80e220adf42b821868185c083a12ef04015bdda25ac48f60e37441521b680850fb7617348daf436ca36e9488a86d8036d036ec1bd4070c03888389c1c7609af60ce82b7d185c0c4605dfa156457d410011ffe8a860545815180818842127d003df9370049fc05cb22e5d3da6a90e458b034180da88d9e068592748329410050a5488e727bd93e3d1b5ea445436c029d80dcc0dcf06f501c4408f089af42b8220e8235410051054cf8704d7a26b9107424c558cc85708200a14a91bd68dee60d0a1b680db80a76038901ba808f0841c0ae1040142953287d98580dea60d0a1b6014ec0daf112c84788294a29787ffb050a88888d0b06c78cc7c7ffade1a080085cc679a229e814f6053e053f01f680fbc080a05cf9322511d6052947ffa33ec16944f5242fe0cc250abcc1451c7e8faba7a101f519e6e920f19cb83ced0a54cd89430d12e449678483f43400ee313d3e896a43c5047c679ba89895b8cc0d360aea31ac1b0e8492023021a1034943ead169e1575279b4d769e550e5a439721b601b6e0dea06db01c7241ec16187d61343e0ab93c6e0a54b77d1a83214d80a700a760807a79440e5c8e5f46db836ec1b6c06ee6efd4eca2787a14a50b988cab47ffa30780c204b2a467d934389a8e3f2a0a528fff676013bf90cf80cfa067d829680a5c05300299132208f8a36d00c6481fa17ffadbda9df44c8823e292e8c3f44326c9de8877e662683bfd96863baa98444ee24807a39690e5c86d806db837a81b6c071c1984920f4907e37bb04d7a26b9337224c59ab90529676b0ea0914bc04ee03d423cf9972285fc1984b39c871fa3f1a0a52852a5ffeaffec9d7e8fc6450f0286c1ecc8f7a651c22d3e62dc14a50b988cab47ffa17580cb84b2f467d93b00970c3f3a159d3ad20d048d0a4687a34181a16068806c3036780da806c9198fcdfe8294a23ac9ae44d8827302296c14bc4ea823e2813b80f5cb50b1e9749d1273213a209d3c4ea2198fce918294a13b80eecc18d1dd50fff43632363d1a0c0d0b06c301a600da80b9645cbaa4389d1c4d891e7f05296747013ba73ac2d3c9686358e0d30869a0907a66e60bf83309471b21c710db00db706e7837a80df40dda06f9043780a5284ee2520939d51dd4ce6d430d4db3a73903cfd6a161ea623a4378f1ffe934b53c7cde1a080085cc42550255c1dde8eff4635c9b5829522618f22414a509dc0f5a5a8587a48294a17311956cd7626f61390d0bac0c57031603168965eba82442f0fff50d048d060348835e81b3c1ed8464fa2878143605fc055d83dbd0f84a250271f8fda8775139008f8a3d2e193738fa3c2937fe11f4852942952ea097ffa868246852343d7ff60d06068581a201b0c0d9e036a01b24663e4dfe450f0286c9c0ab3094607818101c6c8e37438e238e91c7686d8036d036dc0db80dbb06e7837780e040e4e071381cd01bb4070106dd043789c0eca4107bda2c289bf408e718a62c52d146e08ca10dd1bb287b3b29007af537f41ece8f5e45a7928f916152576169eef8a92bc194a161424c05d6424d0832b2c5890c4405c126fa233bd998c23e90a54b35a58cc0293c14960490427b333c830d136450a5285cc4655aea0910bc4dd242eb0315c0c580c5a05cf017487ffa8682468301a441af406ca06cf07b61193e8a1e1c4422aed128536250a5485fc1984a303c0c080e36438e21b601b6e06e606e781be80e12073006ed037c80e5c4dac1ffeb36d10b140b0a1954ad4286298887f026d028e883386eca96863bfe0a5489671bb8a146809a884da44e59bb28295232ad0cac8fff43412341d1a14c697068301a101a160d160347036181b3c06c21bd182e59172e99ff02d8817010ce20ce60667a327d14744242991047c507fd936250bf8330960f98e3f43f742c2a0a1c14a51ffe8cfb052d014b80a600532264411f141ff618c91b6803d2d0c343ffd0229210e01614caa60b440fff64e891f16531c14a919ee06810807a39690e5c86d806db837a81b6c071c198489320907e483d04d7226bd498a07a40cdc935710b44dc2673368f4b66a683ba87ffa868246852343d1a0c0d0b0344036780da806c9198fcd4a8294a287814363d7a0ca2865264c38f378294a14a90b988fff45d512ca919f60b4a210e03cad13cc4d26427703d590f44861a1a852403d1cb4872e436c036dc1bd40db6038e0cc24a2ec3ffd1acc0d8606cf01589172e8b160ca50fff5d6b2fff510bc06824685234181a160d160347036180d300b9645cba1e8908f88fff4cff8243916ce4b431fad0d9e4d26bb3882d4c9c48294a3ffd12940fff45a5014a99a04aa57210e2eb31204ecb2e6c3b052a4795a27981ffe8b07113783f5996861e8a1ffc4cb242d1133a109520e6f03ab03bdc0ef80efb078303c1c0f0c0f0f43c503c5893fe337f93670ffe266d933450a220742075f83bd81f160f9607cf21f4493fe47c51f4f0ffe021901cd80e700e86074583a5c0ea08ea624ffc9be87ff1330c1fee0e9f076d81db81e1c07ce07dd01fc81fcc07f8264e92a687fd52744966a4c88264b925fc936c49c5259791f140ee407e103f103b981fdc4a8e426602caa591c10019958840a040b4cada3e287728dac4c228294a3ff81ffecc9f43a501e041e0c0fae03f932cd519360a1f05834b6787ffa2c1e64ac3ff81fee0e9f078701f381f7527fe1ffd2ede989a3bfe0a52cc4826472287c9908877a03e24c2287ff1322098448efb07dd31f143f0c3ff809520f0e63e28f178294a14a91ffc0c9b050f0286c98b44c6e2611212a40e700eae077b03be80f040f0a078721e241dce8eff4777b317c779414a91ffc053c074583b1c1df60f8b07d783ed81f748fbe07d5a1e451eee87b144f3128e1169e15750537c9d682002173144c48a8703622342c0d684c4d2611229ec14fc055e464f2dc6820021731080805d005954c4582e622eac0bad308a1ffe85b205cba36191b0e8d060342035d80d2406b806cb8513811d64c2f023e23ff8150e40d356e3231ac08c08492350d0c665b8d04f21dd51acc133d0dcf437521b600db80e3606f749ee83a903b7e4ffc16981616f8d60800847c429523ff80ab84c0842190219810d4090a0485839ac1cde0742074503a581d360e9f43a881d4882ba4a3f03a421ce913cc4b431cef047c4294a32ad9776cbc725e42287c0c024bf94289028981f3e04310294a277936bc10010a5285cc4655a3ffd97968c57062d0316c19740ede05cf017483db0adc61126036791b3e86d04368a1b491a0c06840685834380d1006820349034e81a9e06c406b501a587ff80b974f54815890ac28b6a05450103108c2042616ca2134114b69f0e930a8ecf259d288fa5dfcbc4877b83c180f1525e21ffc0ff7076d81f380fe5260e966a4b2f23e283e9a51fc3ff8970c4bb425d823bdc0f9cc7c51f4d040147ff02098937c1d4297588756078301e2a54943ff897508fbb63e287e287ff12e8c1fee0edb03f94a92a4db12cd48f8a4b2f24e2929440ee40799477303fb81f4e374f1b940fff477c643b003d723d2d2016c18f06f521bd921bc06d806db837e81cb40e1607251bf28200211f10a548ffe064d92dc108a808aa045701cd80eac0ebf076301da01dae0edb476f81d61600009e603b332d0c3ad52db11dee0f0603c549ff87ff12d9c1fee07ce03f949dd829532d6918ac0ea603b801f441f7e0fea07f983cbd966889e625a187a4a5aba1f301fbf27fe0a54cb3e25a092ca50a220e8603b001f280fa00f1f44f312d2044c407c865a1879c86c3234180d0406c61ffe9cfd85a792981b7dca23d6e8ac1601b0d0f8a03ec49ff86f5268020b9c36191a0c068203630fff0e7ed1f143fb4173119568c57062d0b7187ed51f147fdc3ffd0b440b4f11380fd6a3e287fa8294a3ffd19f727fe084084e050fb8dbe8294a3ffd963c85a202d4c9d88294a14a91734865647ffa226c12940b0704ef12ba114ec0a6b0537814e421bc9bb206eba1bb11bb486ee436c01b681b6e0dbb03980382c0e000e5f0218913f81e96beb4130081fb993ac49d003dca27ac7cf488e724dea142909780c97032601345199e8bbf4350219a00c780d0b1b71a347ca29414a976e841d603f7255d40a54858a2552810c489fc260107a5b2b510a68051a028e028e80f72c97564e9be7aa5692233deecc14a90f72be7a447392b011bae8ddb436c01b701b9e070906f9811e514ee88cb04670149009b4607e11f4852a432b2f31c08f29b9b06e7a1ba10dd286d8036d036dc1bde0dff0705037d80e620e160ab9029dd199e852405250186409b404906304b7488294a286893988f8744678239c08f29b9b06e7a1b600ab8fab60a528ffe07ffa1ff00ea00fbb94eb052a5f434a4e87ff12a390edcc8d91dcd052a47ff12a010ef80f0703c303c3d1e2c078c5f5381dd1182c09e602d5495c8294a3ff81ffeca7103fe01d401f3c0fbb07f301fe01ff485aa25390252a5274fa182955295426a047c524db126f894a20ff603f103e9c0f3294a7252c83ffd94be8b471b84a1fb92796cc266e9e3ffd1df1904080fdcb7056dff05a205a78dd3c82dc1fba0a528fff646a8feea3e28fee829531f1413cc1e668fd6858a908f072e48753e3f9f518e2f8280a26290f847894655c38ad90d41c5a1ffe8b06251dc9fe85a7c76b85a7ca3e8266499f8b61a5d0c66125656371c374f198fca2b8467928d066120b4f943308fa4295219591c6c871c6508a1b601b6e0c7a3c3d0400454388989828a055e46c3210881a0c040c46bb01058289d034e080289ae44d7b28491314096b20053e952509237a91bdc86d8036e01baa3e6cfba85cd4100511f48e36438e238ed0db00db706dd8373c0e040dda06dd011e108e004720248220a912d678ba93a327c21ffe8b0693d70d2e434c21a691a0c0d0b0344036781b1e0dab198f81949930e19461ffe8b0693bb0b9a4910afba04d7d279c23823ba84dc7331f82e6234b90d308d060685835981a140d8f0de18cc7dba9414a51ffe894a1f290fff4f05413301295267e119ef8c60ca2b7510ca5104279ab0d8f663f0b4a1fff052964e601e39143c1e660a528a1f028707b9847d214a90a381501092147c51fed47c724e0a409df3f468b48f8e10272a1547c51d55480a0a550fff6184a1611ea6d075588d43ffd16950c268f8a1ffa09f4b9e80ca5078c5f53c93d85a790e98467814010e048e06436c01b681bae06e8086f476b82e6232ad190e064247f70529452d014b8911af1720a528fff64c4a33dc19f64998458349788200211f11ffc0fff64bf82c188d5288aa045703b180ed00ed7076da1dc981a70d121ffe8b07930b05cc64b80caba4c0925d892f0497f8d530ffe24be8edb87ff125b474fd25e092ec47c524b681dca354c39bc0ead1aa60862782a169e15018ed7052944ef068f1db8c1910190cf93292d814a68f8a1d5213bc045043472347d0d208d060685834380d8c0da603680ce891b1426061f24065199d010de864d9248492724957459548d48200a14a517348fff6468a12a40958095a073781d581dee0efb078303c2c0f14078044a50161086123ffb03ba2fff4820409aa5dab8efe9ffe28e587ffa2d18168e48d00f0104014294a2e691ffe894a23e2a12a40958095a04ad812b81cde073903ab03abc1dee0efb078303c2c0f14081e05a302d1c91781e020b012452171e8d865605a34180d04fff286128529452f8470591f0869851083ffc8200a2e691ffe8b2a246a1236491a284140254812b012b404ae073781ce40eac0ef7077d83c181e16078a02ed01e01168e48f6646e810c491f01b56528105294298b1fe8295219590ee889aa46f5237ad0dec8dee436c01b681b6e06dc06eb8383c0e280e2f072d0393c1c2c0e4a072b843780b120caa5ae006548294a143814343edc0ef104014294a3ffd104e094a8f8b058a05a71234026a11f160802852945cd23ffd095204ac04ad0256c095c0e6f039c81d581d5e0ef7077d83c181e16078a040f025280a54c84942fe030580ee88eeb6440922a914de04a8086f225381bae86d8037081be830a804411377052942952195991068a2e028d028e80ef0850e0dab043a4199ec89b436c0399db2e414a51b9e07090398122301ddcc76b437621b681c16367b0779ad9a1147c18c97ff906564667a8ff51bf68dfe436d01b700dd80e6a6b61052a64278a778294a14a90a680a6b04ef014a50a548fff643301de10a1c05840218917108a1c15880779a239c14940a165b158382d357cd8520db006da06eb81ba23b5c31dc119e3ec54381238191c0e86d8036d036dc1bae0e0f072d0399c0dd0070a039501cc808f2b5b00653ad85008e20c8e0a510709470b21b601b6e0dd70374c76b82952cde63bdc3ff88f8a0e9f076d83c381f740fbb241d95c48295213c63f8c14a913bed6260bf84805426603ff81654482107b7231dc0a548b9a47ff11fb42a540ca743240c5a51e8e85e8028d0fb150e048e06436c01b681bae06e828d509ee2402069a02a5413cb0294a14a917348ffe07ffa2778086205841e2e114380f82864a04738329d0c740bbf45f71201d14d610de48cb372b88748d85240043ffa400c14a51ffc050e23f80f2e8294a3ff81ffec7f0227ca3cb91b9e858404ef010c40db0450e06ff838287ab81f0628b826ba279615c463e90b9a8ae224f2df4c43ff80fd8852a63e811f6514d60a6f086f2db3c376406ee46dd8397c53268b9a47ff03ffd168f1f527ff20b9a47ff0def18f8e430907972302c0c122efe0a5489da029cc7ca86d78375df3dcfff60f4c3ffd6f7885fc83e90e364a7f916d8200a14a917348681234a214f014fe054002a0815081d140746076301d901df40f8a03e301f600fb20fb703ee03efc0fc0081f0208817640bb8106e234a91d8d8f1285fc060b0312c0f24bbd2456711dc40a52852a47ffa226c0862430944ef02d18168e07d643cf31ad514de10de44a70f63c1bae86d8037081bc80df4044134053bd2457391dc41ffec7805ffeadd3d168e477b0fad0fff63bd81f59168e3ffb808f476a23bc4772a30505298394a1cb10db00dbb06eb8375a3b5c43a5bd8416888df043091ffe82d5882041f5a34fa23ea0a548a6b0537843796d9e06ee4d5737b0a37b01e49182c05aa238403ffd8e3e473e45a381f59223233a6431521e790c3406191bb021b601bd40709039081ca40ca8b7b04647019281cb686da037a01c201c4e052a43108fb9c132e0a775bbc09aaa39b2f9487ff60faa43eb244640f3c861a0c55472942c5104081f54b766065521e790c34062a439221b680e24071a440b052943eb24464674c862a431083d3d09dc43880f8d079e9ffea3ffd8e1e8b4703eb243a4223233a65bd8218a90e52872a436c01b686ec0871635a93e521ffd83ea90fac90e919d3230fdbb4c14a90cac8a6b0537843796d9e0dd7437721951195486d806dd8391c1cbe062a523586299ffd82d383eb51b440a52852a6369816a88dca8a6b0537843796d9e06ee44ef010c47d680dbb03eb2397dbd8414a513bc04311f5a01f590f3c911919d331ad50c54a601430d01b191f548d0603470188433d23d3e1ffe8b46861305fc0294a14a91ffe84312184a27787d6805a205a301f590f3cc6b54535829bc21bcbd8f0376237690f6486da06db814381c16070022e2027ac8a1d1a920a52c6a703d9214388b88450e03de2239c0c9405a04717a1b60872cdd3c7ff90c4a0a548c77028d46a39b3d87bc846782c9d1c568716471721b600db40dbb06ff81c280e5407046bbf06825dd80d0a8279079e85cd219598c8c8bba030701848184c0c270665819981d360e9e076b83b681e1407cc07db03f7c1fe606610294a14a91ffec6704305030580f2c906e2184a10c413bc05a205a382d181e8c84f27dad0fff632aa168816ae0b5607eba16107ff6414521848fff40f2cc1511bfb83f2d189c8b0a0392239290db40db7070d01c480e3406f6110b306744d7c5ce41faec64a06272391d1c9486d806db836bc1bae06e9344d052a44ed0279883ac1e5a8b9e860a2310a16b01d2c074c03b401da80f0407ca07d781fc01fd40feb05ab918908c440529631501f917ca4462f44ef462da315a68f01e548b0b8c0746108c47040145cd21618497c3e9b524a3ec38585bb688585bb019db6052a85cd219598c0a862e066503a9c0ee20b0b05ab832a90e5286d806ebbedf84d7a26b9130e695a08e0466a1ffe8b071f3b8ee296e5014358c0d05308baf0b9a5eb9217b026f4ff3c229416a08beb17a21734c05c124a117a9135e872a472ba663c0db406dc06f3038787dc68bda0ac9052a479d213c8161614ad470da38790db006dc071b0395d2444fbd5340292220a54c5e1429c813c80e780eb66f790b070efd45dc4585892b453ac24470e793bc3475b22c2df3fc14a509dd01d20a528fff433e033e814b4052e02990db41b7b423e98608448c42d11133089ae45c3448d0246c0ee23cdc2a4342380a5308fa432b23ffd8a8c891f02888145014540a2b03a103a1c1dec0f8b07cb03e680fa207d20245019880f928b4622cc22e691136043103c823058302014db0ac32fa64686cc58e0c97a30dc8b0a8e36436c037a8244289af45f91159079d515800f208c161f810604029b615865f4c8d0d98b10c060479d237a9331e06d8071b11408c97a30dc8aec0b9a48a02dc4167b28e57436c02ebc0db80de706f704885135eb58904b7115884cbc100517348e36471ba1b600db406f206f501ca40de8122144d7a32a917e4063a22b2025dd103459a6203884b4021082c28cd743ffd0b08052944ef0fb550a1c3c5c22a8a17f06c74c50e071ba3dd90db40e0b6cf73e991a1b23dd98a1ca6014363234180d1c0b0a0229313ec7c7c2e690cacc53e4317031780cc80ea70d0c0ca7847d214a50cac8fff6271216b00b5c0b5e05af83a580e98078203e503ebc0fe00fea03f522d1820dc44f50795314310bf8363a471b238dd1c7486d8036d01b700e0407180380810c413bc07a1613a03df914343c5c02952140809ec450e07b5231dc0a3408cf13ff36005e1d3cc08294ad0d97d6e0f7e450d010c40a5289de1f6baf17089f4bc3a1b74298050d8c8d0603473c288a293c26858507e48200a23dd11ec88ce7d390c160c081139108028e36471ba1b600db40dea071581c60135e92216272820a910ac6a1e677c10062280998f0f4344dc226e913786c5e3c9e182d00a26cc01d266d908e8603a703a980862da9e08a80736075f81da01dbe0766626790c21bde414a914d60a6f6d5d052a44ed014e414d404f204f3013c00eb407a4224b81e800f4241c5075b03d281cee0f1a42188a9681e7444b6077544b5874591748294a3ffd1e7e879a42c2044dd79b80729436c037fc1c1421a704f583cd98936be990287098051e6e86c644bd034186b36068e069f0dac8228c14a513d60f3642874490875b01e841e94073c1b1d23ce8255c3cfe0f348f365b070d9ec79bc14a986da44436240214e413cc0798079501e401cec075921838f27832b311e90cc80fdb43cc2305a1fad11cd08a80ebf03b401d990eb08c164f8944622228a16b01d2c074c03b501e080f940faf03f803fa81e548c161ffeaf9480fc88b0a7603051103a103a1c0ec20ef607c583e581f3407d103e4a1e41182c0b561a1b2fff57ca40b0a1f1f444b460b0d8e92b44959f073b431ca22401d644f883c9e888a27c403a4babfa1b70ece836a41528295310e91d160ec707c583ebc1f7c0fab620f07918295310c508a80736075f81da01dbe0766620f07588295310a118ac0ea603b801f441fd40fda620f0f2f829531070882a8511074301d800f9407d003e423c7d182c09e66e53052a473583a580ea4073a44f3041ba06b43ffd113605841bfb90e1888000f27477f83f580fd20ece03a481f241fb615a220a083f196e5043b0079fb06343d4d0fec0f300790073b01d65b69c305887ea43ec474b81da41f2cdca61734865643170317819940ea703b88329916ac54aa11f4c3e721daa123816acd982080288fa44578116008b4091a075701db0081c048805ab0ef3c4880c3d805850ecb85670dca087600eb6475bb0f291c6c90cc436c030bc0e180e2b038c81538981414a9266a1516023ca29ac173486210c1183139177e86190262026a9136c36d15f2f237ed0db006da038601538d0b50ec887628f9a6e530ef675110b56875f436f0a5308fa4294a1959686cc3962016236dc0dfc0b0a0b9ca145014540a2b028b012280cc415864a6d83ce9331e11040c97a639d09dc18151e9d0e36471da1b601b760dea0394836e81614438b08662674da3543e3d80c0374f1dcf2f9dca1ac14a50b58074c03b501e080fe00feb03f523ca9182c3b0145ab02c280fc8b72803d0a663c22808e36436c037a8201607aa427733a585ab40408655a133086cc865e065f03a681dad087286b8851103a083a180ec007ca03e801f210862431d7c714356474b01da00f040faf07f54309820021731868884aa04ab039b81d56078103c4010c40a528fff42c202778834aaed342fe014c1be4441b8867c8742075f83e2c0fa30c26861a052a6199a276809e4043103ad10cd50e890ca20f480e778613052944ef010c4862c432a2193231580ea40edf8613074403b103eb80fbcee1e08f8c321448301d99863ac0e6862e875107ed2bacd6c74871c46db8376816ac10de255d375c86130432039b03a2c1d4d0c260a52b3a35488814c84c02eea208a80e6b076381dc00862fc662796d8ea16ac17254957363a85cd219591ffe858a2171a31580c5c0c5e03a903b7c0f1207d007df01fd01fe40b4720fd014a97e320798460b02798194c906e072b2ffec1b6e0e4a208103f3d1614062a430d0f4a823e214a519568fff60e9a17f0182c0c061b1d238d91c6e871c471d238ed0db006da06db81b701b760dcf072381c601bb40e2a06dd10a7d090c051103a083a181d7c076003bd01f100f940f9707cf823fc09040659065b83c7d168e043104ef016106fee10de215622a1c4c008562429801ad12336898a0a528f8e61522143814340f5f43dd22c29f634a18c58402f2b1bc6a78e535d4173119568fff6121a2eac0bac0c5703160316818b6065c065d01d441dbc077007f5017480cb40f2f42c482d1c08620fff42c2014a51ffec24604ef109c844da9bc01be386f040d20a6ab0687013451b1405aa050d02e590f848b7703250239c59fc100108f88529452d014c03d90286314ae1093884b6090e5bfe810310d048d07468301a100d1c0d660359011450ac2ac7215550400423e23ffd11f60b672124a34180d0406c11633010310b802da60b91047c5654a23ec597a8d060347035e858d2114a150e2cfe48ce856287ffb08d50b580e9603b401e081f5e07f0079522d1c846efc660a64f1727ff8906e7ff74231422a01cd81d7edb4a0800847c47ffb08890810040904330219c1d340806039d22d1c0a528fff44ef41b38655a3ffd842e865e0795a2d1c0a528fff44ef016100862eb5a0a52c1f944ed014c8359c052947ffa2d1c27ca052944ef420683632363d1a0c0d0b06c301a61617c14a51dce41fb08370ef8c33c68f2642770186816141e651e370fff42c2410387ffb07b80f220794077382d1c1ffe85841ffd905147ffade361ffe8b4720f3a1e041f5d075a1ffe85846fe3040042e623ffd83ae41d64255025580862099f469f21a811a0c0d0b06d3050d40b08ed820862ee1e0862fad21ffe858251cb052a60d12276809e409e6023e23ffd168e41c520e1a24180eb085840218b095878fa10c5db9c3ffd837c87510797a16120d24100108f88fff60d8a102008120866043383a68100c073a42c2010c5a7f43ffd835a8fde02c2416d83d103ffd0b083ffb20a29069483469250828f0ee74218aef69ffeb7e882d5410185cd237a976b61bda626c100664441006080288fa42952195909208a4f0cf08333d629686190ab8a10706ee211aa1baea1201bb5100b46f521bd90db00db706eb837e81c6c0e5a070b03928830010de82ed08fa4295219590a68051c051d01241199e8620022637188295219596e2829de1bd486f6436c036dc1c6c51a27ffb040a1d9e078107d703f9c511e879446c321b111a0c0d0b034101b180d6903961a0c06827ffb3ffd157d0fff42d902a1c15ae8d6f435c234180d080da606c3850d5131450d5bd1c17311ffc0a872081215890ba00ba6030121b296eae365a0800c1050b990d664cf311d29986be539ca6bb3c8200a2e690cac8b0a1dab8dd984980c1254723a1c910db006da0910a26bd1c6c0e5a03890393c12d6083f041d025b8177ebe6302fd0c55935648cdb194d0401447d22c2876ae376619d0093016ab63344136d0391d0e48882a436c01b68244289af4214838d81cb406e206e7038680e240e4f12100ab606296be6302352cc3d10746ac505f429e814f62afa7ff6fff6812d011e08f88cab47ffb038d0b580b5a05ad81d281d2e0ecf03b481e041f2c0fae07ef03f9c168e106e02e4236190d888d06068581a080d8c06b42072900a03ca49de07ff8de1a20dc0cab47ffb033119760751075301dc00fa20fea05a3900a081803cbe08f8890a03a1357587ffa16c8150e300042c6250d5235635ea08f88fff605f21150120c0907039b03afc0ed00b47201401d6136ac0431607340094266102e87ff302da08640e6b03a103a5a014500fc11f48656601810100806a408c42d7016c00e980faf03f80ffec0a52c096202381f911614405c204e04748813a84ee03d0a402c3d54e535daac14a514b4052e0298014c86da0ec1e0800852954070ef0877643f801f970fd510a643f5a286b408943a703e6a0144100511f485295ffd9003480de886b021b021b8091c3bcf04d7b01c5501c3bc21dd90fe007e5c3f5442990d9781cf6873c4d3b1a7aa02390114747c23e90a5286566014214501454051620299011c1f1e8b0a202e101807642bb6b75df0529427703ce920163d3a1bd486f646f721b601b6e06dc071b039281caeb10a501c3bc21dd90fcb81f1e85295fc00fd510a640452479d210e1dafc14a57e423ffe16143b5712568dd98801c4886807823ea11f4c030201d2246812370096806a403343a703e680fe100a21d0c07ca80633ffb2006bffd8288c028839c03ab81dec0782805106f6072b04885801c26be779e1221600d89af8a90aef3c1b9e8dd64910a26bd0db00dbb071b01cb2007410056b1c400e4394a1cb10db00dbb06d78375c1bac10de047bafbd847b4d5fc5cd43a2c1d8e0f8b07d7babf9ffc2ffe4800a1250800904310e75400242188f1fa000210c4795cffec7ffa84311dcf36fd0801339108010d0a5487b78f85a38fff87ffa2d1c7fde8e9603c101f281f5e07f01f8c8f2a82e6232ad7e2c3fe145d503078183e06100308832f81d34074e03b603e69c3b4ff710a220742077b0fc643c84100108f8bfd442040219810ce090a0735bf058294af8e07fa089de612b07597f930fff42d90514808740b9758f13e5b9fe323b9d3598c2560a528fff5f8c839d87ed0bf801f91014a517348f2645850cd344980b76612560c69c495a24a11f598c6041c8e872448ec832a90f1c86d8036d0379c1bde0dfa072d0399c1bbe0de6070d01c481c9e07311f3003c790a183f871fc5229680a5c14355af0836991e348451422923418110e0438068b0ecd809b4157104df217b063fc47486f1e394d76a3052942952678d09dc0f1b5df5214d1e0e410010a5285cc47ffaeec87784280e02a8016f07e5c0abe42b0a2a2c0a8c0bae45ef06a900818888b0228a2bd90a6406b94826b7998200214a57e4cbbb21de10a0387e5c3f54452d014b80a6005320a1aa632408a28dab444581a200818869a52950400423e217316f1e37995dd5a36191b0e86c4468301a101a160d2e035b01ae41aec0d7b0565051387e6c8aba02a881548175c840c42f10b1201636889f422f24e8820021731157c940c42a302f780818888b207b0529454386b210ac4853211312ee6d7cd0361a0a528fff565f03c996e9e37281f8ba19f019f40a5a0297014c00a64dbda0a5289de78bb2911773b04004294a173114f40a7b029f029f80e880e8b076381f101f1607da05cf81e45253a8532612b0806040581205a82414a9095008fa4295219592e728514051503a1c14ee95a612128e16821492598200a37a81c36245b44d7a26b90ac88ac7471da20fc10ac4f9a135e89ae425b377b847d214a1662604a015f704014563a159148f6cc6e21bcfa0234a2285a1c4e2bee1de6852a5f4ca14d014d495d27d723daa7b4cf53611f48656428a028ac0f60bc5d5f5a016880f9288cf063b8561913feb63a4d00870298e231e08467831dc280c18780c548c2e05dfa38d90db00e1b0563a15910aac511e78ba85a27d43064a04738bda459fcfa747ffc14a90a723cbf21bd052a453b089ac86f414a90cacbce545670f765146ef07a0a548ffe0787a1a043c641b601c562c9a1ffebe9a1e2ea2d1c3f542d1de2ec2398415492f8314c233d9d641929f40c2e6918140608177f0401447d238d90e388e3b436c036dc1b760dcf06ed036e811ec88f744650119894fc29d8642a8e5a43972951c72fcf99db3dc2d5d233cd5d9223c14a914ec21e5201f1e2111f50f8743f42f0e9b744100108f88da6436a236ad1a0c0d0b034401a381a14069a0228a514808a4bc2a121d0d061aed1b570ca90e37457da1b68713c2e69185c06186ef3065452280caa832b237e81cb4d7720800847c47ffa7008121c85ca422205bf06c34eb1d223c3ffd160edd3e0b988cab43210321c0cc08632175d05cc59a38cab8655a3ffd172e92ba172d0c0e03130189018940c07444d100f472d21cb90db00db706f501c71264414a51e3e89de4e7113cb0d34055c0204e512e0a54894605358252c129c10de4dd90375d0dd88dda437721b600db40db706dd8373c0e040e2b038c838fc1c8e073403800397c7c1a11ea0a528fff43ca03c7c1e560f2f03cca1e441dce0cfb05a53b9285cd219591ffc08e604738ce5109ec247e027f227fd0972096f04b5831e833c63df64309030980ff08bb60627218a11616306e1734865647ff02efd199e8c961ef6a10c466b43cba66b40ffe07fb83a7c1db60f0e03e703ee81fde0f2e47ff03ffd0ab83c5d45a503fe979b09450456702cd8981423dd11f4852a432b2373d0dd086e9436c01b681b6e0daf06eb837fc1c5e0e36072d01b881bbe0e06038b01cc41c2c0a775ed68f6d813feb5b4027b2333d149404905ba4216e00c32359d6e250b9a432b231e818f60ccf45dfa33bc0cf405590b43040144730239c105484f6027f225bc7a5c2e690cac86120613018500bb00ff647ebaf5b079ee3d8544678f63c11ee8dcf4374237590db006da06dd837fc1c0c072c7a47052a4535843796d9e0dd746ed21b601b6e070203803d238294a1ed90a1c3c5c07a32f5c90db406e807058f5e40f80bc3a6c01052a4ace229ac21bcb67b46ed2dd184f5c10051bcc0df604dfa1379107425da0a52852a4517029bc0a683d0a03db2143878b83d5b03e0256711b9e86d806ff8382813d6d9ee6cd03c3a07abadba10bf82601462721b191c8e8d06036c01a381bf43c2408a30529429522e690cacbceb4309030980c280e9e076d017601fec8fd747e5a1a047a3c86d806e781bc80df40702072381ca4189c85fc1e96229bc2b3807c0450d0f17079803d090f6d146a46ed236dc0e003d2307a3226fd30a8887e12ed08cf063b8329d13fe864a09ed0dd706ff8382821bc3d084467831dc7a143d0d04ffa13d911ce064a023ca329d1bac8dbb0e590e06436d01ba0a34c14a90a343d1a0a52852a43db227ac0a1c3c5c1e7e214d06cf607c05e60217f0b9ccf3dc79800f4643e02239de69417f04c028c4e436321c911a0c06da0347037d808a4843804df8f468200a14a979ca8412075521a05b53c100511f4852a5e6c21a046c4488af022c011e91b9eb6be436c038d9b1d41fa11dcc3cb70fdd0656472d068298af423e90a54bcc7023ca1ba10dd286da06db8377c1c2c2172638b08fa42952232c09208a4a053baf17870b4f2b9b004375d1bb486ee436c036dc1b760e47038e22638585055d5e4f419591b9e86e8436c01b680e623346783d052947ffa34f91a7e86a05b01834180d080d0b11fe21b000d880a2f028c016d838fa172a080288fa45cd2f1851e96861a1e3f0437878ee88cb04670124108e205c21e3aa1b601b5e0dbf03780379c1c4c0e2f0415222580ab40857457f2cc710b4284e805f702838265414a91bae86ee5dfda1b601b760a3a63253c74436c0373ca35414a91b5e0e5a1e35011e50dd28db70725078ad1474f032080288fa42952239808e2082a424821470355af032674024c04725236dcb93cceb47ffc10010a5285cc47ffa29680a5c143551fe063241b4c86d446d5234181a160d0e034e035981b1e33b313008134909a2b17945c70f101106c04b116060abf8200217310818896642130179855fc100108f88529469f21a816c060d06068588ff10d040d2e068f828bc121c84524228a11100874103228a40452421d1b1c99a40dd7844389d7836c036dc1b5e06e905a79a248667a325cf1bc14a91734865643108293864268ccf443f8a8b9663021f403382138117b40a9e463d097685cd218a13c56862105f502db83c9485e8031e019c10e608e66436c01b701bde06fc026d185485cd2375d1bb6b3a0436c01b700df40e4706f9818a10c420bea026d079290bd061521ffe85a447e908fa4295229dd0a38049042260c884276417f1dd44233c77b224c846d7a36d90db00db706e783769de9c37a91bdc86d8036e0375c0dd410de11ef0b0a1f55077e42c33bbd86f521bd91bdc86d806db81b701c6c0e5a07250395c21ac1b47189d36c60a550d66435a234181a1606c4771d040042e6212a4095409561bfb86f046f8e04ce0d632e66dd6741b191b1e8d060685836180d3006d4519711d21bc78de55bc3417311ffea9111ba78a4a8172e8b964f6a234181acca48e3782eab223a437b96f0d05cc454382af90aa005510f8e82eb90bc4b71a098c4886729a1bc10de03af082d49a9287ffa1609bd9c403d6474cde21ffe8b071b94045187ffa1611bee417311956868246852343d1a0c0d0b0344036780da806c91303019490ca2863406333321831a0bae82790f4b83a089ce078fce5346f8e3b381db02342ddaec13c83d0c29680a5c05306da114ad470da38790db006dc071b0395c29e692220d30dba60c342130137f0529450fb6f3836c036dc1c6c0e4a29f50dea5bb206f683a601da81fd43b3c6fbb3b3b1da621dc075e02c4d1dcd05cc4655aecf0767e8c5703160316818b60b9e02e9032bc0cb42e9b1e5f2bfd1d780b1343ccc1331d8d43a9875e02c4d1d550d9e5b7606d082952ec9c7660321302762c88453bc23e90a54890f0248814703e02843c4f46020ac4bb414a90cac851a1b7ba871c62a2c84e75d0045144438ebbc75d60f8f4cf48f4e9d6b0eb8411f4852a432b2ec0075c485ae02d801e081fd43af01d5603fb90fc8868105850ec0575d00452421c0ec0d0c341e860c5499ee0ae536d40fd508fa4295219590a280516077b01f4475580f8f45850ebc01f4e86811d77aeba06da81f267460e8fe08a48438079d218690eec188413ae9b3b0c530fff434721a411a0c0d0e06c51ee69d6a3ae083ef37dc82e6232ad75a08c57062d0ea081ff6bad756e33ab39b948fda82e621751ca3c173175a28bab733737dc73373acd5d660ea09d4c4eb0d161633a0086f016a4a5cc6804723c391d1c9486d806db98bb9d560ea08757c07e85d58052a85850cc3449808e47472521b601b6e0e36037b05174589ae62e1ff68fce5aad87a482d536c698b102c2866342b9a0800847c4d9d0ea956e5004514a2939fe8200217310818843a054501149157c856243472dc8017be0d0603588aaa8200217311ffc07880202020380ba00ba6078ba3058750eba88513122a1c0d88b7220ac537291dff077e5d30011490870387a1dd504004294a17311ffe8c9b067d8897c3782394d1d21212a812ae07880202020380ba00ba61d21a2b3874c00452421c0e62d0a54861a1d3103bbd12ce051a1d22a1381644ccc260a528a1e749f0fff4347234790d20b7201407034180d080d0e035881ac01b140aaa05cba2e59157c9ed3151f047c422927bbd1b0e8684068b8353c08789f0b049389f382952259d060c78283bf4e8c0747eba2d0f490fff598f8e54944da8562538ea347d0d208d060685834380d9c06d006c50e8645cb417310ba40b9b730b05cc4655a3ffd742285fc1136a15890d1c8d1f4348234181a160d0e036701b401b140b965d0ca315c0c58327e0a5285cc4655a2eb96f5c0bca064fae5503294100108f885cc4655ae6a118ae062c062d0316c173c0caf032d0e78808a284525cfca10e828a4040c421201110157c890e4d27afb787e72186873e8888a1a850f5a8200214a508188418021c820b8105e39e610b72287813ee865046a7a1a106cfc2c6d5cd20d7a4d27b8838200214a50a548fff4347234791a3e8690468301a101a160d0e0697035180d4806b9036601a481a7406d006c5013603db08b97452b8144014360a1e03e1212c81ede851a1cdc81031737a20e045b3b88387ffa641116d4226208c5047c47ff03ffd084239ab45b508988121c8fda42220b3f06e68861c04c3309687e721868441a80920a5285cc4df18cc7c175ca26d42b12de3417940d1f50b72342c143c870a0a548cf703408403d44be1bc1072d21cb90db00db706f5036d80e3833091ca6851740b98b96f42e902e9817360f4b4294a173119568fff45fd089b50ac2b78d068f2347d0d208be603420342c1a1c0d9b036803628193e865145cba19a8e7f410010a5285cc4655a3ffd0f480f4b5ca9a2038175cb31f1136a15894e3ab7ae068fa1a4117940d060685834380d9c06d006c50327d0ca48b96467314578775010010b98840c45d72cc7d46341b191b1e8d060685836180d30cd920b988cab47ff02e9c1754060e060f0307c0c20061103a701db01e160f9a07db81fc01fde8ff202e7017440cb00cb61bfb8e1d9099839244807a39690e5c86d806db837a81b6c071c1984a4de8200214a51ffc0fff5c668e3ed0d1c8d1f4348234181a160d0e0341034b80d680d9606c50103157200fca5c840e20d19f607fa430102c28182c2b220ac5052947ffa1e890c34388a467d82e5d16ce0fd65c7e2cc25169e4f2e1614e1e208f8852947ffa114508a484381c75a23ec578404390cfd83f293dde87a2467d81869c45411f171aa090e424e010010a528ffe07ffa1e8970f8040c434126f011a0c0cfb068b035981b0c06ca0301010f139341722080086984685834280818ab9007e52e1e83d1410010a528fff42010e30519f607fa460b014a971188a6f02d536c2912f86f040f448fff5c5aa34b91a0c068e06c30114508a4b881172f38a307e521868715e04514445388d87ffa1a391a3c8690468301a101a1c06c1035803628172eb895172d047c51378af081fac890e4222011450d1c8d06110e83d59169e13cb19849a7f823e23ffd1f94861a1c47223ec16ceb6a2443a350a1ead07fa460b37bc83fd23059aad414a51ffc05fc03012287906d411f15c18243a0800840c4f77a10900ad42afa57200fca4585018699604ce5c49c8930211f48529429523cad13bc309542fe0dfe56c748606060301a041c6c8e37438e21b600db40db7037d01bc41bb40df2039704378708c225f1136a1a391a3e8d0606858e1251434050e07bfa3dad70961bb245250149009208f564248a21d8295214683d14100150c62a4a081905294295229680a60286314ae0e07d0a6807a2423e223e90a548656428e028e809208ccf424c8243957840fca430d0e0b01eac862005852226820029c48081886824683a34180d08068e06a5011455298088718f08f7f820026ec90f44b80f07ab213684e24040c4341234180d1c0d3e0229213490870095e13770400423e223e90a5485260f3c012410922090e5bfe810310d048d060347034f808a484d2421c31669525211101a160d1f08a3052955ce0fff829523ff813b4053a1bf8aa9687f7c14a91ffc37e8425483bdc1df60f0f44f30aff43ba414a96f8889e602790df7d19568cbf03c083eb9bd8c98246fb8df6257fa3caa080085cc453d029ed777414a56edc37d0452d014b80a60249916200f1a8200217316f8a84aa04ab03b9d5dd285fc04cfa34f96dd81a8257fa3c6a0a548ffe078701f381f742bfd0797213c47a3c16a9b7c426bd484026ba0b98a911054386ea9157c85e16eb50d2e06d328cb95fe8794832b22d38867c10010b98b7a01bd1a15890ac28d0b055302a9c1a140d8f514f0698036201b51b90c35990d688d060685834b81b4c06c46e430fff45cba2e590b7cddea0d8c8d8f46830342c1b0c06d469fb0d0a48082c3582002de190ac486c642a3034184e3a1032080085cc42b1215850a8c0a8b0206215505d742c3926ec2c38645ecc2613162efe16fc518a62ac2efe17348bd604dd0c368262030f813549a5244b7052a428d0259c26f414a51df40fb703c9227795fec1959199e8b6e66c30729472b21b601b6e0e5a07253359832b238bc1cb41a25199f047c4485357585ef8bae869f21a811a0c0d0b0697036980d88a4563ca82eba18d40c67672106824685234181a160d86034c01b5148ac14a9147652861b6e1c021d9e078107ef03f9c0feca88f4f200fc7847d214a90cac853405358292c14940ccf42482186198c426b91bd48dee436c01b701bae06ea086f02d3cace41c000e0c695e16acd8c60d1c86904683034381a5c0da667490d0b67c12c2c1fff0fff434721a411a0c0d0e0697036981b14b0b217348c4e4276230bcd31429380c426a060884046809310b9a46f501ca4135e8caa432a217b085b43ffd168e0b4a1b81214a90d0215750fdd052a5b7f8db183f745ce46df63d2e10bc085a081913cb0d30869a0a2ecdaf9b5bcad482954114928a4043a35e305cc530306b89674486514268a2f2d8fa434181a160d2e0362336482e62134909a2a44c425835fc8655a19591ffe8d3e4350234181a160da60e3e81b100cc085ca4338816c433c8333e169cd0da169cd8be0b54689a0c4213aa6cb614a60a548729472b21b601b6e0dd7070b1bab82952dabc6d7c36c34537b6b79b5ba14a914d610de4dd9151086e7a37590db00dbb071b039680e58465622b208f64473045b4232646560800897a04451aca9b0eb63a829526ec86c7411404a880395921bc6ac2080288fa429523ffd168e36224435810d810dc0738074583a5c1036041003a4ad9546cc084cc0b9cad8e91c6c8e37471d21b600db406dc06e781bc80df40702038481ca40de80dfb070581c046cf236754537857d518ee08cf04ffa5d9027b4192811ce142a0a54853405358d77cafac14a50a548a7745170d9b40e808a1a1b3415f483250239c0a14847944fd09eb8294a28f8627c897a11fe050d509a2b1580da90e76460b173999d28b2f8747c32399ad41a390d208d060687036980d5c576e0a52852a5b23839d9182c156008a021ca50db004ee06fd01cf11cf69a696c73052942952276c1cf6873c4d3b0d8e8228087295b1ca1b60149c0620644713e8173506564394a1ca90db006da072d037d82ae2333e2ac015106aef0b9a4b9ca1818180c694e11f48729439621b601b760dd706eb01241119611e61734b5db430303018177e8e36438e238ed0db00db706dd8373c1bb40dba344d052a432b2292c0c940ccf431c0ca7823e214a5147c097a1b002d79d1a7c8a2f0683034b844ba55de0a528520051fb5f882e62913109a29b480687a25fc0d1006c9175d047c47ffa34f90d408d060685834b80d820d1f03620243908a28452424a0d60d0b94888b0b8104004c6488ff009a484d144afa4e78294a63387ffc31dc119e316d194f23fd199f052a432b2d6d51c6c8e37438e238e9495a86d8036d036dc0db807090723839380e520708038c037680e5c0e2a0655219512ac00589086f06870191c064a0d20031fd0cdc0cda053ba31390c420528423891a19aca358b847d214a9149e0a4b35bf08fa4295219596b4a8534052701498199e8490431c01864a50c23e90a548656453ba1470147404904d830ccf8d21811a42ca41a091a1e8d060344034f80d92260109a30daf46db21b601b6e072903971195838e236dc1bb4d5f22a2010de6af7040145cd226b9135e84c404c394378200211f10d040d2e49450caa432a217e8a31c4378ad34689122b20dcf48b72993886f17369256a9d68200211f11ffe84080204810c810cc0867021a0242c1d140e9a04030202c090235044266030586abe85a205a389d443a44d4cc6a9c0e8e473ba1868080288fa45850c69c4980b50a1954a9b6810fe087e02482510997ec32ad1ffe8ace044fa1a390d208d06068701a901b4c0d8a0a1a88988172e8b9643a4216d00cc08cea033a01390169c1119073d24f680c42346a189d052942990d4410a528b9a4655a3ffd113e84ee03472347d0d208e77473d234181a160d0e0358836981b140b9745cb2d1fc44c405b403a4219810c420b7a05a70558030460bbf42f702aa8a06414a51d1c84ee073ba39e90c340b0a1954a21fc10fccb42161c322f66b1052947ffa1ce969c68b4704ef0d3e044fc32ad1ffe8b9745cb22d988dd414a50b98868e468f2347d49e48d0603420342c151606c6069d01a800d680bae5300815850be804d144cfa14384b341d21169cd3721b4c86d446830342c1b1ebcc60a528b9a4b9ca17f00c0c0c0605dfa38d90e3886d806db838ac1c8e072903970d24913bc34820a1a82b9c6972052947ffa114168fc86905279214381a1c0a86039f2362818ee08cf1a1b8b978655a19591ffe8b4b05a3011410d1c8d1f4348234181a160d0e06930352c0d5006c103500362811b634a10667a19c40cc085c0214b05294655a19a00c7006604653a19000c940e7f450d0148009a495f04503a27bc27a43a3916141b56022821a391a0c06a41a42230dc43c486210d1da18e00c94329e0c50861a1cef0da6468301a3844fc50d5a37414a50b9889de022821a391a3ea4f246830342c0a8806c6035001ad0175ca60117c685618655a3ffd172e9e0b172d040145cd2195968a2343a436c038d82d1e872a472ba1b680db80de6038b01c881bdc09af526402f58186c8977431c03378083c083f0b290401432b2663c0c3206544b47a38d91c6e871c436c01b681b6e0dea0c6ba389c0e20072e04d722158085005660667a33b857fc1ca467ca8638195505b10b2933ba044d8cfad0998052947ffa252813bc04311a0d0cf884e7008fa432b25ce50a280a2a0515814581dec0f8b07cb03e680fa2048a03310561929b662be11f4865642d702d7816be0cce0bbb818a50f428b9a4bbe8d0090db00e2f071b044111cac8db70725018a9185e0bbf45f7817e0a7bc10050a548dcf071581ca422088e37438e21b681b6e071806f90cfb4105488ce02c9223dd107e083b05378c5344ddc23980ab42cfa0a528fff59efa3ca9129433d20f430b9a46f501c84c74c1d0849ee39de1b2c180a4858852947ffa1e41129433d21e750b9a488222efd1cae8bf2036e037b84d742e69331e0caa432a2cef11c6c86d806f50391c135c89af4315218a517e404b4030d030dc2038842133b10e2615f7083f020f0592924aa5144a2ec36bd1b7486d806dd8391c0e520e3b2a73040042e629804369004d2519e84d182c22bfd847d219590b5c0b5f07b5231dd61244464314c6d60cf4c362948acce487ffc363c0da0ce561bae8dda437721b601b6e0dbb072381c701cbe787e1b6c9b3927ed26060ca50401487688fa85832bed842da1bb82e6232ad0d8c0da666430cab47ffa1a091a148d06068581ab01afe0d8606cf01b500ca4b37e0ca333790a550632031a0198162420ce60b9304f21dd7052a429c0403d4224137a0a54862119b4018a11c8e8724436c01b681bf40df60275214d026f414a90a6c100f4d5f84ea941f8fff823c2282c4ffc195966b28ccf4392218600db4071215bf0c3f36a124af0cad24d619a8a1b601b8e0e47126ea6a14a1ec375c1cb424dd50d9143d870bac5110db80c060725a4c088f506288633b3228295218618c24373d0dd286d806db838d81cb40e4a19849e1f8200a232813fe84fe423c26e7d12d60b6f041521261109ec60a0a5490de0dd926891146c059902cd02bf908f08466660f08fa4295229dd0a148a3620730c6a0330219045d74173117fc0bfa175d047420c9083f12ef0711591f87128200a10f80b720498441f1ab2847d219590cf404a10a5108fa424b044086dd24fd91b760e3b05cd218119184100511f4871c471da36dc1b760dda06dd020a9112c1242080288fa429522e690cac8e47439221b600db40daf06df8375c1bde0e26071b039681bec082a42482136865c6861e061f82efd199e896a3417040142952195965b28a6f029a028e8199eb14945c3a1de847d22e6909bc896a0a1302efd156c0afe449f88578200a23e90a54862119612391d0db00daf06eb837e810548490444b0261cd97c313d0c0879aa0a54b2a9429b014e0201eb23c472d2396d0e5c8e5f431081b600db40db706dd87a7c0df40dfb06db01bb809c0b2510a1304ec994e0c8dd64688628431521b600e388621060781be81b6e21e246f925488200a14a9173486564723a1c910db006da06d78375c1bde0dfa0713038d81cb40e6706ef837d81c34071203988c92464ae326643108c9c809c084b404b50509810548bbf4f82213b10c080a4e10fa0333d15cc867050faa164054f423e90a548656429a01470147404904667ac525170e0cf6459d8afe8200a2e690cac84da18c8255c4137c8ccf425a025a8187e0b87041522efd156c2bfa0802b251026d0c641137c889634ad0401447d214a9112e044c0415212410968c60e0802852a4535829bc137e84e0426d212d0284c06213d2b06d8036d01c9191bc403d644a8e5e426d21b706f9c38d81cb4100f05cd218a10c548bea06078bbf871b21c711c7686d806db836ec1b8e0dda06dd24dd8fc20e368295214e108a437e84ebc20fd56c4100511f4852a432b21470147404904667ac525170e315202149b4a82952c5bc32b423e90a54865642930293809208dd7437721b601b760e47072f86a0031441731195686524328a31a818ce0c86032223fb82002173109520e6f03ab03bdc1df60f06078581e298f9c2f9c5d7447051a5c8698434ca34181a160d0e069f035981a140d8f13008134909a2b17405d72c4b11214693c6c3411c18a5423e90a548b9a58a20c68c11f4852a45cd219594980a4180723a1c911c9486d8036d036dc1c6c0731072b02efd18ec0ca646478333d146e315010dd0a77829522e690c300c2e10f10c6d862c48bbf45258323c1c6e9bb2436d01cd18cc414a90cac8c060324893011c8e8e4b436c01b701cb40e67070b8333d1496319814ef0dd7589921b60180c931a0c0c0bbf58a6238d9146e06d8053ba1cc01494315009211ac01c6d08fa4295214d0146c0cf645c3849087238397cf15c23e90a548e47439221b600db40dd706f7837d8092084da028e09bf851b9f39828e04e0856f057e837d237d90db006da071b01c906248861e0c5105cc58b90c5d0175cb12c12cd0400516d05cc820026d4d12be890a19fe067e199f052a453ba27fd0a0c13da17348bbf4f238c1a84af04e0861b8188409c839ea17348656461701860d5ec23e91bae0dff07050124113d681021a160d8f4c0306564667a31fc0c8c329a170e545e199e8618031c816e43384188426d487891134437823c42e1c251419590de00e5a025122e1c667c1c251c2e86d8036e038d81c96c4920a528a3e04bd0299d47f804d14356278f9300c2299114e8449043d082a86eba37690db00db7072381c71892410010b9886a106b50134509a485f4041b056085cd293010c0c2efe08f885294655a19810b6c8ce704950a678200217310c0223f41875ac3b8621004d24268a2f2c0962065246cf21b451a0c0d0e0341035a916c411f10a528cab47ffa34f91a7e86a04350a34180d080d0b0687036980d800d5b036201b440ca4865143190198119cc0ce702e4a299d125416da0b9885e605e5224482e628fdc619604d158698c3850980309945d7278f86afc10010b98b0b4020621a091a1e8d0603440357c1b3c06c905478194544822eba0b988d6646b5234181a1c06c60368888cc5d7411f10a528cab47ffa34f90d4086a15126234181a160d0e113ea1b041ab606d106570194948160cd603350299d0b92893a0b8105cc5856013490d42a24c468702f9c0da21946080085cc44af820d80ac085f405d721b191b1c8d060342036681b3c06b203292194515548c6e42cb2410820021008084c78ea09c83d6a0a52852a42e6232ad60728cf703408c211175605d6062b819701dbc0b9e02e903fed143eba720b988cab583ea17501754065e076b2b9a982b8c170444a3076476781e045816a23e080085cc583823aac080805d05d950400423e2173152808807023f01dc90c0223f417c60be611acc8d6a46b5a34181a1c0688036301b440d4488d60a528a1f03f081dc81e2eaff60a52b050450f81fd80fc20772078ba936820021731608e8a7a053d83eb80fc28abe43009bd8982223b3c0f02afb60800b03d181fa3aac0808bb2a526c9e0a0ee505cc42e806ecc0ee4a4da0800847c4294abbd908140816022a022a8115604560457012100e6c0ebf03b403b581dae0ede076f8201c080c047e02400b10c0b988cab47ffabecd6000076658018bfed1736060013282bc8d0a88056246830342c1ad6869e0363036981aac0d5b036201a20172e86a202da0134909a2a3990cc10529450f8bc383b943ffd44c485b20543841c06c3c32ad1ffe9e0a03b92bf890bfc26014363236391b1e9bee068301a101a160d6606c301ac80da80b9745cb216d00cc085be05550bedc55f417311ffeafcb46b321ad11ad68d06068581a201a340d570363036981a3e06c4035102eb9172e8b964268abc14097c088f08a305cc47ffa15890ac28a9f17dba34180d5006c605d7217d017cc04d1428201a811d768d0b17b6a1b1016ee2e5a1ffe868e06c307b40229414a50b988fff47652be000ee48a1f030088fd05f1823f705cba2e595f308d6646b5235ad58320d06068701a200d8c0da6036881a88175caf8d258105cc42b121585151e8d5f4358234180d0806c6069f82eb90be813460b988fff5791a342c0d880b975790019490da28d0e0350835a9326c14a55e48858a17b1228681d768fff57b402e5916ee05aa03250239c0ca88729436c01c501c5e0589167f05aa03250239c0b429b0a0ca90d8746c521a101a1c0d17034826d882e623ffd5e562f5205cba36190d888d8a46830342c1a1c0d1a036301a800d6806904c7b0fff45b30173119568fff579782eb95e628d06068d01aa01b4c0660579d82e590d888d8a4685834380d4006b40348094a0228c14a919568cea06730281c161405aa075dab1350a72560a1a7c0d66582306c64683034580d1c9b620c000a8b1791a93c81a1604524346043c9784876682e621a800d6899360b988cab45e5019a80ac485b646b3a1a10360436191b0e86c4468301a101a1606c6035801ad04c02bad20a528a1a028703aed5da81d720a548b0a138f213c83ad414a519568fff4f1ea15440b7c06b45282a19811a1604be04bf8335c1ab60a4714cf040042e62bba514f40a7b07d701f680fbc0abe46b3234181b4c1435378304004294a17315d668738075703bd80f02078203c201e20080805d017652bb4d1434050e077923bbd0a54a5761dd50b564ac30fff4d6e234f90d408d060685834b81b4c06c45081052947ffa3c5d19f60a1f030088fd035b88d3e469fa1a810d448d0603420342c0d100d2e06d301ac00d880d6b148a82a3c2b14babd18ac07f407f9294082e6232ad588a8c5703160316818b6065c065d03a980ee007d107f503fcc173c05d20657819685af8ba6e5b28b8ee08008529572822868143e050e03e123fed1edeae7642108100808008fff4de08b9ec5baeae7c05cba361d1b148684068701ac01af606900a290114908a2ac6902122c9396bf8fff824c846680b54064a0473a55e8200211f15cc6adc60de086f000818854616410b9a45c18090e56430d2e86c3a36290d080d0e06bd81a41641c100108028fda45ab04f6818ee08cf065521ca50e5886d806dd86f001bae0dd60206243781056153a08f30400423e23ffd5b882dfb171826f043780040c4545010e8157c8452434721a411a0c0d0e069701ac41b141f0f121d040043008194944980d9e4368a34181a1c068206b50a5482064100144be040c423e23ffd37822e1f0487267ec1a5c8b97468301a381af40d7f02292b1202db4100108f8ae0c46c321b111b148d060685834380d3c06a8035001a4008a484514417824dc088c049a50a1047c47ffa2e5d172c8b7b05bf0127008a2868e468f234180d0806b1036002aa80b6c8546157d047c429523ff81ffead9407fdab7601f9cadd74222011450d1c86904683034380d4806a8036603628172c893a05bf024d8140e061c03e1219280b5408e705850b13514d404f01612a52807ad4b7196bf4100108f88fff4487234b91a5e9479468301a10111604240423036181afc06c202cc017005cb48989233eb3fa08f88fff447d8b62c5b748b6a05cba36291a1c069028a50400423e23ffd44be040c4de08b698172e8b9645b38125008a4868e468f234180d0806c1035802a3c59842afa08f88d874362236290d080d0b0687034e81a9e06a0152521a4008a49a31449381248133409f635b30400430081949449804d14368a10981a1c0d6a0ac3040042010b6081ff686010329289300da291aa52a50fff4cfd82e5d16ce0fda45ab242d8294a14a91ffe8cfb052d014b80a600ffb56b9213c83d24b2fd159c2d22569c8b59d08f8ac774683034b8121c8444572504005691a20ac15142c7b07ed2b5010b622d5d46832c8b823e223e917348d2e048721264169c156008a0254400e548490436d038181c34071616a40b2481ede8c7702342d4385cd222d811740f6f463b878b90b288bda0a9d0ae71645a10e81a0c0452435b0b48068f411f11ffe88fb05b50b4c05a488877045b8883c4774100108040ae707ffa514958ee86904683034380d822c9106c52c49820027b142064b4411514b4760d080acb035c0ad787ff010e808a4868e468f234180d0806b6035c0365c1856056c45738acb967b8b4311a0c0d7a5a030400423e21a081a5c040c44872111008a28d1e4342035ec59fc0fda45ab2cfd95c88fff8b9c8fda87ffa154816fc0abe4f2185c88200211f11ffc0fff447d82da859808d06034101a281a4c06a8035b01b040818accb043b051491a3c8d1f434821a101a160d0e0349034d81a9e06b806cb8a9291b14092b42e42231909f4899a0503030ac4f84856e4565a2ae84986057659550fff454382c5d1af6868406b38361c157c85c84553815482e041a38a2943f391614b13608008ffe034101a281a4c06a8035b01ae40d7c06cc020622b28592c088b02a9040f51874897b0503011b84274100108f88fff564f234180d040d2e02062243911160b7e2985047c468b01a3828b684514685222381a166d521ffe855002de0b2e85478abe924b08ee820021a080d7c040c446b82a9c2cc410010d1c0d270229220b8477434180d1c0d7a1624045287ffa10e416ce045e0229216312338347a117608ee458da467034a410010d1c0d270228a211823b4100108f8849c022201268165e840c46bf21a10683c11f10928049216350400423e23ffd0d040d2e035f01031154e05984597221181094046c05c581145121c8d1e468fa1a101a160d3a06bd81a80163488be35b305aa12568a7584dca50f60b8017220800854604170b1b94a30afa15fec14c1620432a9492a19520a528a5a0297050d547f80da6436a234181a160d6606c7ac1187ffa1a091a148d060685836180da80b9754870b9685cba2e5908f88cab47ffa2de816f64fea27647a6219548b26439521b6838b41a091a1e8d060344034f81acc06c9582305cc46b3a35ad0d080688035801a8835fc2a3e0b98a6011328013450ac285f4175d040046c321b111a0c0d0b034101b180d4006b4130081589549404d2441b040c82002a12c57dca7781447a36190d888d8a46830342c1a1c0682035a01a404e341032527c1002526ca7781447a36193c7ca4aa0a5485cc4655a1838183c0c1f0308018440cbc074e03b603e680fe005ce02e8832d8571caa5702002ae4057968d86468301a081a5c040c423e253495784695608f8ab9f55d481fe92aa00f5655d90af085780243a4f848876208d0400469721a611a0c0d0b06b30342808188424031082af90c528a8715d50fd6823e23ffd093805c842d9018841fac862945ab241b823e214a51ffe8cfb050f81804172c8b9754ae01270848c14a51ffeab9903fd233ec44bea1d608a2868e468f234180d0806b813e1299e846b15668543a53c821d041194274100108028fca45738a9650804082b152d09b681054847c4294a3ffd56a08530052b82868143e050e0de083dfd0ff48f6b538f03f590a8c0abe42b122a7c13362b64155422e59172e849c05b3824391a5e8684068d83528138c7c3208f8852a46c32362933f68d060687023ec0d20221d0229211451eac87a2421c0221c0c420524030d014690edc11f111f4852a5431a18040ff4ab2d46c32362933f68d0606870126411f60690110e811491eac862103d1218a50c34271e0723a1c910db006da06eb839681c3407120248243785574851c43e92b011583234181a5c2b21421c811491a3e8d0b035a02af90a8caaa608f8a21d048723d59093206210314a391d0e4886d8036d038680e242aa9423e23ffd0b140546055f21ad11a160d1f0229211455574849c02d885c8820021a381acc0452420c0abe820023ffd153e0aba15542221c55662ad24697234bd1a0c06840347034f81af406b2022922aa90870082f0417013390f4484bc030d018a94e3c0e47439223f590db006da06f7837e81bec0e1a03890ab5d55b01ab242d8aa5c955a0b9a8295226f909c084da429a1e45823e23ffd121c84990223012701eac85c84310816c40c528e47439221b600db40e1a03890aaa50b142aba022921a391a0c06b154250b9a421c01e890c341efa457322f6854f410e408a4868e468f234180d0806b106bd82aa954be271e1fad047c4294a3ffd28f204514347234791a0c0684069b81a900d62068906bd82aa954e68491021c8a97c1facaa8c07ab21391138e8a5a04cd02e5d124c20de11f4852a432b23ffd0c4208970314a391d0e4886d8036d0375c1c4c0e5a0f3221cc409208afe430d02ddc170e05c84667a16c41474450608f88529429523ffd121ca21d05bd83d59172c8621044b829680c52951d0723a3dfd0db0052404c7037e827643ffd16ce045e02e422cac2c64a95c295414a954ac84f20f4504004294a3ffd548a07fa467d8287c0c02296755252342c1a3e89b6080086a0035a01345084c15860800aa2c4697234bd0d308d0603420342c1a2c068e06af835981b0c06c2068501031080084524228a1090157c8a8f54c9043c830c016e4573410010a52a9fa020621a091a0e8686468301a101a1c0d160347035381acc0d1b06a501ac80d4c04524228a6f0108700a5a0297014c054228b2a1555047c429521585087888fb02490223d0f4484e114a6027190c3409ea04cd018a913e60e47439223dad0db006da028d037bd0e1c23e90a52852a54efa295c1434050e138903dfd1ed68f564292018840c528e474725a1b600db80dd706f7837e81c2e10de053ba1468146c04d9367b040054c2a34180d4806c114e921098084809c7533b0e47472521b601b6ea65608f8852a47ffa1710535286c446c52342c1a1c06a0035a01a40157c9a31422921145150c095e021c011101114271e048723d590922062103d1218a50c3407244725a7c050db406dc02930252c0e24071a070b829dd53182b9a531e0451468f2347d0d080d0b035801ad0157c8a8f54c9088741eac86210314a391d1c9486d806db838d81cb40e5602d51195823e23ffd11f6a62208f8844414c5890e851d05ba87ffa9c781fac8b6702e422ca82e0411f10a548fff4347034f81b0c1a3142292114512bc04380443811101114090e47ab212500c4207a242e4218a50c340b770723a7c050db0094b029301bc008e2128a0818868246830357c1acc0d8606cf01589172e8652458b0a8f8200234b90d308d060685834f81acc0d0a0268a8b5c2b0c10010a528a1f030081589106c134a0a528a3e4839047c422921145087293a20a54a93a1452a13c80f4407a002002a12c500e040c46852a43d12fc18381fbe293605850fcb9488898045254293046972a4b547aca45552408da64545034181acc158a0b988d864362234181a160682035a079500ac48544175d0400548aa36990da88d060685834f81abe0d6606850a42c206411f119568fff4a1a9b8486c7a6e391a16683208f88cab48e28fff8200211f10a5285cc4655a3ffd0ac4856142aa0109809a2899f429801798172c8b9745d72363d371c0d0b0547a1b508e2c10010b988d2e434c234181a160d3e06b3034281b1e040c5300815890ac285540213273a82002a2d4511e28d3146e8a32d1a5ca8da0d31040046d321b511a0c0d0b06b3034281b1e040c5300a27394600a32d1b4c86d446830342c1acc0d8f51910fff4a1a8a3145cbc980451848a8e0ac50fff4a1a84ffc5cb417314c02980a0b988d2e434c234181a160d6606c7898040ac49e3d05470bae8200217311b0c86c446830342c0d0406c6035a098040ac485614f1e81548175c8a8e0819052947ffaa2290d048d0a46830342c0d1c0d86034c01b50511e225f467d850d50ed80f9a03f801fe916140fca524ea7c5823e232ad1ffe8b5a05ad85c88200211f10a528cab47ffaa19850ea284b02062a01d16b40b5b03fb29de00b908cfb050f81b1147ee8d0b035026578200214a519568fff432f01fe919f60a1f0300889b537822863068fa158544dc10321936280c542b284b82002a16c08a49a4b468fa20d81a1606b40ac5040044178106009a49e390ac5285414260452868f21a100d70284e44e904ce450384c2821d02a28f90c10e913a43ffd507ca7781300a1b191b1e8d060685836180d3006d40a1a87c1c5cbc100108f88cab47ffaa0b916b40b5b02e421b111b148d0b068701ad00d200562420c04528200214a50b98a81b4298089b53782068e468fa93c90ac28d06068582a38106c06c6035002eb90be8267e0800a816527921060106c692e080085294229289b5105e0a5a029708ff026941a3933cc7ef20800840c540123e581f342785138ea34180d8c0da64e8d04004294a173117348cab47ffa9dc10bfc277813c2a3078183e0610030881d380ed807f0065b09efd0d1c8d1e468fa34180d080d0b035201aa00d9c06b8035a09f25153e0aba021201098154e084b04e3832281eac8b0a031083f29346c9afc42d903f590f448b4e0ab00608c177e86480d8703dfd14340a3f14150abe458503f29150e0fd645ab173984fb096687ffa21d816d42b6a0800847c4294a3ffd08a28452444581090108c0444044503d591614062107e5221d8121c87a24697234bd0d308d0603420342c1a7c0d6606c3035f80d840d77055f22a18150e056a07eb22c3c0b908b9742e0214c00b309a3143200257816ac06544394a39590db00db706eb837e81c6c0e5a070b0392821bc1b46223f047c47ffa98050d8c8d8f4d8e234181a16068e06c301b5008a494353d1b047c4655a3ffd16b40b5b07ef01721445098060800847c4655a3ffd4e3a8d060363036981614275c13a322d6816b60fc742e421b1129a48d0b021201ad02b0c32ad0cbc074e03b601fc01f94a75002b122a1c1fac8b4e0ab014fe8200214a50d688d6b4de0a342c0d100530068f81a8929f410010b9894351136a6f041a3ea4f242b0a342c084c0554035002eb90bcc267e08f885294295232ad090c0511028902898144e0e86075f01d800ef407c403e503e5c0f980f9f03e8023fc09040659065b8981d159c257f4e310b564dd3040043470359808a284240ac3052a536da9b841f4c86811304270e84bd8222808a299dd09c526014363234181a2c068e06a702c280800852a483709b610f38861a03152391d0e488e4b436c01b680db80dd706f7839681bbe0df6070b8437808a484380417020bc13e60f5f428d029dd137ea1ef09b5241b1256818a549e650f61cb4a418436c019209d8c14a51ffe8cfb13032299d2e4c1b1a4c309b2e1b74901849ad043c08a5052947ffa33ec14ce86ac46ada34181a1606c6035001b404c0a6b8a080085cc5334a9a684d4c106e135d234f90d448d06034401b181ad60bae42b0a15890aa89a9e080085cc4269213454d568d66435a234181a1606c6068f82eb90980040c441784528200215850ac4842602a3040c82e623ffd0d048d0f468301a201a7c0d66036481345175c85f444a30fff454589a510d44868806b59e798200214a90b9884d24268a6d2009620bcb07afa1e710a3404f2030d099d44cfc8d060341010310842097b110686b083d3414a51ffe86910356035e84ca084600533a17182c7410011ffea66e020621a091a0c05844ca104004213021280ac09eac08ed0fff42c2010014c96a650468301a084cae86a043512342c0d100d1f06b5811450ac4856145471ef082002173109a484d142f3012c449e46d560b988d3e06b3013490bcc158a0b98a63b43412341d1a1e8d06034201a200d1c0d3e06b3095041a3606c90228a94a05d7410014c648d060347034f84a8204524269220bc206410010b9886c1036302eb94c4a04d24268a13000818882f041b093c822943ffd1a7e86a0435121a101a160688036001b101ad605b602e429418f20c14a91ffe85a2130482d28168e0fa6434081f212ac0111908a021ca50db00e5a2bff052a4279079c92c20f8e8aaa85cc82e6289011796194a3c7a2eba49d4173208008fff42d902a1c4b84a51012f5234181acc0d7a06c303668157c856242e422a9c0c000b2b020621631162e88bf0c6d05cc435b01b184bac0bae4300015891ace86b446b5a1a101a160688035c01b100d4424e6026922b2c0bc82b5a080085fe0f2a22a981ace86b446b5a94150d080d0b0344013000d7006c403510103149cc04d2441782b2c56bc17314b428d060341035d80d8c144e12d602eb90bfc1e5446b3a35ad0d08068806bd8366c0d44058c458ba134913e418da0b98860002b12359d1ad686840344035ec0d440b1745e584d28200217311ffe8d6606b7835e81b0c0abe42b12172117be060005d7236390d9086c94342034380d1006c2035e0343c0b80944e02a9015d00b18840c44170ad78294a14a91ffe8b0712aba2868143e050e03dd23e991ebe8681029521e7109e4051a047d214a90c9408e702d5019510e528e56439621b601b6e0dbb06eb838581bac10de023ca29dd119486ea0c9408e70467819510e52872c436c036ec1bae0dd6371f052a47ffa2ca84a7685a212a6a1a041f4c85a40aba87c887ffa2d1c169407c84b9c8fa6826d1571836c036dc1b760dcf06db01bb8d12410010d1c0d3e0228a211c268c16c858bc10010b98a50302292114508742524020621a091a0e8d0f468301a100d100d3e06b30346c0d92250842ff078f409a284be111f040042e623ffd084808470445894150c0005fe05d721b191b1c8d060342035981b0c06c2055f217000ad417220b9886824687a34180d100d66036489418175c86003d5b05fe37df04d14f1c856182e621a391a3ea4f246830342c0a880682036301ad0175c85fe3ca924ad120d818a5204899ea33a705cc43472347d1a0c0d0b036301ad00ac4860002ff0bae8447090e84bd840c87ffa16c9261c391d1c9486d806db838d80dec145d0f450401447d27964287608a74453289c8248436bd1b6c86d806db8391c0e5c50f6488a1266436c03968287a8e4a46db81bd82442a420135f0e47498104014ac58b9a87ffa16040b7817220c52a4220c55040145cd2391d1c9486d806db836bc1c6c070e02b222b1d0a92054a05dfa1560415418a5205818aa48ec195a4942062a4723a392923b206d806db87a7c1cb40e5648bf1f10081910c006170186043c418a61ffe85b20583870082e441e100f1023fc35b91b0413ed248117350b9a46d7a36e944b086d806dd8391c0e520e3b0314a32a948fe195217348caa432a291a90e1c8db70725018a50c548bef36610401441f8119827f41005244289af44b582158415438d90e3886d806db8391c0e52072e0314a18a919548654466d10a285cd2159148a82b1e08028e574396247a50db80dbb070f037588edc2e690cac8caa5229065485cd2386c0e5205644563a32a90ca88bd705f98bbf863b018e489742e690cac8c8f0324913b82002134509a4897e04af840c8314a9090315436bd1b7486d806dd838ec933419591ffe85c4120d818a50c5499d34394a1ca90db006da071b039680e2c071a0a1e86770164c8cde16ed16b82b47241b0314a674d0e5286d8071b0396881dc36dcbb941864185e878a0c300c2e43c5040145cd225ac096c508a12f4271a2180151648ec9e9f85cd239690e5c86d806db8391c0e3810b50c5505cc4655a3ffd0cd40632445505cc4655a34f90d428d06068701b181b4c06d10330219490ca2863206438bae831004ea8af0852985d7219811b1e8d0b0da905cc46c3288e8362410010b988cab47ffa8ce4479c8bab062b831680ea20ede05cf017483db0a24c06cf2367d0da084d24268a34180d080d0b0341034b81a2e0d3a06bd8347c1ab606c41169a8b5816ce05b20206210f0108e227a0800847c4294a173119568fff51d1220581154045604570201c47208d9e46cfa1b451a0c0684068701b181b4c0dae069d0353c1af606a106b50134909a2a391058da2c690bcc0b6605d7225990cc085f405f3817c813ec8561452b02e28675c100108f8a38e44330219c100c239043682342d113c14a50b988bae42580146414ce8522029004c2831a1b318329218d1180c1731464623854683034f81b3c04d14328a2f9d163432ad0d040d2e06bb01b181b4c235711bd819494676788a080085cc47ffa367d0da086d143420342c1a1c0d1706bd8347c0d8806a102e4a134909a2a360020621300108e22b005d7218d00bcc058e4f85889e8200232ad1ffe8419041b016310b1c85884633108f8200211f10a5285cc4655a3ffd16ce0b66048721981148c233b46cfa1b410da286840685834380d540d5b03508299d09a484d1428ca12c012be2242175d06514320a2c68294a32ad1ffe87880d6e234f91a7e86a04350a34180d080d0b0687036980d540d5b036201b440ca286524633031ad1704100108f8852942e6232ad1ffe8a7a053f01f7810140b9f1180a36791b3e86d04368a34180d080d0b0687034b81b4c0d3a06bd8356c0d4204d244b3231ac16368b174493013e016cc8aca0a528cab47ffa19450ca48c66063588bb412cc04d2469f234fd0d408d0603420342c1b4c06aa06ad81b11170414a519568fff434e234e91a768d0603420342c1b4c0d5a06c3835580cc08ce706730299d0b928b670a3305e6025881581084c103208008419041b0b1b8200211f10a528fff42e4a2c69162e841a04b3222f809f0090e449d0a67823e214a50b988cab47ffa1949451886340633031ac16ce0bae43632363d1a0c0d0b035481ab00d3006d43605090e4d7f8660823e217311ffe85b21146236791b3e86d14369278a11a0c0684068701a200b020682069701ad80d8c0692035c035ec0d4206960d9c02b2c175c84d24258018d00bcc05e402588163915b6849208c105cc4655a3ffd0ca28652431a03198175c86c646c7a34181a160d86036a04ae42e4c32ad1a7c86a14683034381b4c06d1033021904328c2c287e5415482b0c21e8089020aa160c0a872361042634930fff42c2217186eba47a81bb486ee46db836ec0e380e5f44b90e5f287b0fff42d902c185cbc3ffd0b086f02088c243a204e50f61bde0dfa3513046610550daf46dd21b601b760e47071d8409c315416102b0c3ffd162e8b1b45b3846082e6234f90d428d06068701b180da21ed8175d065250d984d28260040c85f3056082e623e5c1f3e14c743562356d1a0c0d0b036301a800da00bae4268a2f9c328c11f10b988cab47ffa2d6816b60fde07f381725175c9e3e1b0d0d1f113d1eaa17350fff47d701f680fbc21770fc3221e064d059e84750b3e823e214a51a5c06a4048721484088c139211f48fff42e202b7d0ae2892f0b750d0b1a1515400d29092e356504014723a1c910db006da06d7837d83d2e20aa0cac8fff42e2015c515be887f066d85ba8200a2e690a8207e010d326ae934001c461b6e37de10fc20aa10fe12620cac887f02dc8871c667c11a4415423e90a54865642930293809208ccf4465021fc0b7212620e5c8db708ef11f885cd21959187e061e357b042a15fd09bf4f78862a8200a2e69189c8e47439221b600db40daf06f7837e81c6c0df604dfa138109b484b804b7813b1177e84c810551ab910dca1b680df00df63cab06d00ca5047c4655a3ffd090c08ff032ca1a2842f840c852504908295219590e140724053ba19e46274468c350c1c991b76372e0a528fff44a521aa8300814a51ffe89de02c2010c50cd4233c47bc100517348a7f02a085718a63a35691abc8684034401b001b1605b6172f040042e626f040ac28562453d8863d0954083602f307b2cf67c10010b98a17942692861508300d3f42e801a100d602a3e0a528fff44ef01610086204d24de081a810ac2856246858347cf67c3ffd0b0885da0b086ee208620529430082778d25c21fcd49c6f040ac29ecf0ac5052a45cd21959416220e0429c029d80d000cfe10af218480c2807b644b3813793ea637da41d0861a10a0a1d180ec807c603ec81f800fac87b24807a259c1cb4872e472f21b601b6e06dc06f501be80e04070006f9826a909bc88cf026d213f9130c13da42740f6743f501f241fb609671070900f847d2195942528516074381d840fa407b044b3813790df48df6436c01b681b5e0e3606f5945d908d0846d12ce07b8075d03da8201e8e5a439721b601b6e0dea06db01c70a2ec84450834100511f4886b0437024781d4e09bf4807a45b837d4100511f488af022c8246c0ee20eba4807a13f91cb486d80e050b9a432b2838441fa862e031801ee113fc9f531c0d20fb07b5100f8200a233c3e7009af46f5237ad1bdc86d8036d01b701bfe0df6070301ba809c084fe423c221f82a7413da0cac8f8f07e781f901ecc8ccf44b38816872d42e690caca0da430901868414e3f1a41a820d5105383f190f92832e414e1f5a0a548b9a432b230980c2807b646272146812ce7e0e3ee2207b07b3a1d241d9c09670295281ec1ece87ea028d081681bae052a486f06309135e8deb437b27cc50db40db706fb0385809bc89cf14ef0401429522e690958095a04ad83bf90ef089aa430d1f87847d2195941348514028b01f180fa407b047c7a259c0c3404de4fcf9f8582952819040d0861a103da1d180ec807d903d92146812ce20244723a1b601bae0def086f014a90e488e4a4725a1b681b6e06dc06fb01bd81c2e04de44d5229dd1396136a080288fa429522e6940dc88af022c8123012360eba428d0259c3f3e7e0611f4a065448f039f912ce1f9f3ea30faa074783b2c4046818a1f9e861a3ee30b9a502ca30bc0c340bbf47b3238d912ce06d83f7d205347b521f9112ce1fbe436c1f5a829522e6940880f66428d0259c119e1fbe436c026bd1c6c0deb45dfa1b6818f655ea0a54a02a101ca28e901fc11c028541959318489af46f521b601cb440b617349fbe436c036bc1c6c0e5a05dfa51751bd686f64f98a1b681b6e073107251a9d85cd225a8177e8e36436c0391c161418aa0a548b9a45db87fa10968096707b503d990c341ffa451d02db8402886d807239fbd8200a23e91b5e0dd706f7838d8105490de0a2ea63091bd68dee461f01b680db804da06fb01cc40dd41571433824ad110fe0b1f02482237c23c410050cac9ff004152131831849221461d837a922dc333e0cac8daf46db21b601b6e0e47039704074627414a90cac9fd70fcf87e311ed40f66436d01b640dd806f806fb0396c3f5c8a3a0667a30ecc61414a90cac861a030c81f901ecc851a046787ef90db00dd706ff8396821bc0ccf44d7a37ad0dec86da06db838181c2c04fe453ba292c27b437a84d7c187862743ffd0d1c86904683034381a5c0d8a0a100b968723a39290db00db706eb81ba4a34c100511f4852a42702137910fc087f026d220a909208c3e0262011280a4c1e46189d0401447d214a90cac851a04b387e310db406f806fb0138109bc886b028b01369187c04c40627251444d542e691bd6072404d522fc8627414683f0437ae3eb486d80df507244a2f84de827f21c091c0c8e07436c01b681b6e0def071b039680e480df7039902efd09bc9a9d09b5052a45cd219590c5c0630075381ee10a34096704ff21c091c0c8e07436c01b681b6e0def06f581c901bee09aa426f26a0c26d42e691c6c0bbf42a6031ec17b6871e436d037ac4d7c100511f4852a45cd21468119e1e820f9fa21ac10dc09bf437d237dd0db00db7071b0381c38062efe135e8deb4f98a1b683e54873105b714d386d7a36d90db00db7037d070141be47cae1bd48deb436c01b681bde0df6026d04de85cd21959380a86d8071b03968177e8ccf46179a7e82e6232ad183c06100ad905cc4655a31682c4414a917348c2f030d03ea80fd08fc645dfa1a04169c55820872243a172c8b7e05bd8aaa8f84847c823e2124821e4127015dc223e1ffe8d1f036213db847d2124108947b920a549efa436c01be81c8e04e0429c0c4e847d214a91bae0e5a02482403c0a380c4e42702517c39241090206411f11ffe8b9745cb2125027b0843c46972341868b42e5d3da62e5a11f4852a45cd236bc1bae0dfa071b01241284c0bbf4293030f82764173119568c57031606508e8c0fff87ffa2d9c16cc71f60ad42e5e08009bc00228a7ad022942a3d1a3c86840d610fff42c207b010d048d0a46830342c0d30503a08009eb34695234ad1a160d0e068f835a808a2845242b0a158908487a3a11dc84764a09a347d1a1606b43d5105440ac50d6a46870d2b8f4f8bbf8f53015853d26158a1ffe8d66435a234181a160d2e03621e60871b21c710db00db7072381cb8201e18a21c14285e12de087e09c104ec444b882a8200223b908ec841a0425840c820c040c824a0b97847d214a90cac8a774d5c81498199e849042dc831bc33842e691c8e8724436c01b681c6c0e0605dfa12e0e01c16102b1414a917348656461781864177e8e36438e21b601b6e070903970403c21c8333e173486284627a403d181e6af20c4218a211f4852a46eb86a20f2fc78a45cbc10051b5e0def06fd020a909b2605611f4852a42530253c248413684dfc10011ffe8b06378f052a46e3a37290db006dc072d0385cf2142e6918368bbf4d008e3f8d9d84ec831084ec829205098567857888078a778f1e85c086c3273f51a0c1b1a1ffe858202a8856185478560835121a206b5c14a90cac8e5a07338403c199e8c3f02e08292c67b414a9146c04680a030656480799ec8a020b9687ffa36793a3a1b420ca28652432083198330423d92a7c40e6201e40ee1b9e0dda0397011e1201e0ccf42380292c09208a3637650e36471da1b601b7655f217348656430903098627c1b606dfc16d08dd4100108f8852942e6232ad1ffe8b2a0ef3210200812086604338227d0d1c8d1e468fa1a411a0c06840685834380d8c0da606cd81ad00da00d8a0de182e5d172c8bae42d9016d017f4066046731d6f8200211f10a5285cc47ffa749d081408160203012003b7e0b9646c321b111b148d060685834381a340d46035201b180d6806d0034806f0c175c84d805fd015850be80be602f8815440ca28a5e052b81145138c223e0a5285cc4655a3ffd3b420b9746c32361d0d888d0603420342c0d8206c606cd81ad00da01bc305d722fe80ac2856245f301544150e0651464fa1701143c0cae18dd052942e6232ad1ffe85b202da075810a88056a0ec3a2fe8175c86c646c72363d1a0c0684068581a381a3606d402292227d0cc084ee02df088f82e6275980ac29d7a05d721b191b1c8d06034201a380d64089f45770aaa8294a173117cc05510eb7234791a3e868406858366c0da01cff0ca3052942292227d14bc04ee0328a223d3664367a0a5286b44dec2342c14bc0d1f08a5052942e6232ad1ffe9d3902b126f611acc8d67435a235a914bc0a57050d8287c143c0d0603420342c1a1c0d1a034f035180d480da606cd8347c0da206604228a16f819cc0674026c0223d193e89c6463722e6c260c173119568fff45fd02ff8175c86c646c72363d1a0c06840685835980d6406d4055f219810b7c2aaa080085cc47ffa6e383a2c8a7a053d82af91acc86b446830342c0d880b9745cb22da80b6871f60a5285cc47ffa73d439fa0b9745cb216c816d405b40e3ea34181acc0d9a06cf06f0c175c8bfa02b12158515140be60deb2327d143c31ba080085cc46c321b111a0c0d0b034101ad0de54100108f8852942e6232ad1ffc0fff4254812a812ac0957039c03ab81dec0efa03c103c281e1c87890202020380ba00ba60e4c872d4172c8d8646c3a1b111b148d0603420342c1a1c0d2e035881ae40d9806b806cb81ad00da0069002b12158515549b2e452f013b80ca286524e5c072e8113e8aeb04470243916d4120215b505680227057a8655a3ff80ce430ea08f88fff4e5102e5d1b0c86c446c5234181a160d0e069701ac40d68069002b0a2aa916fc0aee0d70090e87ffa2da80b681c7d468301a381acc1c7842b50562823e214a919568fff42fe018041dce89e60e2d216c816d405b4077fa71b138fa8d060347035981b0c1c784ab1815a8157c8aaa435921a101a5e0da72387047c4655a3ffd1a5c0da62387047c4294a3ffd08a4889f427701270121c93594697a16f80d0869320a528fff45cb236190d888d8a46830342c1a1c06b1035a01a401dd48ae7055502af90ad41bf508a505294655a3ff81ffe8b9746c32361d0d888d8a468301a101a160d0e0693034b80d5006b1035c835d80d980da606d701a481a9e06b806bd8365c0dac0d2a035a01a40289c0eea4e0382af915549b2e42960296c14bc04ee0e050703110ec044e0c7ba7091162e8c6603270198118560ceb457511b08655a3ff838300660461582b5915d40ceb43270321809f41ad511bd0cab47ff032b81874057a42b4819b135a2064e04638281811dc237a113e8aeb15af047c47ffa5154a5142a1c37fa3bfe0e041b76463d8501823e2114908a28876024e090e823e26fd808a48451443b02439088c6fd20a5284ee03bb22d3cd3fc403c0c421b46189d0aa60ac30cab47ffa1b191b1e8d060685836180da80b9745cb216d0847c14a50b989bce452f06ecc175c8bfa0dec015850ac48a8a37ad0cab4db28fff8200217310aa80be60206219450d048d061b3d040042e626f0037821bc305d722fe80ac2856242aa02a282064151017fc158a27c63ffe1ffe86824685234181a16068e06c301a609ee410010b988a7a053d84c403c8c1510db5c14a91c6c871c436c036dc0e120dda086f0a778200217311ffe85b20543846c1172e853e0565a36191a0c1ada1734865642f48336831f439691cbe86d806dd8373c0ddc6e3e1bf48dfb436c01b681b9e06ec086f0479823e232ad1ffe86c646c7a34181a160d86034c01b50172e8b9645b5016d08e1c17311b0c86c446830342c0d8c06d005d722fe80c88194617348dea0381026a909fc84c404c302efd09ec8e3a436e07018294a32ad1ffe8cfb05ff015891acc86b446b5234181a160d0e06d301b100da20b9745cb219450b684ae6160e3ffe3612382a13bc14a6345c10320d30243a0b988da64da786d482e08cf686830342c1a7c0d8f0da40bae867b2283c4cb41800d794427032b423e90a548656430c8333d149c0a77428e026dc0920844c13af1a541c8f1b2e2ac719cb201f0400423e223b908ec845c045d9ae486830d1a8635896682f48bbf829304ec8200211f11b0c8d8a4683034380d040d2e03480114908a2843a043b022381116090e43bd01f102064100108f886c646c7a1b251a0c0d0b034401a380d300d0f0228a243908881032131e0654485ba6c1c394c38bd0db01ca6360613ea0db038fa170c062028d9069443420d4f8487219810a320a4614cf05e609a51a4f1a7d047c4347234791a0c0684069701ae0121c856c424a0ad6825804d28200211f1195686604c64836991b56840c468301a200d1c069a0d2a845182062235848741731349c134a10ec227e092084f6023409ff82002173112ac6b1a0b9884d1426722f1c4b34231c4774195919bc0cda0b230529463381460336414a513bc1e520a5289de1dcf040c44af84ce8228a222cd04c10010b9884aa02670ee7831082c28627c1b60388c37ed0db4396e199e8bbf4ac4872e8cf78571829521880149c0c4e453ba392d0db8385e16142b9a1474333e1b6e0e1614ef0dbb1cbf0e474392239290db006da06db8375c1bbe06e935330d07468521a101a1606ba06b702b28577c1959185c0c4e431014a5847d2233808f484710248210f816de1262080285860d16852b10ac88ac7471da1528155e4f9a09b213aa0a4c124211cc2cfa185615ba1cbe8dbb0ddd0c4e427304de862721864667c6984805c1880627423dd11ec88cb21bf0b9a4910a26bd098851920a548656471b238dd0e3886d8036d036dc0df40dfb0397055c4199e86202dbd0daf46db21b601b6e0dcf06ed146a82620bbf8295237a91bdc9430436c01b70129c0daf06eb81ba8d12427ac284412d04154111048741b606fd44f2c5dfc1b606f5437a90db0382a1a0c34ba342269122df668f21a36223e08a496c009a516bf09a30857427621b811b6e1bfa17fe2eba0802883e041f8501832b232a90ca886392171147108010400423e2219c1cf4902a1cff05cc4655a30780c200ad61f950400421601339108e11461c368e1e436c01b701b5e0dd7037504378d124683832b4100511f488f6447ba11c411cc04904232082a832b232a90ca88c6f21710729488311598200a23e9115e045a0244146682e6213490be0133a0cec06780b3d06d4286b0a3a09bd0c97199f0400423e2114908a2843a043b02238809c25d827041b6071b445b8807c11f111f6049c021e04508200211f11b0c8d8a4683034380d040d2e034801031121c843908a5062a438921b683924333d187e18a222dc1ca608a48451421d1550868303698a1ac1864338414a513bc3c6a11f4852a424f024f853bc411c35242e690cac863a031c101e8ce5066b90a2207ca0a9501959195486544882218e00cec071c4667a36dc397414a5337e998f0882213b81c6c86d806f50402c1e9c07aa2ac119b7472ba1b701bdc122144c3814a509dc1e6a19549104463b818e81c6c86d80379037a812ee26be080299714cc7832a922088e36471ba1b600db40dea038c04885085208560ccea16b01f2c558211f4865647ffa60d5163c0b3e45af055810e840ebf07cd01f441f1e8b0733130729472ba1b600db80daf071b194d8200a23e90cac8caa4882231dc1c6c8e37436c01b681bd407180910a10a410ac1835458f02cf916bc1560477b03e2c0f6099541f1f1968471b21b600de40dea0394826bd19548c7731610b9a488221ca91cae86da036e01c581bdc09af4910a2fc8177e863a05ed065601e7454aa11f4865642d702d7c2c8c653022088729472ba1b600db80daf06f7145d8200214a51c6c86d806f501ca4135e92214805832a912bc04bc04c503d390c620f764c1aa1430147c08b60b1b26410145e040c480ba341d088c068406a509ca8200210050a528fff4c6783e3d160e18e7421082068320086d806e7837a80e52181b44d7a48851954900b04af012f013140429031883d391eec847a4286028f8116c1636451786410081890174683a3429088c06840685835281a8e547208740a8a042f063e8229436bc1c6c18f34a2ea37b90db86362106e8d1e43420689823e234b81a6e1579121d18f10c5c8c4e85cd245010e548e57436d01b700e440dee061b22f584d7c100531ae86d806d7838d8105488ce0bbb831392f2218d8436e037b81c8c145d186d0e5722810b9a46f501ca4303689af4910a19510bf440722eee600e0d2095f04687033e80d5c299e0a5286824685234181a1606ac036a15db830d031391c8e8e4a436c036dc1b5e0e36037b145d8392239290db40db706f301bd81cac09af4655218e84bbc14a50f20850e0bb883dd9301417850c1ea620031468f3a4c11982e8200a14a50a548b9a47ffa3e3d160e0f3a4c0fa6099304606d8036d036bc1b7e0dfa071b01c280e54082a45dfa29dd0ca8981505f9817e811de0f4e442ba28f812f40887021881145208e55de2efa185345cd23ffd30b81104439521b681bcc071e02c2010c430da04ba030f02efd0c74054c06170bdb82e6257950c340438026f2114912bc097643472347d0bc00d06068581b180d400bae44bf84ce871b21b600de407290655218e812ec0f3a430d04de8295261051c6c8e37436c01b680e120721072381ca4303e0718053ba32a911de063a058f030d88d1444110e5486da0c130f3a8c09260d9306a11044396236ec1bac60ca30628e36436c0373c11cc11ea1e7498230c13a1868189c8724436d037981bec097609bd17ee0371037981bec60720c740c2f06552561c62741b840de406fa022095e583908391c0e520c4e4655218e861b4100513ae842809d504014415236bd1b7486d806dd81ca41c764502119c17770bc285e0d185417910be718028585062987ffa3ce90c340f8f458385fec2f245fd608028e364bcda1b60107e06fa1377040145cd22efd2fd8883f04dda37d90db4072a2281052a48a021ca50e548e56439621b600db40db706dd8387c1c4c0e3e036f051991c2c0dd602b30108114ee847a44af016702cd00b3605fba10c415fe84bc044396c28200a14a90b988b9a47ffa10e010760f3a430d03e3d160e179b05dfa17b82f2411404394a1ca91cac872c436c01b681b6e0dbb071f051991c2c0dd6053ba11e90b38166805fba10c415ce04bc022921a391a3c8d1f468301a101a1606b6036301ae00d400acb05d7213390bcc15b21c6c86d806e7838ac0e320729023d24c090b38195220862e6a1734863a054d830b817ac0c2f065521ca90db406de037102218210414a909e43cea08028c4e479d25df4137e883a09bd06fa46fb21b600db40e36039511048723a39290db00db7071b039588a0414a92e9885390bb1a23382ece15434396236ec1bac5d921c6c86d806e78239c23d45d551c6c86d8037081bc80df407290655218e812ec0f3a4a9ba13790c341106080295434394a1b601b5e0e0a0415211c80c94142a080297430aa1a1ca50e5886d806dd836bc1bac5cf208028e36471da1b601b760dcf06dd023d911ee8472270f16b80b9b23a9cac0414a9173486564b92a1848184c0e9e0b960313909e43d1a1c8e8e4a436c036dc1bae06e928d50d060d590401447d214a92b46886b021b021b810de081b0208012242d9c16cf099a8545811ec88f7446785b48226887294395239591cae86d8036d036dc0db80de706fd038981c7c0e6706f3037d80e2c071a070b037b82df496d32bf3040c46830682832b2333d191c0c3f029522e690cac96e744f3026bd24428c4e45eb02efd12ee8bf604dd029dd0cf42bfe0a548b9a4b6a031390c5296da45d785b7509928a4e13af0bf7459d054d039e42e69177e863a0aed22cd8166e2bfe0a5484f20e790e5a436c01ca48a04451c32b419592d7c16c4471b21b600e520caa432a218e0191e333e266a08e711ed045142672347d1a161a821cb4872e436c036dc0e52071c2a870401447d214a917348a6b0537814e42baa886b021b021b81d3c0ea7040d810402c300e764b17054582d1e8729472ba1b600db80dff0705039681bdc09af4910a5a4913160bbf425b027ac11ce050a464796668b2885a142ce6313a17348caa432a244d10c740e5a45dfa1b600bf40dea244306564394a1ca91cae86d8036d01b701bfe0e5a06f3037d81bdc04f60667a26bd29b61571030b097785cd244110e528e57436c01b701bce0dee0910a2fc80c42265e11de0b3728cd0b9a432b2550d0e528e57436c01b701c5e0e5a06f70333d2442898b05dfa1858189c862a457b815f00c9408e70b4311344394a1ca91cae86d8036d01b701bce0dfa06ff8399c1bcc0dee027b026bd244294db0b1ea18801876265e17348c4e44eb82f58132e897742e0951b8294a13f11a9c8d4f468301a101b4c0d5a2bb70b9a432b238d91c6e871c436c01b681b6e0dea039481bd01bf6072e0910a32a90ca885fa031c0333d191e067604eb899782660583d1c6c86d8037901be80e520caa463b95f5899a845010e52872a436c01b681bfe0e0a072d037981bec15f803a0257ed191e08e72bfd0b0a287b047a42852233c4f5c1959199e95710e790502027b0536c2bca1cf21cf689d74274a30f84cb414a51956868e4348234181a1c0da60357050d40cc0852014cf0b9a44dda26fd17ac25da1a7c86a046830342c1b4c0d5b0a1a8a6785cd23ffd0b880c2e02f5153885cd219592b00152a086f2375d1bb486ee436c036dc1b760e47038e0397c2268861206130c4e87ff01ff00ea00f9e03fc054a82b7615a34ad590de8200a14a90cac8a76033f033fc199e8e5a43972397d0db00db706dd8373c1b6c06ee28f50dda4377236dc1b76071c2a050e364931a1b6091344ab8a37c3ff80fd88c161e4f0ffe03aca30583b7423e911ec88f74239011c01196138f0921040145cd2373d0dd486d8036e036bc1bdc122144d7a2628131650de1b6e1c720c943bce2aa8395a11f48656428a028aca6e4192822b21952173486564317054a8655437a81b7450621c0c14061ffe8b7e12770d460352151c8295229d821d2403e11ce55b22adc14aa1c36910629050619051d09bf82952325c1496050a453ba14684f5c10c008ec940508a30fff45cb22df8aa9c19591c6c871c486621b601b6e072903970195119548c8e21350bff29a90db71c950fff45cba4f905cb4100108f884460445010310d048d0a46830342c0d1c06980229221d848742e690ca8952c19550684069b092b8200a23dd11ec84640239082a8882062985bb0591837901be812ec26ee0a548b9a45dfa25d8137689be429a0311ca8dc18e80c922efe08028729439621b601b760daf06eb8375821bc51ea080288fa44578116023d4236849dc136027141959189c86190667a191867b4391d1c9486d806db839681cac44d21bae86ee436c036ec0e520e5f232b0b9a42b222b1d155e0aae090082efd0bd418aa1cbe44d21bae938f436c12b08a37a450121bc93820e53062a4314a30b8821c23e90cac8b5e05af859e8295213c009e409e7029c814e80e7808fa432b2537516bc05b0048b82c2c22ba0aab0a56a386d0db00dc607130226857dc3ce8a6ac1ec118ee08cf0655227fd0e5486da1c0d149f29730bfb175d0c7a0ce1040046c3236291a0c0d0e034101a4008a08451421d010b0206411f10a528cab428902898533c10010d040d37035b01ae40818893b45650212c2bc4100511f48b0b0a56a45741c368e1e436c01b701b5e0dd7037511828585945e82c302e690ac88ac742a4945687ffa2c1c3f44333d0c780b6e0ce10b7e121d05b80ce104bc13950401447d222bc08b4048805cd23ffd11ee86e84375237590db406dc06dd81c580e340e1e0396046201dcc85a407672520c26048a9605dfa2ab816162b1e0b0c50e208028e1b470f21b600db80daf06eb81ba825684e2208008d2e434c234181a16068e0685011450858042e081913d5099a851ac200c323867b44cf49c444378256843d21cb40e4a20490716038d130284b50bbf82f60bbf823e232ad288c3ffe0db437da15562b1e24429426135f040042062222c0878227e1436322e155c2efe10ec089f42bb0ad7843b04528a1f0e4a864b030ec67b410010b988a7e0b1105a602b2210050b4c51120a9420aa16cc0b6726a912b8054b882a844b082a8295213c813cc3c6a1b6e1bda0c5490410c53052a44a7821ec453c15202b242efd12dc20aa0a528cab47ffa19f019f4198211f48dea46f721b600db80dd70375043780920847111ed040145cd225a809680bbf4263082a87ffa1a390d208d060687036981b1413ff172f04014910a26bd1314096b10550400422921145105c08460819068e069393f882e623ff80d680d9602b0a2af9178c180a226a34aa08f888ee423b22498126c243a08f88cab47ffa2df80b7c090e45b58660847724fb423b436bd1b6c8dba436c036dc1b760e470397038ec81dc11f108a28452424d0124848741818180c2efe200020aa13bc1e460b7c4d661acc86b446830342c1a5c0d1f036202e5d27b02e5a1b74901827ab047c4228a4f3c229436bd1b6c86d806db81ca40e5c44d209380494121d12ff49e3a1c71255c8db706ed10de829524cbc269c135009bc24e3c22720fff458504ee4172c86c4468581ad09c2c4e191a0c0d2e06d304ec00fc2933521e906d8039486548200a11f111f48b9a4655a3ffd2620079148dc843d108e20dcf437421ba9092086d8036d01b7009220daf0391037b8121c882a44d7a2dfc0968096e033022efd0cd0061e061b0c4e8200a375d1bb486d806db8373c1b6c08f74467082a86b302af9086213810f2306d81baf0401487a2373d0dd486d8036e036bc1bdc131210550401429522e6911ec8dcf437421ba50dd49335036c01b681b6e06dc03f0a36bc0e440e4a06f7020a91614131003c8a2798135e84b404b702efd0c3c0c4e48490c3684f30791823e232ad1ffe8b6a02da024390cc0869a43440dab8294a25287ffc14a51ffe933d03f0a25280a548b9a498801e4513cc1226436c0375c256886ea436e037b898cc4cd411ec92b4446f8375d216806d80394913486e7a37590db00dbb072d01cb089a410050a548946029c843791bae8dda437721b601b6e0dbb06f501ca41b6c0e5f089a01f852628082a45cd24c400f22922144d7a1318177e896a1e77131003c8a26bd09683cee1ffe8431055f235990d688d6a46830342c1a1c0da6036201b44172e92c0172d065647ffa1710880414a925e48539086f2375d1bb486ee436c036dc1b760e47038e0397c81dc14a51ffe894a095704b7c25d486d806e790f48200a14a91b5e0e5a04152233811ee86e946db83928227240ee0a548fff495821b601bae0e5a095a21ba51bac8db706dd839280e58113403f0a4960157c8d66435a235a91a0c0d0b0687036980d8806d105cba2e592580079144f3103b8294a32ad143e11a94300819450cd40ce60cc10b9a4563a15910ab044e211f488f6447ba237c856c373c11cc23da080288fa471b21c711c7686d806db836ec1b9e0dda06dd023d911ee88cb04670124111be20aa0a528fff48e902af9242412950945a252892c414a90a7210de46eba3769086206d806db81e450e38499a0802852a45cd210c40f2289e60931849990db00daf06eb83968105492440200a23e90a548656447b223dd083c04640233026bd09208deb437b224f80db40db70707038581c940a7743152409019be147a17348dea0723923e8200a38d91c7686d806dd8373c1bd40dba047ba26bd083c20aa249e8e36438e21b601b6e0dda086f0489808621e460a548b9a490f810c40f2289e60847048990db00dd7091c21ba50dd48db7036e039281bdc062a4314a4885135e8bd605f90bbf8200a23e911ec88f7446f810a4116c04904910a418c0dec8dee43f0a36dc0db80e4a072b84358314c10051b9e0dea047b210a40a5489e6135d052a45cd214e421bc8dd7421881b600f228dea0723826bd135c91bc0c55052947ffa252819568ffe07ffa2c280fa885b208d822e5d1b0e868406bd8365c162e8669185704014723a39290db00db706d78375c0dd2070e23db0401472d21cb91cbe86d806db836ec1b9e0e1b06db01bb80ac8882a486f11df836c0e478200a1ca51cae872c436c01b701b760daf070f0375881c420f847bc10050dd2070e047b210a8563c391d1c9486d806db838d81cb40e5621ad047c4655a3ffd1acc86b446830342c1a5c0da6036204704172e8b9645b382d98121c8b7f0cc1047c4294a3ffd128e04a4121d0bd602630bbf82df06608200a23e91c8e8e4a436c036dc1b5e0dd70374918287ffa16c8172e8ad648240d8786830da686870d6a8294a287c0c02055e4329235a91a1c1b460c548af702be0b3e86bda1a106c3c359d0d0835ee1a161b12080288fa423302328876c36dc6ed42e69227e195a080288fa472d21cb91cbe86d806db836ec1b9e0db60377118285cd232a90ca88c8e0324045fc5dfc23d911ee90e010550b9a432b22f5c18de0ccf472d21b601b9e0e1b047b22cec56343ffd0b44111408aa8458c168e3eae0db0396a08028e36438e238ed0db00db706dd8373c1bb40dba21eb065647ffa43a422b20b4a086787e1847302abc11ec9035158f072c487ea36ec11cc40ce0a548fff429c843791bae8dda437721b601b6e0dbb072381ca40e380e5f22310e36438e21b601b6e0729039710cf831c067088930b9a865521951191c06480667a31bc5dfc13c879dc2a585dfc44b4224644d21a16347e173486564655219510c70063a084a8ccf85cd239690e5c86d806db81ca40e380caa432a218e885b419591c6c86d8039490cf85cd21959189c90d6461f818788864435432b42d280fc290da086b0c4e829523ffd0d020a760807a1f850b4810e91f57072a4667a2efd0db4063c038f0bdb836c0375c86f42e6919548654431d109d82c922c9d19b62dda08028729439621b601b760daf06eb8375821c620aa080288fa447b223dd08e208cb04670124110548dda46db8db6872d242d10db0047106e788f685270a77847d223d911ee846402388490847d214a91296094e09210b9a4655219510bd242da2148195a1c8e8e4a436c036dc1cb40e560655219510c7042e20cac8e36438e21b601b6e0e47039481cb8189c8caa432a218e0851419591c8e8e4a436c036dc1c6c0e5a072b109c86470ccf83240bf783240bbf86170bbf847d239691cbe86d806dd8373c0ddc42521196124211f48e47472521b601b6e0dd70374909482da05ca832a242840cec333e17348caa432a231bc17de2efe19549099066d0ccf85cd232a90ca885e903230bbf82482232c47bc186479dc2da8487418c433842de8330414a91ffe8e5a472da1cb91cbe86d8036d036dc1b760dcf072381bc40e3806ee083c018a919ee0681029b01f850b0841b60a54904c0314a33dc0d02053603f0a41b8836c1a101af616320b083ffe11f488e6047b211e10b4408b6083181241112c05c20945047c4655a3ffd092208ca046581ec51f568c6b058da35e91af68d060342034b81b4c0d87048722e59172e8b7f05b3066086830d8685cd21878177e8c2f1e7706840d710d060d1d0452435c21a1068f418785dfc1b606e7c2e690cac8c2e030c101e87ffa16082bcc18a9206418a608e01242105488f7441f0564837521b7070f4375847b418781734865645dfa1858187e333e187e0618199f0529451f025e84e542e69181c0c07177f0b9a432b218a90c528c2f030c82efd1876333e08028b9a425a025a8801c36ec71dc100108f88f8b07cb01031121c8d0a4685869882952195919fc0680199f040145cd226bd135c84b404b50261c09880bbf4415238ed1b7636ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19486 23581 == neg 8 ||| pos 22 ||| neg 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19486 23581 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b92 : f 92 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 73, 136, 153, 184, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 36 ||| pos 68 ||| neg 76 ||| pos 92 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b92 b103 b107
