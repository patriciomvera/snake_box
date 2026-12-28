import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 1122313))) (.fork (.fork (leaf 22541666164743) (leaf 22541666164741)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 94018647187587)) (.fork (leaf 1155085) (leaf 42333143932933))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 112709673787525)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789794823)))))) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063))) (.fork (.fork (leaf 96216999387271) (leaf 120295719893927177397289094)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 46732801122309))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 122109329903209914249134212) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 1812094987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (.fork (leaf 51129237069845) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506572230805) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528357404677) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 57727649128457) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (leaf 33538124898341))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049777679)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971407) (leaf 129968307114532419996565670)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 29140480991253) (leaf 33538661720085))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 34638307680279)))))) (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 34638307581975)) (.fork (leaf 65425170161703) (leaf 65424633159703))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575609))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 56630687948871))) (.fork (.fork (leaf 47834057990151) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119310502109321)) (.fork (leaf 137826103698209809360273604) (leaf 99740291233316286277107722))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 59928551710733) (leaf 44535388872717)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523106831) (leaf 61028331806735)) (.fork (leaf 61028197556239) (leaf 100949364644900102929465414))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 64327672045651)))))) (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327403610181)) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 1761367) (leaf 52232641470487)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (leaf 142057860602721072089546950))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 53332287348761) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769369)) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 136903761928345)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (leaf 138003407790235))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (.fork (leaf 70925010329693) (leaf 70925010329681)) (.fork (leaf 70925010313297) (.fork (leaf 53332555735073) (leaf 70925010280529))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15369789603) (leaf 15504007363)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526567) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956)) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 61029808201775)))) (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 141303419363565)) (.fork (leaf 141303419363561) (leaf 141303419347177))) (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (.fork (leaf 66528440279095) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805189939383) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 16846119099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (leaf 4210951))) (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (leaf 4309291))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (leaf 4276531))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (leaf 4292925))) (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4211019) (leaf 4243789)))) (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (leaf 4243797))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4243829) (leaf 4211063))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4211071)) (.fork (leaf 4260223) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4424077))) (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4506001) (leaf 4538769)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4555181))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4522433)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4407763) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4407783)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456935) (leaf 4440557)) (.fork (leaf 4456943) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4424185)) (.fork (leaf 4473337) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4440573)) (.fork (leaf 4456959) (leaf 1204235))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (leaf 548875))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (leaf 1138779))) (.fork (.fork (leaf 1794187) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (leaf 1990667))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (leaf 1925267))) (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 112160387203096))) (.fork (.fork (leaf 117657945423896) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 11274772520))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 117659019165736)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 14698250284)))) (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 11677491246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (.fork (leaf 117659958689846) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (leaf 1532011))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (leaf 876611))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 117661435084876)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (.fork (leaf 136353133035596) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))) (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))))) (.fork (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (leaf 1990875))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88d061b4fca610320d189794c5fa4173a1ee89394c5e4c3f260e0c9594c5bac4ca13329851882e224653091b0f7d4f4a6468238009694c350412aa099105ea4e4a61906292984bd82c6c120d21299d1887caa7c530d4905e287b8a6c531f1b0bc3498a6138208f11eb8828ca64530af10fd987dcc4ae20d089a14c249415a60dd30b6982f4c169616eb1c644bf263fb20d389be4c29944f9316d305a54ef262da60ad295e4c311414c933c9868985cac13a60bea96e4c7b8c79820b2a92e4c24943f520ac51b644c726175a0c9904cc82274175136c9849287e141a521ee91964c2fcc3fe616d305e9833ac3e9638c9932882992519317ff059e838f4129d3f499c008320a5e930c7705d182bda4e93387105434ed261a4a1f05058285d3a46930ae105c74f52615c209b696a4c2b842d8d354985708379a4a93174f057085ada529308010578824941b5a0ce30fff82b4c3f661f7304f98222c17960cab0735833ac183637f10b95822ac13a60c3306b98342c3d960beb04658d82451120d09052282e2471121ee30fe68371413fa0b93053285cd414b2085d059082ee415da0d6906c085ef451e138898fde8b942511308010492836b419c61fff0416827144ae221090f71839143f7a089904ea87b04163a0d8106908fec242130dad04fe88024172536098578836b419c61fff0ba687d34566231110f718342413fa0b9312b8880262e6a0a5905fa8b5c26fe33e7105788338c3ffe094d0b56820b43f9a0d090f71882c43f7a3cf10fe98272c13aa0a75063a82e241a26177306198206a79e30b730ff58c4c4171124f18b7c82b1414c928f1840082ca41132170b0f8587f4c18660b7306e582e242d8209d49eb8c274c13652d71873c829743e4525718fff820b41a9129718400826841b420d809f38c7ffc3d5a082d1438499c63eba30b09d38c2c6c12b52a718fff87ab47f620b2b04fe85b4c179617349c38c7c6c1a0d28718fff826b46b421eac9fd8c338c3ffe29b11e50836b43ffe29b1132885ab4165616d305e5832ac756129b186d682bac2dd609d305e985f2c1d563ab1991885cd255631fff058682fba4563265104798274c15d534b18fff8365c2e1a08e69458c226c1d0d30b18bae82bb241630af104928338c148a0e451d504ecc61b8608929598c2494138a0dc510d04f4c6148a0a649698c2bc4124a0ce3064282a1414c93131873a8344a42631fff044687ffc3e1a16b69318c20b41a113a3185e9836ca5463258106814c8c63dfa0aec9118c31743e453c3185c4828c41b013431867182b8c3ffe09cd0fe687b8c1826081305518314a4fa30c010bb0831841a8133d184aa8381c1236087a96e8cc504180135d185788338c3ffe0a49061687dc43dc62ed19e6087aca6da31f150bba49b462ffe17ab0bb58337418c522d185788338c6aa21ffe9a68c2c6c147524d184a28344a71a3080106d682054136920d18fff8fd461a9a0af1067187ffc169a2b518684839cc3f9a0c3304f587b8a6aa30d4d05a68ea8272a332a106844a5462da61eb298a8c7ac41b01215186418b20411052e5184ea835d41a25265184928338c3ffe0e5304a987b8a78a30c010670825841a81245186d68338c1cda096d0f71481461c7a0d3d0ba74be4612420d809bc8c2004124a0dad0bff87ffc1bca0be50ff28389c1a4e1f17064b85ddc2dde085f072f8257c2ebe08df066f87c0418da0d6d0b70830dc3e9236e115888c2461802210105fd82a6c2ec20c61064d8350256230d2505ec8a842462309ad188887ab25a230af1047887dc41312291185248342262230af1067187ffc105a1fcd1308c3424119a1ee29508c30043ffe1761063087ad41a820e1b0b8d8326c12361f1b054d8381c2f0e0bfb1c008320c11060dbd057e8b204133e29e1184087ab253c31fff041687f34594221a104d64db8618020af104928349419c617ff0fff8294c1ca6095306a985e9410ca1ee30f6f833ac15d616d304e987acc17e60bab0b5985f2c3ee208dd071e82f642ec20c610f5a87b841a820d8f070d85c6c19360be9048d87c6c15360e070bc382fec19060883057e8ec041a6a3e210fe7821243f5217b091d0c5f742dba1fec96d0ca30416e935a18fe6886824b430c870fb14e6863ffe17cd05e68868615e20ce30fff87d342e9a3aa1868487b8c65430e730619827aa7943174d0f714b28615e20ce30fff82cac2e5616d304e987ecc19d61ecb068487b8c119a0ad49990c3a4c3dc523218b69824aa7a430dcd04564b48614260c7c9a90c2d6c4a43091b07034e4863ffe0dcd1f10882043d593e218fff837341c693621870d85c6c1936091b0f8d82a6c190e178705fd8d10248430e1b0b8d8326c6043091b0f8d82a6c190e178705fd8ad0277830b4d06a68cf061a120c2d0f714f70615e209250fff82d242e920d0894e0c338c3ffe0bcb0675838d46d831fcd0f7149b063ffe094d04d682b544502172a9e60c5b4c19d52cc1857185e4c3f26090c9c60c7f4c3ed528c187158274c2e5520c184e9838aa7e830bd906924bd06180216f10598834c45c812b4185d68f50415c52341848d8361a7a8308e30fb182a8c134608130b6187fb262830e610470835027c830d6106a04b90611120d410fad87c6c2e352a418b788349411920ac904444b1063e1a1ffe9a20cfe0415c5244185518204a70831fed04d183572608309a30ff64810612fa1fec9fc0c7d8c4f0237818bc98204a4f030bad047187d8c2d860e5d0ff64f60611c6258105898204a4b030bad047187d8c3e3a0ca30ff64fa0619c61fff0495833ac2fea2a8185e687b8a650316d3059548a0613a61eca9e40c31441a112c8185d682b8c12fa0b7d1e004a206760208829840c38d441030b2b0b6982f2a5e030925056287ea414b13b0185d682b8c2ffa1ffd0ff6839f41025350185d68320c11060d7d1880c5ff43fd9210185d687f743dba1fec9b00c2eb415c60c830441835f42efa3c018ff682ff410253401854d82fea48030bd306394e0061a4a0ae30ba98234c1025) (ReplayFast.packedGroup 6 0x1f070b5d85c6c2e760dfb041d829ec2e0609551a2a826441b220d410b9887b341baa0c950ff682f0c1cba095d055c820e411420cf89a2ac9c5417592455869282eb43ffe0a2d17b28f05416ca08d31c008361c170e17870fc38211c12360b1b0f8d8226c1536085b061d87cec1cf608fb057d8381c3e0e16bb0b8d85cec1bf6083b053d8236c171a170304aa88c543d9a0d91138ac26641b320a1906d48c402462b0c010b7882eb41baa17d5064a82a541b221fed05e18350411121731072e8257415720c711b824f0561a4a3c4507038241c160e091b058d8226c16b60b3b043d8361c18b608bb04bd85bec1b7609e5062a8a7924bcb28e50b9889b9253cb0c011b728a3944dca0dc10b984db9612aa0dd49372c5bc41a4a0ae30fff828b451ca08890f66820942e2626a89472c2b8c1b2216cd1c128204a5ecb16f1069282b8c112a23651c928f11246cb0c010b7883494175a0b651c008361c170e17870fc38211c12360b1b0f8d8226c15361f3b073d8381c2d76171b0b9d837ec14f608db0b81825541baa0bd5056685bd43dea09910444826e415720d4106d4820e43fda08710fb48397419f136a586ea839ec12f60b7b048d82c6c153617db05cd8241c1c763c450f7289d12414b0d250f728a9046a423c449392c8ce45ba13b259c008f112564b17870f8d85c6c5ba13d2584cc8de141905352586558b4141d55392587038241c160e091b058d8226c16b60d870623836ec748a09e5040983894704a0d9104444e09640d22ac5058d87f6c1476320497e2c3004175a0c15070a8367c3efa3e4491e2c5bc415c60e910b5a8320c1c0e0907048d82c6c16b6097b1b02829341c9a17d49562c349415c609bb04838279410a60b029262ce304101538c585a885c1c15361f9a9062c3004175a0c15070a82f524e8b16b5074882d442e06099904ac828625a8b1fd304054d5162d6a0e910bea4e51646820c3a94a2c5e1c3e36171b18ec4f9162d6a0e9114344d916120e34d1054c4e916199a3b309522c2fec15360c9b18ec4f1163efa0ab506414d1161b5a17ff056e85c7415d9304586d68338c1b0609b497c2c37343d5937859a688241a4f0b09ad16c287ab2570b0dad067183a0c13060a6296c2c7ffc169a0d4d121c4e6161c0e090706838246c16361f1b059d822ec150e0ab905b18368c10713c858ff68b2163df60dfb048d87c6c1c0e17871c0087c0a7e0b09a904c8836626e0b0cf9041c49c1615620d089d82c36b41abe0adf057648c1615a60dd31682c5b4c17a60c7318824e4161d221f7d06cc4c4163ffe1eb305958fae4135936058b7883494199216c904444c816143209989102c37441a113c0586928366c2f36091b044d8361c1b762f789002c2bc4124a0be90ff98202c17a61fd30fa582ecc14ca0e8904784d7e617662e9892fcc374473f316b106c04a7e62da631f98f59823c243f326f91f7cc249411b20d29125449be617e6080b0b6987f4c15a63cf98fd982ecc62f134f9849287ffc108a1f4d070882e2241f30801163c824925ef3380104f24dde62da60caa93bcc200415e208f10fa888de61ad608eb0b69830cc15a61fb30bd98c5e611e227690fb84f9e6124a08050ffc8275a4cf30801049287acc15e60bf304788b1e617d20de90560886e270f308010492833ac2dd609eb0b6982f4c18661eb3057982fcc1ba60e73047887dc417d20de9056089da4437308d907544fae65a221eac975cc7ffc1ad62e390bb54eae619c61fff04a6826b416561f2b0b6982f4c19d6176b185cc398c12c63f3984118bce61c861ee29b9cc5bf41725273985d682b8c157a16bd0b8148ce61c36171b064d8246c3e360a9b070385e1c17f636009f1cc5d346d812e398b6982f4c3e5609ad0f5687d342e9a24389e1cc338c2ffe34398549837f248730af1067187ffc3f660ceb19e04ff663ffe09ad1cd087ab24fb30e631decc2b4c2da60d6a99ecc34943df60dfb048d87c6c3d761f5b15208279263b30c0104308cd627db3094d04d64bb661b0e0847048d82a6c1cb608db1520833c279b30af1067187ffc19560eab0b6982f4c16560c730b758dd66135a1ead0fa685d346781335985b08350246b30cb50fff4f56664320aba96acccba412493559919487fb24ab317ff05f982eac3dd20be90454823725cb30c010fb08cea24cb30c010fd08f90254b30d250f828238a44b30d25057187c147b0134599b148e00248b308a504d28219460b326511a14833ac13d616d3061987acc57330e73174c4ce66129a09ad1eccc2cac73321f2a9accc7ffc111a09d69cccc5b4c17a60ad30fd9836cc5d3308010578823c43ee217d1041888da24533174307544f2663df60dfb048d87c6c190e178710d44c2663e3a1fec904cc34945ba21f0512104dc663ffe09ad0f56820b441a133199a8c88c661c0e3d19848d8386c4fa135198f5a89f442e360c9b0f8d82a6c2f0e0bfb1c008a2024c330af10fd98f5a464513219848d8321a44331f9104588c8a258330bf305d5892a411ba17e8940cc2bc41b5a0e330fd9832ac1a120aed0fc8822c41b2a09690b904f7a612420be896f4c2bb411ba0cab0b6982eaa53d30925042282f4414ca0d711b74c24e43f721fd89d74c26cc13a60b8a9974c7e14163122e9868487b8c1a8a34e985e28299249d308a9107487ba42f721fd89074c36b411520d39060e85fa24ed30801057887f4417a2236986c08f5a611620d0896b4c36b46b5217e892b4c20641631396993348249252d3092504fc85fe417ad3e698400836b4179222689334c7fe42ff216b69534c22ac186608ca9134c20041b5a0dc90f7487ada48d30d3b058d82e1a50d3392905ea4c1a612360e1a9034c34943ffa0a25058182794160e089b06dd4cea614c20d4091d4c5df410253da9870d835025b53091b055d4d6a649521f5d05764e6a6124a1fbd072287c6243530ae3047187d8c3d8624409354c20e415713aa98fd9829cc2da61fd304858382c7e5134a9939482b8a49532f2906d64e2a63ffe088d069b4c2a63ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x989071c8353460853a2384928338c3ffe0e6304b18390c2e863dc3075485fa417e617f30ff985b4c13a60bd306758292c3e961f2b15614f70e124a0ce30fff82bcc2de61ef30b698274c17a60ceb0ba585cac1c962ac38f718264c1d260a65055682d341a8924c3840082b043d8208f49861c36b44e86086d128e8dd0e2dc20cb693a1c8c0c6a861f6b0fe98202c2fd23f8305f44d50e15e2092506d68338c3ffe09631c818350c1c86174305a682bb419560eab0b6982f4c18960b4b063985bac45d1304386848d3a43dc53f838400836b419c617ff0fff835ac16d608eb0b698274c18660ad30fd985b2c17961fcb0495832ac18d60cb3071585ecc5d320e550576822a41a860b1d06548bf741b0209b50710821a41642092106e687cd468720a0c9181c7ffc129a3903065a8bae24a070a8904984e40e1b5a0ce30fff8398c12c60d43072182bb419560eab0b6982f4c165616eb199082ab24807080b1dfe87f4c1c861f6b04b14fff61b5a0be918ae831744fb13bfd867182fcc101616d30fe9833ac3ed61ee304118398a53fb16e10b9b4c7f616b625210fad8236c3e360a9b06fd8211c5cf932fd99ec884047efa2a4105ad8236c12360a9b07038211c42a13f7d86928cf6413ca21010f5d836ec1236089b06c382c1c42a1357d8fd08d9f24afb3069132c4e5f63f620cf90b5d82c6c1a362dd0973ec840442a1367d8600834943eca380106c385e1c12361f1b0f9d85c6c13720b3106a04c1f61c360c9b048d82a6c1c0e0bfb10808320a577b08010578824941b5a0ce30fff8af742fd20be905948a4f42da60b4b0595835ac570a0e6304b182bb41c860aab0755826ac13a60bd30619823cc18e616eb041987b8c1b0209930749824841c420a650556835241b120d08949ec36b419c60cab057683a0c1b062b8505b585dac13a60bd306598332c1c561f2b17ee87c543ffe203d84a68ff76196a09ac97eec7ffc16ea08f505a6824c257bb0dad05f98202c2da61fd3065587dac570a0aec94eec350c2e520963126285fa25dbb0af10492836b419c63b9d0b6987acc17e60b4b133c87dc411e2315d062e87e742fa21ed306e98274c17a60a1b063985bac1a120c4905248299417260e450f714c5764b3a080090aec20041b5a1eb305f9899e4763a1f71047885fa415da092105608917613560d810619820ca60bb0bf3040585b4c3fa60ad313cec7ecc6bf13b9d840082b4c3f662e9905d987f4c1016259d8bf482fa41652319d84b483602433b0dad060f85c7c5a620b4b0fa58aa762da60bd3065587fcc2ed60aed118e82fa2713b0d4304b18c2761ad608eb0b69830cc15a61fb310f64ec761b5a0d6b133c88c7618ba0e629e8ec2ab415da37790595494761b5a341d0b6987acc1ad62b85057683aac13560bd306198f072643b0dad0bff8b7a2783b0c7304198ba62683b0dad056987ecc19562e99057685ecc570a0c33047549fb6106226289df6c36b449da16d3056987ecc19562e99057682ecc5a8a24a898f6cf214175921ed8bd98ba627ddb0ce306758306c4ddb0b930f714ebb63e1e0ad716e84cbb6124a1f8f0bfc824da59db08011c76836b249db17ff160c4e3b62fca0815067787e7c7d013f6d85e6891425edb087b053d8246c11360e070fc38fd2246db39691f3c85d3a5adb0d6b05b585b4c13a61fcb0659838ac608a09310fba4d9b618020d2505d687b64168a306d0414828a41bee080f05878d4d41531306d8b788349415c60bb5165a8ceb4149a0e4d1b524ceb6509a2dad07488b8d25b5b0c01069282eb415c62c2d04828acb42f060843046b8278c549a20a517068b2b4569a0ab89656c30043ffe0a2d0598835041c36171b048d87c6c1cf60afb063d8ddd2565b0c0115668e8b4549a3c451c008361c2f0e1f87048d87c6c11360e7b0b8d829ec5a513a2d860085bc41a4a0ad10f688df32585b0c010b7888b3415a21ed1046b8ab346f1a0d251be6c2ae411720da91ce68246c1c0e1f071e228334c11a60bc29ce6c21ec1b0e38011e228241c1636097b0b7d825546ae92acd8f9d8e4d4117522cd860083494175a0ae315268f11419a60ae50f728e7542f06084317068b534569b1f3b1c1a8246c13223da896a6c30045c9a0cb904d4835042e620e1b048d8216a5c9b0bad057185e0c10860ab89526c30041c0e0907048d82c6c1c360a3b1f8283502509b0c010fc0821041702278d1bc6c3a447869278d86928ffd4788a0cd30f728234c691a380106c385e1c3f0e091b0f8d8226c17760e7b057d85fec1bf60a7b10ba829541cc224549a46c2eb415c6178304218b8341d221fff05168e0d41572350d0fea87b3415f6091b043d897526a1b0e7b06bd8246c3e360e1b052d8b7442e612e0d8b7883644706a0ab90bc487f541cf6097b05bd8246c16360a9b0bed82e6c1c7627449ffac5bc4175a0ae307038241c1a0e0b07048d82c6c3e36089b05ad82cec1576087b0f7d8361c18b608bb04bd85bec2f760cfb06dd89dd42f06084304f182ae47eea0d910bc487f527eeb1fff05168ddd63d9a36e493bac30047002247504508255417aa0d91103a4d5d615c61fff051682f5468ea0dd490bac2eb415c61fff051687e543fda095506d482f541baa0c9d1a3ac364453692475869289c9413ca25e51b72481d618020d2506b28a9042e620aa1060082954194231b51b7282b8c3ffe0a2d14dac5c4c3d9931b585d687ffc145a09b9055c836a410721fed067c8e6142f460b8c965ac2eb415c61fff051687af4137a17e306f189ce4120e0b1b051d825ec2df6099906ea836443d993535861d828ec726b091b058d8361c120e3b249f1ac255450d12e35860082eb41c2a16df10628a1a47a520e7a9e1ac349415ca3c4519e88a1a2706b1f3b065d8246c3e36087b06bd897526fab09d1047849f563e762da9047c4af563d660bb30b6987f4c1956080b16b44975612aa0bd49ceac30041a4a0bad0fff828b416ca08d31c008361c170e17870fc38246c16361f1b044d8216c18761f3b073d82bec1c0e) (ReplayFast.packedGroup 6 0xdad0fff8bcec1d0217510fa887fc4128e0ae7068b8225c172e0c570bab8380413e20bf1185d8b9ec57f616d304a5832ac19d60c1b05768900c17d20c5d073487e7418d20e630bb582f4c3e96280b1dfdc7f3417252bfb8492834941b5a0ce30fff87acc17e60b4b06b5823c42fd20be905328398c12c61f670494834a42f521785072287f0c18ba0c43040b82bb47206090507558253417a60a970b7587b8c18460a2307498265c142e1ead0fd8822d42de226eb06924b9ee124a0dad067182c944f7616d305f9835ac17d20e6304b18317413260e43103dc2bb43dc60eab05e985baa4f770dad067185ffc3ffe0c0b04a5832ac15da240305f4831741cd20c690731820642f8a0b6b0b718364c13a60aad0b998342c10d6094d043e85c443e3130bb86d682cac553a1f2a979dc20041b5a0ce30fff8852c1bca0be5040a8389c1a4e0c970bbb85bbc10be095f066f834043e020d6d19e58310c1c86174305978ec6c7cb62adb19ed82ab416561f2b0b6982f4c19d6176b0f718264c1cc533db867187ffc1b261ee3067582bac2da609d305f9835ac12d60be90731829e41b9a08a2956dc249419c61fff11ad82ab47eb60e63074987b8c416237c906754fd6e124a0d6b0bb585b4c17a624390fa58f4c246b70af1049282cac115616d3061987ecc11963d3106844f96e15e20925067187ffc3de2289b194d85b4c13e6088b0675890e43dc60aad0b9587cac115609d305e9830cc19660e2b06d987fcc2ed608cb0bba85fa417d20e630532824c415260a23070c87dc416d20849062c4ca6e3ffe08b3051582cac2eea0aad1ae8824c251370af104928338c3ffe094905e289c6e5b920aac9d8dc338c3ffe0b4d04a6825d4133e211b0f71833ac2da61eb312154846e15e216f104928349419c61fff1e158398c3f860e9304c98308c15260a2305cf831bc180a2ceb068487ecc2da61eb305f982d2c165608f10bf482fa414ca1ead061b824a42f521785045a87ec44dd7397d0746825941aca0b6504128bcaa59d70925069287ffc3f12286b05f482fcc3fe6080b0b6982f4c3fa60ab30fb987d2c3e560bb3053287ab411e21785045a830dc17621fb106a483a3418a21fcf056c87f1472fa32fd0bb48e0045e822ed89435c5ea44b5617e905f98202c2da61fd3055987dcc13e6088b060d82ecc4c560b6892d5c5bc4124a0d250fff824a4465616d30f5982d2c165608f1053287ab4186e1785045a87ec41d1a397d04b28359416ca2f2b98fe822241a6209b906788e9c41175232b849282acc3ee609f304458306c16d2222b053287d2c17a60db31315c23c41762282b0bcc8352244570e1917e54f0ae11d60c330bd9890ae11e2382b8b70830da50570ce305b48df2c15262fcb8628831626f972ced05c982ec43f320d4899e5c2bc4124a0ce30fff8258c1ad60b6b0bb587dac11d616d304e982f4c3fa60c330fd9827cc11160ceb0659838ac3e96080b0bd982dd42fd20be905a6835341a520d090f718bf74178a1f710532832c410920e1905b4827f418b1214b840082bc4124a0d2506d68338c2ffe1fff16798900c7df217e905f48fff412520b29062e839a43f3a0c6904b48378417c21fe1072387d1c104e0927055382e9c1cce0df10bf885f1c1b8e0e6304e3830141ad60b6b0bb5823ac15b21fc50b698274c17a60c3305598252c3f960ceb060d832cc1a160ccb0715821ac3e961f2b0bd98efcc501616e31a058253410fa1f19059282e4c179a38d10bd887dc43e2a2fdc9a05c7ffc155a0bcd1bf94a02e124a0ce30f7185f141c8a0a649bf9c5ec43ee22d6c9df9c338c3ffe0c43072187b8c4be61fcd0556497ce1a4a17ff0fff8253412ea087d0b93823c43e3216b506a385e143d92357d1fbe4b3ce10020af106d68338c57ba0aed0bf482fa419560aab0755834a42da609d305e987acc1ad60df3064585bac1cc609631c818390c12ea1ee304788264c15260a2315de85f843fc20b01062c82da270e70dad0476833b414ce0b5704b68af744a3a17e906948aef267672ee31ad98299c16ae23629ad9c200415e20dad0fff8dccc1d021f5106688380477260b6b0fb58274c3fa616f30665838ac101617e913c9823d43eea0b1d1799c25343e293733840082bc4124a0dad067187ffc67260c810bf08204414020b0106f885fc477260d6b05b585dac3ed608eb0b698274c17a61fd30619827cc12960bcb0fe5832ac19d60cb30b798292c19960e2b0fa587cac101617b30bf482fa44f262b5306a6825343dc628d30bd6829743f3a0ea90f9a8364c179a0a651c6887c541c7208f49469c24941b5a0aed04548351414ca0dc50f6282da256a70dad0fff82ab45ca60aed045482c7415ea0b750498826d41bea1f709729c24941b5a0ce30fff85eb41cd20c6907548814c1b260bcd05328e3441c721f749029c249419c61ee30be28af224f270d43114c4ee4e12c60d431d114ce4e1b5a36a310c985b4c17e60d6b05f48398c18ba354290c9c338c15a61fb30fe5832ac19d6261316498258c43c62f389649c20043ffe0b6b0bb587dac13a60bd30fe9838ac3e56080b055685fa417d2351306c0825a44e85351384008338c3ffe0ac10f6085dd415ea09b507218aa024c2708010578824941b5a0ce30fff82d341a9a0d090f7182f1443c60b6b0bb587dac13a60bd30fe98292c3e96080b053285fa417d20d45045487ca4633a0aec90f1c398c104635429771c249419c61fff07078f9a417e617f30ff98202c2da609d305e987f4c19d60a4b0fa587cac3ed60e6304b18390c2e862ac291b1c20041b5a1fff1b518c30c12da24030bf482fa418ba09690fce8398c1ad60b6b0bb585b4c13a60bd3056987ecc3f960ceb071587cac1b020ac10f608b68c155a1775057a826d41c863f6c96d1c2bc4124a1fff05a6835345b0a0d09122882f147dd936a3840082bc4124a0dad067187ffc17ca0815046f8340418da3a2306b582dac2ed61f6b0b698274c17a61fd30fd9833ac2de60e2b0fa58202c2fd20ea90ba1823d416ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9b1a008983a4abf09251fa08ee7c2fd20be9152f832ac2da61eb305a58ca7a54bf080106d682eb415da2e47054e825a43e9e0d810fbe8f1143e52322f0703832546ab13b9f9f4f82492573f3f4114cf82b4c2da60bf304858d8bc426e1f4e94cfc2494713e17e91f4fc7fcc10160bd30fe987d2c1766329f85328a35c1b1a0a8d0feb8d13c17dd389f84008349411520ca90b94824bc1b021f4f05a285f043efa2a4d1e224f47e124a1fff06a98299416961f4b0b6982f4c19561ff30bb58d3bc5ad13a1f8fb8823c412420ac106c04f07e1a1a241f1a0fc22343ffd241f869287f5c58820a9f06698826455612fef8492834943ffe09ef05ec8a3bc14a60cd31c0082a7c3ff20a6505a587d2c2da60bd3065587fcc2ed62d6916778d3bc191a2b250feb4b3be4ce20dac9a77c36b4433a0d1d04b14a3be1a4a1fff0f5a88ebc15f2306f1eb782a7c3e0a088d0feb48dbe4dce0dac9eb7c24941a4a0dad0fff8354c191a0a650feb82d2c2e961f4b0482828142da609d305e9824bc3f5e0ad3065582e2c3fe62bae9837c24943ffe3817054f8354c196a094d1d574aebe41d230b11f3348ebe124a3f2f06868f2bc153e0d8d054687f5c17de17f91e178dabe1656312f0f954eabe124a1fff05328a9a413593caf849287ffc1aa61ff905328232c186608ab101e4fcbe124a1fff149782a7c1aa61ff905328232c186608ab065a87c347db21ffe9497ca65c4fa1312f8b6982f4c15a60db31a274d8be1b5a17290bf4820741631322f9b36824ba445f0ac3057a4f0be681e1ffe9617cfd3c2ece0e9f0b87837fc68522651067582bac2dd609eb0b698274c17a60c330f598242c16560c8b0be5839cc5d3216b7074685afc75da0e1b0b8d8326c12361f1b054d8381c2f0e0bfb10a88bc9c127e22d112074fd3e1b5a0ce3054683634451e0ced07418260c1b06086d04b6832dc197e2a4f18a7c2bc415a60dd30b6982f4c3d660c731d874a93e2ffe268f046e8813c3dc20d4e9a27c200411e21f7104188c542609f09b105bc4813e10023e8f0f59826cc176616d304e987f4c12560e2b040582fa42fd224c306c087ac416420c0c9f47cba6411e238670fb849a3e17561fab0b6987f4c4f39228f85788d0a44ca20ceb04f585b4c18661eb30595839cc7a1e16d7067b8ec3e11e21f71055888c3e2fa20d089e87cba643ffe083705a3824dc581e360f05fd82a6c19362e569b07cb95c4c1f0e1b0b8d8246c3e360e070bc388542581f0e371a07c2534481f1fff065a837341959300f86d683074662d3ff7840082bc41a4a39d710fb8a3dc3ea20809042b82d5c19ae26510f82833ac53f21f6690fbc2bc41a4a0a0906d38299c16ce26510f828341419d60d4706e385b4c186231f8947bc2bc41a4a0ce319bb83a1414ee0c1f0b8f8d05c153d337786928d5dc2e1e170513cb4d5de1a4a3477070f8227c1d3e3429132887c141c0a0d050675820dc10de0d2f0b6987acc55cd34778692836b4686e3db70fd6839b419fe1737070285c141a0a0d6f05278aadc2d5d3db78692836b47c6e0e050b8283414472e34b70436825b4196e0d4f06d78aade186226f904788f2de5ace2cb79de487aca696f3e471a148994419d61eeb04f585b4c3fa60c330f598242c1c160e7316d38ba6411ce09d705eb8f99c622e0dd7109bc8ce44fa13e3786ff85adc685226510675827ac2da60c330f59839cc754d3437869287c1476920905050285d9c1bfe0cff0bd7823bc4ca20ceb0f7585b4c3fa6090b07058c69c75d939d7946b82a7c16ce0cd70b87837fc19fe34291328833ac13d616d3061987acc1ce62e991c6bc5b842d6d28d794cb8995c4fa21751072385b9c162e0a570fab88d5a66af3497057148d5e685226510675827ac2da60c330f59839cc2dc22e569f2bc2df46f012e57974c8d95e11ce27d0932bc3784128e08c7061385e9c12ce34291328833ac13d616d3061987acc1ce62e991bcbc5b84168d279785fb8383c7c8e3e6899cbceba416712397871785dbc2fae0c3113288bb4411e1299785d68386c1936307d048d82a6c1c0e0c8705fd8220c11c61f63072e8c262692f1efb06fd8246c3e360e07064385e1c5e2f088306418238c3ec60b131bc04cc5e10020dad0bd6828744ab21f390534838c41b01311786d6834a44b9224ed040c820745ab13a17869285ffc3e0a1705045b8a5c4129d34178b8283a3c702f0d2506d687c141c0a0d050feb87ebc125e2ce7157387acc13660bb30b698274c3fa61f8b065582e2c101620e91f3382bb44dcf099d05ce835e255cf0801047887dc43fa239f89673c36b415a61ed3041985b4c13a60c3305f98362c109609ab107482bb41cd20be904ce835e25acf17ff1f338237417561fab0b6987f4c79f13e67840082fa42fd20a690f948360254cf090b068585b4c13a60ad30fd9826cc62f13867840085ffc3f660c730b6982f4c17e60bab12768374c11ba0ac11ef4836025b4f0d250f8283414168e317905e34c69e60fa233906de82f3c1a5225c912b44ea9e10020af106928c5e43ee208f10bd78301411de16b10658888141b013f27855887dc25e4f1fff070d85c6c60fa2339048d87c6c1b7a0bcf070385e1c11061ee110a882bf47602174f049f828bc5e8e082d065a83144195a0a59059a82ba43eaa08989413c5f341019302785d68361c2f0e091b0f8d8381c1bf6204106414cf1e1b5a0ce30fff8384c14863d1c92e3c200415e20d6b047585b4c18660ad30fd985ecc1a1208f10fb888b1e1ba231509e63c5fa42e52080106d685fa417d20b290634821a4628d2f4786e987fcc1d5617e90b948b91a668f080106d685fa417d20b290b94839a414d23147922e82bb2428f1ffd06ac4f91e659209249723c36b462ba0aec9323c2004124a0dad067185ffc3ffe33b314ee8e1cc510e0dc90be485d1c12023e6905f985fcc3fe6080b0b698274c17a61fd3067585ccc1a16086b0fa587cac3ed60e6304b18390c3dc60993074982994155a0a4504a6821f42e2217189443c200415e2) (ReplayFast.packedGroup 6 0xceb04f585b4c18661eb33488c39cc92231f7121f0823c2a2230801049287ffc1ca608a504d285e9410ca26511a14833ac15d616d304e987acc165608f3120788684156225710bb887e44e823174106c055046158a3428b208c5b4c17a60b2b063985bac4b7d48118f8d85c6c5cb1501187088cca2c0230bbd0fa18344affc30c490fb857f863ffe0b0d1e1753f8617320818bbf0c5ad4487d57e186d68b3bc5ad27fc1073182fa497c30d1d23c05cf86124a0d11052282e2287c3080105788fc9c458e0d08a6f0c92a416d175e184009a484460a51e10b6987acc3ee208f10f5895882a3c31fff0fd9833ac62f20db305e9895fa9dc30801049290a847c8e34292c7085b4c3d660d8b05a594d8414ca1fd113288360415d60a6904e987ba44ab2084b051c88dbab1c30801049287e2c19d626513610829942e961f4b04e982f4c17160db329b087f4412e20d81053487ba414720978a9b0c20041ae216b106c087ca43dd20879049c5d58610020dad0fd9821cc18e616d304e982f4c3d660bf306c58212c1ba60e8b2130893a4643a24ed05ce826743e520d810b58835c414721778a930c35c469f239f8a130c36b42fd20be91f33822a4d94174618fff822347b327fa0a230c24943ffe297104468374c68520bd30452831cc41fd7fa184d687ab41a9a35d11fa85de86124a08a5182c59e8615e209250fff8299449d27e011df6834243e520b4d1b685f686124a0d290fc28efb419861f38aad0c3a8c3ef165a185d68238c3ec609c318205a6861cb60d5b048d82a6c3df60d8704c38ad02bd4372a11c3f899641c36171b1b108246c3e360b03064385e1c44b172a185fd82a6c19362658a150cf91c68523e66ae50c8e8417596ca18419839a4186609ab057659286428e0812a250c5ad4548a78c0ac50c338c3ffe09ad0f56835346d8160a193288338c3ffe09ad1f1c87ab29e431f7d07488f492ae430e8b0bc58bf228e430c010578828441a220b51068487c843f120d50a190c366c3f36091b054d87bec2e0e3500aa90cf9c4637e45218595943043e555921b31083492d24309250452826944ca234290675827ac2da60c330f599d8861ce63178ab10c7f441b01662185ec8a4ba8c4328b104715e88615e20ad306e985b4c17a61eb3063987dc41a121f3126105b086b1820924a610c32c47e4e0c7717a487d8c7ab208f8ac10c200411e225f90fb85c08615e208f10fb885f4452217fc1875585dacef816fc1975c8f364ef832cef04b155f062e363459119c51f0618022e410b7856f06124a0e450fde8344ae78365c106b587dac11d616d30fe9830cc15a6080b0bd990202cb830d2506d68258c1cc60c43068e82d0c3f8617e915ea821dcb48208f10fb8831dc13a21f31060289f542d715ac196d487cead5830dad0671832ac19d65540b160c34943eca38011ca282a62d9830d2505b28e00448d20d58b260c32ac2da6215cbc60c983c63b158c185328d0a416961f4b2860c5b4c17a61fb306d98c5e2be830ce3041187b8c19d616eb04f585b4c17a60c330f598374c5731734184a19d502a68308eb3ea0830cc2f657d419f938971aba830d250669824f416c5754185a1955063dc60823057651506175a09dd041e87fb2d2834181072894502e28329451c005450618020e0704838246c16360e1b043d825ec1a82095505e082f52f4837f8106925690619c60bf3040585b4c3fa60ceb0fb58258c1cc60a23049187b8c14862bdcb220c3494be020ae2bc20c36b419c60963073182d0c12860a230491881eaff030b650fb282b943dca3c0505a855e0619de1f9f1ee051e0618ba0aecbdc0c7b0c19715b81869282eb42ffe09ed0fd38395c2efe0aff066982f64d8014d818fff8353467920aacb2c0c2bc419c651810fff5660615e21fb30fb9835241a11518185e685f34754141818b78834941c0e0907048d82c6c16b617db051d8222414321f4504cc52a0615e209250fff82d341a9a0d0904489f80414ca0d450f94838c4138144818fc282992f1032f470b9482f4c2fd20c733a80542063d660bf32040c2fa45bfe17e8af80c7d4c16a60812a780c23f43fd9770184928349415c617ff1e638cd1c185e0b6f0fe2827942f0a174505328204cfc020c930be25d40617e6080b0b6987f4c15a635f8ac80c2bc4124a1fff074482d34128a084511175f80615e21fff06248392412923fff05565980646820e06a300c32ac1d5609ab0b6982f4c18661eb30639820cc62f17c01852297006169a0b88b600c2eb415c60abd0b5e87cdc62fe1f02bc00c2bc43ffe1eb3059582ab411e21f7106e88a4427fff0af104928338c3ffe0e2d05a6835347c520d089effc934412492dff9d0f820026bff0c5d05f4497fe2da60bd30fd9833ac3e5625be9f7fc338c14260ac29b7fc95f4190d26ff857887ecc12562cff068448bfe17a23cff99cb823c259ff1fff05588a09a49ff20c104d94e3fe3ffe0b4d0be887dd241ff1fff05698374c2da60bd305958adfe2dd609ad1edf87ab27aff1fa7072b8c5fc4e71257f8f95826b442fe1eac98bfc95f41c0d217f85788338c3ffe0bcd0be68984274ff1f7d06418a4a46a89227f86948b56278ff1f7d074888f14718a0c829c3fc381c1a0e091b0f8d8361c150e098d15a049efe15e20ce30fff899446eb123bf85e98aca27b7f0af106718ef043ffd25bf8fff89944462129bf8bec82de2637f0af10fff82b4c1ba616d305e982cac18e609ad0f5687d344c612cbf85788338c3ffe1f8d0426832b2617f0af104928349419c60909044283214150a0e8504c28309c122e0b17053b833bc3fde0c1f050f85c7c3e3e2fef1c1f87fe42ff20a9f0feb8334c2d6a3f41121fcb57c4cb1383f869289b7c5bbe0a9f066982f64156a3d5e93efc2a3443be0d8718138246c134625a096efc24943ffe0d531677829944f920caa90efc2a3466ae2b4113a48b9f24dbf0d2506d68f07c7a3e0a9f06698e05c156a2b9f12af82b4c106616d3061982fcc13560be90576831a42f9e0ad91eafc9f445abf)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29e8b494c5ee418f209391d74835c2c2530c010b7887ffce0520c11044689be4df121eb529f89e8a63e4e746106188f66411e21eb304d985b4c13a61fb30fb982a2c1716086b05f59f6843d8e4f211e2299804b8917029860090b24128217810fff822344df26f89316483554156a66c906188f66411e21eb304d985b4c13a61fb30fb982a2c1716086b05f59f6842fce3c4507038241c12360b1b06c382b6c14765c492b649c92472096ec9849287ffc108a5c00ab64c3a44fea166c986929d784460a0d97229089f7c1c0a5651070b58b26a7e20e96a164dcd2499920d9f3664cd07ca7e14cc9849287ffc1aaa2fc5066787e141a52088d06d6918044df22a6710fc9b084760a17e9060e9d3c418160a0b0b6982f4c3d660dd3157395c82e6936a4921a482ad4eba143498492836b4683e4601137c8a99ca7e20acf3b2487e141a5221f906dc9b0842fd20aed20a4c3074bc917e49865a9d182bc9357213a7882f4c141576498578824941b5a0e6f05679ffc484c16a498f5a92926af8227d0b924c3254175152498f878277c15ae176735c45712615e20d25067182b8c2ffe178504629b08410267e0112748324c1a120a7d116887b8c11863dfeb7c4c33ac2dd609eb0b6982f4c18661eb306e99d882d7131eb510989d744fa125521049f50e263ffe0c8d31845762615c6093b06c399282eb130c0105d683054142a09150f5a82954177617bb048d87c6ccd220d07044157a2617f60a9b064d89f42ed130d632b44cf464190d6689840082bc415d616eb04f58274c17a60c3304798374c1ce60d090658835c44ae21fd10fc88360289136b092f888ab9ab11317ff06fe82e541a69708985788338c3ffe082d15a85fc263dc60a4305765bc26a4122cef0755826ac17a60c330639820cce8116b098f599b2441b65730986d69cd0419c56309a3009902286130db33a045f4263ffe0cb5049f5b426124a17ff045b8201413fd65098fee8240c14060e030f6e8c7b292131eb305d985ecc57aa16d30fe9830cc1956080b04758b3bcbde16609872d9a68412361efb2e505a8261a4a0d050f8282f5aa4136ef129a0957c4195609630b6982fccfbe174098fff85c34922164099677957c288130af106b5823ac2da60c33056987ecc2f6663f10fb85ffc63f0a21f906949b08415da1ee90b6285ee4eac20c1d117f8342297e31f7d07489aa42a7e323592a9058fc61962582106845f7c61b5a17e905f483474c9824a70aaf8c36b419c6237923008398c12c60b4304a182bb418ba08231c3c87b8abde34a7105f45bbc61b5a0ce329a08258c1cc60e23061182bb414861ee3067585bac13d616d305e9830cc3d660dd334885d3c61b5a0a1d1b1793f843dd178f1bdc892442b1e30af10fff8d13c2f9a1eb304d985b4c13a61fb306b9834242fa273e0abb8c5ad43eed67718578836b4976255710bf49bec415da0e950fce8317418d209690b9a8283410920a50aab8c200415e2092506d685ffc15d20b9d046e830741a2a081d057a8275415120cc106c082c4412620a690fc295c82b4e30cab320883aaa94e30dad04b192f841cc562719d5c8e40a84e308010578824941b5a0ce30bff87b8c18460a6306a1833741d2a0e9d050685cd47dda0a2104248371414a16fb1868a82bc41b5a08a9065483474123a0af5128182752976308010578836b43dd20be9050e82bb41b3a0e9d04ce85cd4141a0a210424836041a120b152c8094042a3630d15066182bd28363081305be8340abd63177505ba85d0c126176b1869287c149ca166b1861187b8a8d631fff05588fc9c2f9a1eb3119087fd2a56317151df658ac63ffe58b1074f835fc15ae170f0f6f8f6646e320cb53ae8824fab16308010578836b419c61fff132385d743eba763104c082f242e02226905f987fcc101616d305e987f4c3f660acb0b6582f2c19d61f2b05d987dace0420b951b8c823c43ee20aad065a85f441a9a0975072a834243dc60a63042482a4c3e6976318400836b43ffe251d05f285f943fca0815064b85bbc10be5cd13a1885b4c16566dd11b8c5d0c615e20925067187ffc3f661f7305e5833ac1a121f890416967443dc60bc531e8895c43ee217913fc8832d4133e53513d208324415220c6123e058f4615e21fff0424824d4dba30cb504cf9d746a6a2380132e8c5e1c3e36171b13e8567463ffe0d4d07218b684155951d186d68338c15a60dd3041985b4c17a60c3306b585bac13562cef04b18398c1a860e432aa054b461a860aecb168c24943ffe17d13e00573463ffe17d105a6823c449fe1774b268c2bc43f6629490bc88314416a20d09064482e42c1a3755121a85034611b21ec6bfa8c34943db21f7d17b68f8d2eea30ad30be98d0a42da61fd305f98362c49da098b127454d461a4a0bd91eaf50d467e822d5f13e89b5463ffe088d04735d5463ffe088d05a3595463f8e6950a2a8c7ffc2e6e170d0b9f5a546617e0e8ea4a8c246c1c362dd0a8a8cb0bc7fed6151849287fe4afc17e518fbe83a646f0a3c44a728cb7441b1a2996ab28cab9c3d6616d33d28c7ecc19d625beb528d3c84119d4a518fff826b43d5a0d4d05a699602f8a309250bd295a42d8a30cab075585b4c17a60b2b0b7596282f0a30dd31200883fad0a30c31202852146548a4540b828c2bc43f663c8119145014611e27f918fff87acc1b6616d305e9833ac3e56265113c25ee463ffe1fb3073985b4c18660b2b04f5899443d597d91857887acc136616d304e987ecc3f960e2b0684826d471fd69918fff826b4460a4520a8c8c7cbc2d5e1fb71ecc95a447ce16e918fff8f664ff425691922c82492cd230ae30fbd8361c69520812b548c320c78fe694104a894502c5230925046c87ba2f9230bf30ff99b2462da60bd30fd9833ac3e5627bea248c338c3ffe1ee30fe68fbb291230b4304a19ab02a12336e90bb858246124a1fbd072282c62be230ad306e985b4c17a60b2b063985bac4f7d7b118f59836cc2da60bd3067587cacc1416311849282294134a17a50432899446852) (ReplayFast.packedGroup 6 0x1f2ea1c2c5ffc3f7e0b37258282aba9b0b09250bff99a14134e1f9706fb8297c177e1fbf073f82cdc2ff24b05071e9be641a1a569105469f764167d66858600824942ffe60850720825041cae0d57046b8239c2ff24b05071e9b544ad223d99069287ffcfbb20bd90f5a8365c4fbe203d074b582162ffe1fff21dc9e414ae0a088d045b5dc1618726b18ab82c7ffcb60a4305044687cdab60b1fff044682ada960b0925061c87e148a0a40e8a182c38f4aa0a1fff044693416168e0a3737cc554163ffe6505844687b5a8a0b0d292ecc5e4162ffe5e05045b87b5c168e0a37055b87cdc1c7a6f98af02c24942ff2660504528269460b1660585d682b8c2ffe5f69203c9d01413da0ded055e85af42efe0e3d0f5a88c641a0574058692836b42ffe69f90f7f8283c3ebe09af22fc82d749f322f470f7d837ec17a6091b0f8d831cc19e60d4b0fa587cac2dd61ebb0fad85e1c6c0a305d3c408bb74798e0aed06178d49419b27700a2fcd52e47932568932d05a7e6175a0ae3377c82fb42fda17830fc195a242ec56ef98f5a82ed460ba7dd9071e9abe410ee172f2c905abe618020d2505d687ffce8f259210614828a41c520af705ec9d184f1f244f9865a823daf1f309250571995e4190e0a87048d87c6c12760abb0bbd87dec1b0e0d0706da8320c11060b7d040982a8c10a62147166087de42f6e1f31063b87ea4158a1f7114a894162caf308010fb18238c3f862f4906219a9e4dcf208f10be8820c4f4420d80b73cc24943d667d910b6985b1419620a8b0fc58a6fad4f30af10b58829a43ee21ee90f599f6442e5216d30f788a062e8f30c01069282eb4182a0a150bcf8295417b275890fdd87b0c8c414079860085ffc3ffe0c41052087e9c18ce0d67071e931643d6a3d993eec8329c4fbe203d0f9350ee6124a0d0d3cdc82d1c2ff256912fb482a34fbb20ca6bcdcc5ffcf57229692f5c822dc3dae0ab70f9b838f496715eb98bff95a44d63244b904d7821dc175e60b8bd5cc2494187244b9315c85fe4ad225cb8b15cc5ffc116e0ab7285c572e6151a54b9285c9f764157d54b98bff9f764117d44b9849287cdc2ff20a8d0f9f98c44fbb150b9ab6c982e61c7a0925259c85fe4151a6e910fff822d4ad227dd90bcf9d744196a0ddea59cc28dc124a0dad067187ffc151a1eb5049b9d7441c6e0dcd04a68f0bc196a7b91059585cac3e565a713e4897c442da609d305e987ccc3ee60c0b05e5824ac19d60c1b0b99832cc1ae60d0b0f65838ac14d60beb0bd589944cee2172506529bf64e7c20d111c44905643dc60819068c85ca415da0d231b9c5bf6610020af1068492f6410325bd93decd85641b015bd98594824441a314bd9840090564e0a2091106d883602fbb30af1067187ffc60ba36af18a792944689e1eb30b6987ecc3ee609f3054587e2c19d617d906e69f564155a09b12fac55b6615e20925067187ffc3dae17f9054682bdcc622305d1b578c53c94a2344f0f5985b4c3f661f7304f982a2c3f160ceb0bec9ed6418ee09b106e682ab4beb30b4d06a68fffc1a121ee3072485c8c609d7b5986dc9f562b6b30d2504f287de45b521ebaa9acc7ffc129a58f105565f56610020af10fff83734155a0b4d06849f8041562221938288360416524de13148585663f227058a0acc200415e2294906288214478620d08ab2cc2b8c1c36171b048d87c6c1c0e178720d85c9661a4a17ff05078334c3e1d7c59869285ffc17b2177ea62cc34942ffe0bd9063359166156a2d5ea22cc24943ffe0e53045282694a2a1705986d883522a0b30a8b0fc585f6412f17f99952c92544190d6f998f5a964829f330bad06ee830f43fd96799860085bc41a4a0ad10b688235ca7317399959299102a7330d970f649982419e17d99bb4c83492bb3309250452899447c8e0ceb0b7587bac7df217e90b6982f4c3fa6321d04858362c1d160e0b10748c45c3fb1769986699dac2ad330925067189724e9320bf30bf98f91c2da609d30f628302c19d60d0b040c982443dc574998400824941b5a42610f748fbe414d2321d06c0820741222089904858342c161616d304e982f4c1516174b0bc5893a414c96b1986d68338cc2320e8306c182e0c10da1fff0446830c411e209b304e982e2c19960e2b0b9c823d43eea1f291799584663ffe4389207482234ec316e1986758a544cd117619937c9be24bed24c18a30cc2eb41c36171b048d87c6c17760e7b063d8295412aa1795278082f52983317ff320c94fc4187d641986aa87ffc186208f13fc8967a41b9a080105788249419c61fff06188f664629e08f1055687acc13660db306a682d342da609d305e987b8c3f661f73051985ccc14961f4b068482f14443270e8acf4dd18410020af1049287ffc18623d99047887acc13660db30b698274c17a60ad30fd987dcc15161fcb051985ccc17160a4b0665838ac3e9638d133d082c94108a0c450684890e444320aad3874c36043e5252b12540503a67e824f68bfb4c3a1c3ec55f69937c8a99c91514f698b788349415c6756906c282e141d3e0cd30fff838f43d6a6cc906f78223460ba2a6724549a942ead30d2505d682b8cdcd209ed06f682af42d7a1fa7072b82bfc19a60e3d2f34c8c6416056e69869282eb415c6586905f685fb42f061f8305f18359c11ae0bff0669838f43d6a7689068689be454ce48a906e792fc4a7e20e3eac34c5bc41a4a0ae335d4829341c9a0d7f0669838f43d6a341f137c8a99c91521ecf1d3f94fc42fbd6ba986929b6a419a61f0f04ef82b5c2ece650935c45b6a610020af106d694aa416ba341f230089be42fd20be9045487ca415da096906c082b4c1ba616d305e987acc18e608f10fb882f441c720d0906249b082a5530c0105d694924c252082905148d07c4df22a67245482edca7e208f73454c3a44fca148a98492836b43f0a0d291f7c9b084ae5217e920a48c872ee533645064155ca615e2092527709d5842d8a0d0905e89a4a43dd20bf30bf987fcc101616d304e982f4c3fa60a8b05c587d2c1766)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x569136d487d6411b21fe70bf393c843efa43211e2283a4416a20e0704ac83964123656c9164287fec976b0855064a8e102a76b1fff051f87f7c1d2e1f27071b87cbc8b6a58690f969a4828b6b0925046c92924159d69b58fff972d4dd6a0a3f0fef838dc3e5e088d34285bad6156a645930689ead4cd6b09670fab94d42f56b72b50bd382d1cd0a20bc6b95acd95cf96a75d134288305af96b0a5729a8572d61bc20e470b939d2d6156a5350aa5adbe244df24f21132890344f45168b586aa87ffca66a0d3706578e2a4186208f106d982f4c3e560cb5165f59cd6124a0c27058b995443d6a08d9252487d3aa66b092506d68338c3ffe57d53f1a83a0c17060cb706d7832d4129a088d06189a644134a3cfea89ac2494114a459513285f8d63ffe094d3a1a832d4124a0dad0fff9b0d43f5a0e6d0b9b835bc111a305d06189a64411e208651e5b5b0d6f06a60d505a35d0d63ffe6a090446832d4a32178358f5a824943ffe6fd504528269410ca3db704469b544efa96fd5ba308239cefab4a492aca55f5610020af10fff82f8410220da705338351c1b8e17c7065a822341862094d10fb824941b5a0ce30fff826b4d8a20b2b0b9585b4c13a61fcb06758306c3d960e2b1c6887b54a3621f75050982bb43dc61ec50b7e82c8ceb2952d585958b2fac5ab7d953faa83784128e0c27075385e9c12ce1f27075087ffc196a09250b7082d1c2ff260d58fff9d544caa97f55b7aa85d44df316f55bbaa87d5cdf317755b3aa85e5cdf316755adaa9745441324d04adaac249414e217f937cc8391c162e0a57074b83a843ffe0cb50fff9b544caab3d9904a690152f2ab41550f708279c1a9e0d8f04279f952c2ab7b110bb8505563dc21eb6bf2ac3a3c149e4655057c990943dc20de737cc51956c4aa4254bd2ac5dd4b4ab0a2b071585b4c13a6172b3d28589563dc20ac6a12adfe54954a6425069299154e8ab170537cc5515611865bc0b22ac7ffc129a0ea1065a87ffc413209d71acc8f66480ab569104d65fe561a4a479505ac87b641bb2088f0750958528f2b0d2539ca976541bce4395074b5ce561a4a16c70f9390e562e0a7d95855a89f7abb2b1eb529a89a2942f1d75959dfd87ffaab2b0925214a8375a8b2b0801067585bacdc3216d305e982f443d66097306e994982bd2b0925046c8249419c61f852c4a834a4f12a1f390f62820643dc60a13113f58a56904a08cea14ac236490497c95841085cd4141a179d1e1c5d2562da60bd30595831cc56fd7895927882492b12b092504fc91202912b09250fc2837e41862509105325fc56124a0ce30f698374c685209d305e9826941c8a0a1b0b7589bb2962b1ee304a298042a62b0dd311df9e142862b0d15074a82bb2ba2b679904735b45610020af10fff837348b4a0819388a8344412227bd906845c4561b5a0ce30f8c8e6a42f7a1ee3057685bf41a464490ab0ada854e4296615869285ffc17b209d904a75a8562ffe1eb52a0a5c856d82a52158f7085d3ac42b09250bd291162f82b3e7119408a522d82b17ff146499054a82b1ee104a75905618020925069282eb415c60cd32c72820a418520e2906bb837dc101e0b0f0b76826dc1bb217050ff487b6c13b60ddb05ed8246c16361f1b044d82aec1b0e08bb06038341c1d0e0c83044196b9416fa08130bc98214c3ec61f79068682a341b1a0c77057b87b5c3df263111ecc93c92b5cb09250571823dc19fa1f1305898238c19720d0d05468363410ee0af70f6b837e4c6226d64ac72d9d94d1cb1ee105c75239615c60a5505dd85eec3f767f65848d87c6c11360d87068383a1c5e2d676585d682b8ceaca0abd0b5e87e9c1cae0e4f06818381c12360e1b1e285b596629e3d9929ac5d5961a4a0bad0571905942f061f8306b38235c169e17052b449750282cb726535328349417b21ee106f39dac413ad6665869287c142e0a09d6ad32c5b84106d6a6585a3827842d8d72658492829c4e34a0af90bd292694954a6425069282f643ffe088d0fff87b84131e53510bc79be644fa2176105468386c1a36171b183e8cbb412360b1b0f8d8cc641b9a0cb51e1783a6c1b36099b0fad8323cf7220b2b1b0291c842da664d0a2d2c2bc482b20d1125ec83422934b1ee106275c6961a4a1fff35528269c3f2e0c4f06ec85c14111a56911ecc9c294151a4f25059f5aa96e54a4aa58f708379ae54b0d2526129b094b84a642505ec83494a14a68a53ae89be642f1e0d0529f882a3ad14b0d250b829c296532e3c50a852c2a343ffe3d99279297c96eba249c506ef53c9610020af10492836b419c61fff18a7929444d1e344f0f59826cc1b6616d304e982f4c3f661f730495832ac19d60dab0fa583734155a0d4d05a687b8c1a120ab13f008fffc14ca2219061a820d41b023eed0ffa8348c3f6a17b5057682aa4688a091913f6570961a1a5424b612c7b84131d4c258fff82234d0495425a212990963dc216c6a212c3494df3217051acc5a096ab8a0d24a412c5bc4124a0d250bff833a42dc271c50f848289c2e2e0d770f778247c163e0c9f074f820dc19a617f92582834bc1c7a0d050f5a8d07ccb8a55c585ec91162cb8b0d2505ec9f7642fde69c585468a4ba938b0cb51b8c5c7161a4a17ff2c628294c2dca7259256287bfc18ce0d570faf87efc2efe09ff3562d9744c8814ac586928334c13be0d7f0bb385adc15fe0ad705ff8e5a4ca121eb53ae89f424e8c158c5849285ffc3ffe5e450f878277c1afe176704ff85adc15fe0ad705ff8e5a49a8a0e530452826944ca216eb05e98bd1c16ba3f410f5a884c4a2a14d459fa08c24442621eb52ca29a5142d7d594584fa98ac2d28b1fff29a8824fcfa120dcd358488c14f1e15e4586929361415f20d05070290e14124a17ff3a22822dc3dae08e705a3828dc156e1f37350485f5c1c7a6f84ba22c5ffcb70a0bc7060b826bc3d5e08770b9782ebc1c7a341f0f5a9d744e70a5190b7c2c7e141a527751228295a643d6a7b85bae8838dab70b09250fc291414d63173858fff9d744196a) (ReplayFast.packedGroup 6 0xbad057195574150617830fc18399c1ace1757046b8243c3e3e0cdf063f87dfceaba4d5d055b95a241ac60b63054682be42e0a0e05068282afc169e1f6f05d7826c418624b5d0bb88b2dc52e14b5db7c489944ed120a8d23d682afafabb09250bfc8a5c4689d4d5d86c69fe62eabb0d0d3b445557610020af10fff9f4348d3a0a81074085d443ea208d1066887fc410120c0904a38345c10ae0b5704cb82c343d6a605d312e88d64eba20a96b12edb174152e1fff06e69e672d8bb1fff38f687d9ca0ba1eb306d985b4c17a60ceb0f95899445f09505d875082dc2c0bb0d25057c823942e0a0e050f828341413ce0a170fb38205c2ee21eb304d9836cc2da609d305e98302c19d60d0b05c587d2c4ca25e95352482f9af33b0dad0fff82534bfc20b2b0b9585b4c13a6092b0655838ac101a1ff50bba821748e39469d840082bc4f63a088106408378417c217e104088391c104e0da705338229c3d6a0dad0fff9d7442e4e0dcd065a82534bfc20b2b0b9585b4c13a60bcb065587b2c126a43150b6a51c761a2a0aecbd8ed58741d4e17970b7b8207c3f3e0d3f2e8e9f4762dc20d36ae8ec7ffc2e1a491d328e87b84109d651d94b882b4c2da61eb5288e94b52923b7e1d045a944763ffe75d1065a82f7afc3b0925165f87b84109e17f91b5755876124a781d04428309c162e0a77067782fbc5562441d0f5a9d74413de0ea12ff08dabc1b4a1ee132a8510762dc21fd6bc0ec20041b5a51ed06e482f24118e16e7073b82fdc1c1e0a6d05b6833dc82aa7bed23f6c5b842dad7bed8492834942ffe1fff0b8685fe417b21eb53ae887ddc196a7c9128fa8237413d208d92524836dab3db0af1068482ac4b30171ed855a9bbb2a3db0ea12a7694bb42dc21ee104eb5bbb61b1a2dd1070d8326c6c42091b054d959641c0e0c8705fd8a8c2a5db5a651bcb8fd04d9da5ced8b708239ad9db1eb53ecc92924dfe954ed8492834943ffe0a7136b6834342e1a45511a5882e7c194e0cbf0bf79109419d217f90f5a983441bbe0bd91497838141a0a096f0457944d4ee0a08d9252485b3adadb596d0b778387c113e17ef318891eb4d849596d86d68338cdcda0e8304c18360c12ce1f5734a6832fadcdb1eb50400824941b5a0ce30fff941b42eda1f3d045e832f42f4e0a570b9f9d7443fbe5fe1065a82cac7b3216d30bd282b4c724226c104ca82c541b01506da7d6966b4192e0d97318891eb495494fad86938329cc622642523d6c24942ff2305d1ecc8c53c689e4a510f59826cc2da609d30fd987dcc13e60cab06758306c2e66762cacd6c20041b5a1fff3e5682f943fca0815063682e7ceba2099f2ff0832d4129a172b2d2a82dd413a617750f65829ac18623eff056a5f2b6124a1fff3196836942f4a1725065285fe47e821ee10fc79b8b4eba20b2b0b9585e3c2da609d3065a8253415a61fb30fb98302c19560ceb06b98342cda2a4a49044758cb660ba3d992b489bf34629e344f252887acc136616d304e987ecc3ee609f30655833ac183617333b1687b84dc5b75d12ff085e3aec5b08010578824941b5a0ce30fff88d641b9a0aad246683534169a0835061a87b8c1a120bc53aca8348c8d620c510fc885c8c15da17b506c082da4195227ed314882242df9b5f250fff53f363ffe6311055682cac3e5616d305e982b4c3f664308b9e6c5b4c13a60bd30595823cc18e616eb13289fb343ffd55cd840082bc43ffe093304b982cac2f420aad05a089944dd923950bf66c3734be9a0aad041a92332ed9b0af10fff87ecc19d60d09132885f44155a21290bb854b3610021fff059594334155a1fc111589c162e99b17d10bb855336100208210738837d41b0268cd846085dd2919b0af13ca687ffaa19b0801049987accee1a17a0afa6c2bc4124a1fff14b885fe415a61ed306e985b4c13a60bd30f5982cac1a560c730b7589944155a0b4d068482ac42ee208750ffa5e536169a27051fff5a5363d6a75d1051f97f841656172b0b698274c4dfe0e2b1c7f5d9362dc20936ab26c2004124a0ce30fff83734785e5a5528889ee441656172b0b698274c18160bcb0495831ac19d60d73068587b2c10d60beb23c6926341b021fc1061082084d61a173515389ae3413fa4b14a3c6c2004c71a788d2ec65ae3615e20925068482714b301638d840c9aa34e51a0d80aec6c200415e209250bac9f05416820d1106c083424138a2618a4c6c20041b5a0ce30bff82d04ae197e8d840087ffc195a22d10558835242ee21fc13a085ea36168e08e73dc25aa3610021fc135865ca3610020af1049282d042e821f413168834241562177106d2832941a31788d840082bc43f820c5106c083424168262d0a046c20043f820a5106c082ac4ee1b17410bb855c362e8208c104ea82bd41c3a2d20b586c20041b5a0c213e4a54c3618420934b186c38dc106e5ff4be86c5bc415c609f5054694034110a0d8505c28209c144e0d170b8b839dc2dde081f070f8227c1d4216e10692820dc8c1a745504c751836124a1fff0bfc9b03416b20865046c8233c3d6a4f213f24837bad81b0d250fff98a543db21eb52790837bc111a3d9904a6988547fb9500d86929e55419d20bd933fa57fd6156a60d0b7fac30dc2dae0cb70b9b95652cfeb0925277a85d1c118e0ce70b73829dc2dee0bf70707882642dae17f920fa834943ffe6f99068287edc111a0c313fc89c7d61d4208f0a8fac2eac4bfe17aaa0fac7ffc116a5351377ac32d43eed4ef58400836b4feea0be5040a8389c1a4e1f17064b833bc3f3e0e5f046f88264186e1fff0f5a9d744133e0cb5069287ffc14e26f99068282cbc61520c3104a69e952feeb08010578834943ffe62d5057c833942eca0e050f8283414b2ea17510fa88234410120c0904a38215c16ae1f673a5a82a5c196a088d30aa565d61d426735345a9f9d41d4e17973a5a82f7afceb69b5045a999d41bc20e4729a885c9acceb53b5322c98344cd6a0c010b7882494d8ea0c110bd382d1ca96a0bc6b63adf2d46cae092505d694d44182e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee3057585bac13a60bd304b58374c52e25f412c108228a8c270ce30569833ac52e21ee321c48288c10ee7963063b5f04ea82616d305699ab0452e273c0aa09c338c3ffe0bf30595835ac155a0e930f7185bac17a60dd314b898542bfc70eab05e9831cce14577e385788249419c61fff0b719338c1c260913046685d34ff8208f705e9831cc3e960d0927718258c16ba2cef3454832ac13560bb70b69830cc11b21eb304198299452e27fe0a771c2bc4124a0d6b047585b4c18660ad30bd98a5c43ee2277922048312410ee0c773cb18299299c70dad2b3185b4c15a61fb30655839ac19d62971167790e24dde208772db18258c3ed644090fe9831dc1146080b3cb18d7fab6c70af106d687ffc18860a43369182bb418ee0c5d3cb19242461766e630fb88a4441559796384928349411b21f5905db85edc168a1fc52dac98e0c6c096e63a48488014e8c608f0ab31c36b43ffe1eb30595835ac155a0dcd04169be8c12c6094305219118c15da0ea11d8e5d18e198a09d13ad187de288c708010755826ac17a60c330639820cc52e27801133c8be443ee16fa385788b3bc2eba0aab0755826ac13a60bd30619825ac18e60833045183424fb4729712c105768e9e460bd306399328aeb475ac10b5c5568e10020dad056982acc19562971167790e241cc60b6b0fb5823ac881209d30fe9830cc2de6080b0bd9823c43ee217b10490837a441f20a43048e8f7faf9470ce307099928c14c54ca3b8518b3bc1cc664a386b5823ac2da60c33056985eccde4570a38655826ac2da60c330f59820ccde472971174c53c8e1d564a22bb91c338c3ffe0dcd371189c6af6471fff065a9bf047ce23281244854c8e1b1a0a8d0f6b82bdcba476edd23d65b48e1b5a452306715d48e2ffe5c2304335948e129a5922a291c248c14467f08ac91c7ffc135a0b2b0f9585b4c17a60cab0bb58b3bcc4e16e238fff8308c179a0aad3311c2cac3e5616d305e9832ac9447176b16778398aa4470dad075594b44ff817c23865a85c9ab847717d05b35b08e124a1fff0fd187ad4898616e122e19408c3e8e0d470fa49c5f2a04709250fff9430c1802092505d687ffc139208290614828a415ce09770bbb827dc3fee0d0f0b7687b5ce5861fe90fa482bdc136e76c324e1823da8b870ae30f6d8376cfeca0bdaa4e1c24942ff21fff06e6832d4f7225f1135848a5c4e81176c3849294b0c3fd209b7345482edc11b26edd24125cb0e176a7f42a961c376c17b61f1b044d9fda415c60d070bc38220c7cae0c82a261d630c2dc248c2ac61cd07cd18716e10f6b5230e124a1fff2861dc5f43e9208e726825fd0e124a1fff0f6b87d24111a0e3d05469790c3fd209b70bfc87ad4aa860865046c82edcd15208f7065a94c5452e27460aaa1c3a841a4a1fff2b489fa0ce8c2770505db821dc168a77290fbe913e2bc870ae30f6d8276c1bb60bdb048d82c6c3e36089b06c38221c1a0e0e870471886a42f860b130f5a8320a988709250fff9c5f43e926843071e82a349a09684384c68de5c18020bad27c183054142a0e3d0f5a916f29f075ea1395097282af070c01049287ffc1c82094138be87d2411ce098d33cc58e0e15c60b5b0bad8236c12360b1b054d830ec1a760847054c8851c47516983849282294134a08651a148a5c49dc17e83a14a82492bd070d250bff87ffc2dc208b704469580c16b2096504729380cfc066e03056987b4c1ba616d304e982f4c16560c8b04b5831cc2dd62651330a824941a4a17ff0bfc9bb749f320ddd045f85b6419b209fb06fd8273c185e0b1b0f8d8281c148e17870578824941b5a0ce30fff8200c68620aad06a682d343dc60d0906e2827f418a27f151780888c414b17e03869285ffcb2f96e0394b8998529c070ea13fbe99852ac070925069282eb42ffe70fd057c833942eca1705070283414129e0b6f04d7830c4a9fa08b52afe95a44ee0a08d90fac91eb4139e0c2f045f89f442ec20e1b068d8326c12360b1b054d8366c19b60c3b040382fec9f3253f1061f83a4416a231c9230c825641cb24bb4aafec2bc43ffe3a1706d082b4c1ba617d3376e85b4c17a61fd3059987acc12e6090b06c582d2c14560c73050585bac1856177113288e34419625e95068482d34dd921775066a87c42a9fb7f91298a8e85c124a0c3106fc823c291fb297137485c3f61d42797d0bff95054fefb09250bff85fe4ad2227d123d68386c2e360c9b1810822fad6fb0bad172c8386c2e360c9b048d87c6c15360c870bc382fec56820bdd051e87fb2f2fb5e8927cc565f6cc2a48250b6c8273ae2fb0c01069282eb419a6793d06f283054142a092705938225c16ee0aef0f778317c14be0d5f05af82b7c2dbe08410f76906f417b21eb53472834941c7a55bd057c838143e0a0d050537828dc2e5e4fbd068682a3493794fbd8492829542f761f1b06838320ca77a0ccf046c83a84904953bd8fff85df45f8a75890bcf85c34be2229712244556f6f37a0a3722dec363491c979bda472986f41a1a49bd8bcf94c54ff227d5cb0dec2a3491c941bd845a838f4d1ca0d25067496af4146e1f0506c682f6491c95abd8492834942ff20bd93a5e923941a1a0a8d0bcf9bb74ad2247acba5ec34941cca0e050682829bc2e5e5f3d052a83a841a1a0a8d2b4891eb42f3d5f3d849287ffc177617bb048d87c6c2db617db0683823a419060cb517e28367c18320ccf05be823643f0a5d892412820bca8222970bc9ec2eb415c65e3d055e85af43f4e0e57071e9f164bcd15e3d8b7882b8c1c7a46dd0bc6829341c9a1fe305538269c172e1f970f7b87fbc10be0dbf053f839fca87a743d8b7082cdaa87b0a71069287ffc17b21eb5044683a84bfba7c5134e282cfc8f5a49a4afeec24941a4a1fff057c85c141a0a5691062782abcb0d20c31046c823c43d9e7f911d3f93772bbbb1fff04a6959329bbb0cb50bef5d77615e209250fff822944ca20d2d0675827ac2da60c330f5994b341ce65edd918785dc2ddbb2971056987b4c1ba673cd298a51b761a4a) (ReplayFast.packedGroup 6 0xe7705bb87bdc2fee0c0f0487824042e020a6d05b69032c124a1fff04a6826b41656172b0f95822ac2da609d305e9830cc3e660ab30fd98222c3f160acb05e587f2c1cd60ceb060d85ccc1a160a4b0f65838ac10d60d330bd58232c71a2534b1fa0984ac2dae0ba13ea5837a4c5220b5d3524836dac2570af104928338cd45616e307218298c71fe08a3068485b1419620978b515c338c3dc60af104928338c3ffe0b950fe69bb2c154a0b2533e58288c15261735071a82164c9960a510fb885dc43de217a106188351413d208633f6582dd2cf970af10bff8398c14c60d793aca833742e861ee92ee587bc4d8e55dcb8578834241a8a49cb0bb8966041aea0a350b6a824644d8149cb8578839c410921775049a9fb2e2eaa0b550b8c5bb2ef1960925067185ffc144609930549829942e6a64cb0fb885dc42f4217d1046c85ba418fa0b1104b1835d413a964cb8578821242f6178cb873182d741d4217ff0f5a89f44ba960cdca065cff64165616d30fd99cd2c2dc216d707508ec3c15e17b4b86718258c1cc60e4333585cd2e124a534b840287fe42dae7d4b857087adaba9762912be0836da9a971ee13ca582494f496694b04f35e52e124a0ac734a5c7fe4d565494b86d683a741b3a0d34b0a5c25dc1a3e717d054f5792e180217ff062090acc18cd564bb8be825facc97717d06ff5192ee2fa0cfebd25c24943ffe0d5330b95292e124a17ff0fff9882c98960b1f38be87d24b4c94c4b849283494175a0ae30fff9d62cb7160cd338be87d24cf160bed0bc187e0c1ace0abf055b826346dfe1762b3c5c349417b20e3d247956e2e2ffe1eff063387d7c117e5e73049287ffc3e920a8d356297a0aeb170925069285ffc3ffe0af9047282b943e0a0e052b4587bfc18ce1f5f045f822dc3e920a8d2f4155a2e10020925067187ffce2fa17490fa487c941d4a1fa51ee09a8242fae0ab705a3828dc3f6608730639829cc1ce616d304e982f4c3fa60c33049982fcc12160d8b0515837ac191617cb050d8374c10560eab0705827ac71a20cb504a69c82c3dc670892c398375c1a526a0b30858eaa41032091116ac8360411aa59b2b085c20041b5a09fd17809d6543f820b2305d082bb411820e310661833d2d4173e671807893b2e41754552c398375ac41716f10492834942ffe1fff05848355c1b2e0cd338be95e0c3e921f0504735202e2de20d250bff9efcc16121709072b8355c15ae0d9706f38334c2e0a5782bdf9c34942ffe40f334f9835dc1bee080f050782c3c15ee1f0f392c826dc3dae093d06ec99994131a6c22b4f9c5ffc95e61eff063382c7c3ebe1fbf0bbf827fc117e094f045b99994131a6b7d3220920442f0d4af3a87999854f9e662f3841b82b84131d7cf3a7d9895241a4a666506699e3cc169e4c430fc75e3ce127a48f3057082ada91e76c2305469d932a1e70b3705708313a81e709250bff87ffc14e21f493db9837dc3f7e4773b8be835faf6e766150bff94dcca82a717d290a54dce18020d2505d685ffc10520c290514835dc101e0a0f058785bb415ee1f0f392c826dc2e0a72c2b0b9c7e8c58824672bf39c5b84da115e738b70822dadce716e10f9b539ce7b827673851b911cc46916673985c8338a8ce716e13a399a9cab4e71ee104db5a9ce124a1fff075087b8413ae236d0fa4832d4dd216c738bd89db3298e70e4335605d1ce124a77b30fff591ce71a21f74a239d21cc19c5787386748f522b0e75e8910809a92290e70c73073982f4c18667fc12791827acd3656fb384f082d3a9f671eb52dc05dece3ff20cb5067187ffc129a6ab31ee087ecc18e60e730b6982f4c18660b2b3fe093c8ca44609eb04568390c1d262450acd9c7f04a61969b39f9c9488a9367092506d68338c1a860e43057687b8cd5821efd06e29d652ad671fff04a68390ce11208acad59cc244a6a16ab38fff87c34ca4572b38fff832d413dd62b3b8be82bfa8567717d0bb35f2cee2fa0bfeae59c3634e7325e82a659c34943ffe1f0f392c962cc3e0a6504ac59c38f4d84568b3b699922ce124a0d250fff8294c1aa608a504d285e9410ca1f0f1a14838f486666c230f82838141a0a1ed7063b9a60c10ed433386c687b5c52e277a0b699c24941a4a643305b282b94e4b238010ffc82e1c163616bb2119836b42dc21ed72ed187f0c3ef20c7705118248c82a65953354982bb4148673c104b18ef6452e142338492823643eb20bb70bdb98b0418066cc0b219c2494e0661ff90bfc87c3ca3a61ed6b819c24941a4a5ed30f879474c3dae0e3d29919b08c1c0a0d05063b821dcb3a608f7345482edcfd0608d906948a5c415a617d30b6987f4c3d660d8b05a58262c912959d38fff832d4891231bf14b85474e1a4a1f05071e83634d8455ed386928338cc1260e650bb29ce4c2dc60c1321299a30c124a1fff2fa9823643eb20bb70bdb9762412360c3b0f9d8e41411ee0cb53d889ec8cdf8231bf043b8310c52e237d50f5c57d4e1a4a41532ca99754c52e20ad306e985b4c17a60d6b0b758258ce6126d23043b8301418ed5d538692836b4871273c1043b82bb4180a0923063b5654e195609ab0b69830cc1066297128405054e59de175d065582aac135616d304e9830cc3d66096b04198a5c4de121f710451832c4df4542538578834943ffe6623279182f4c18e617eb0b7087b5cf9460aad06e6820b41a1255a30b6987acc1ad60a6307318250c59de087704d58301418660c7704199f68ae7275d93279182f4c18e64ca334615764e95261ed72ff18b3bc1d420d2506d68338c87125f41043b82bb4180a0c77051191024b4821ee304b1833ac1a3a16d306f487acc1cf21f70b549d4744d1254a9386928338c120a0a05043b831dc14461ee3067585bac2da60bd306b583aac59de7840b449c36b4bfc6297116779ac4ac1270dad0b7087b5cbb461fc33bf197f8c59de6d1339899474452e26b13afa09cf0415d97313a30985b4c3d660d6b04b1825d4e3e96d13867187ffcee467c13230985b4c3d660b2b055683a4ce112))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e87bae89bf6aed0f7e5b06d655a1e2dc21f66b343c20042ffe4087054083a042ea2094705738345c112e0b97042b8315c12ae0b570bab97dac910e08b536bd9bdac152d4887a93d9ee6ae10f0d2504f383764bb354087857885ffc3ffe51db24838299c12ce1f5706878227c15be0a7f047f85bfccc962b8506b585dac2da60bd30fd987cac9e360d25045a82f6446b2471b051f5241e100217ff2a038260413921747046385b9c1cee0b770f7b82fdc2fee0c0f2cd583494f80e405b0fbb95dc417b27cdabe03c22d41a4a0bd90fff91c6cdde954078bff965ecbc96797b29fd8355c141e0b1f0baf87d7c3f7e0b7f0bbf827fc2ffe73fb32e899104bd060d8d0546822dcba4608beb9fdc5ffca82953fb860083494175a5b7b0414830a43dce0d770bbb837dc3fee080f0f879c964e5f608f7071e82f641a4a1fff362d833a42e0a480b361183634196a31bf0f6b9fe44bbba6e90b97dc5ad41a4a5cfb067482f64d8b55cfb84928349415c609b706ec824f42e0a1fe90f6d8376c12361f1b06c38341c11060c830fbe82df4176e08130ffe85edc2eb20ea1320a56dee8c9662b338be9e6acf5d6525b23b98277ca4f6757ab6bdc34949af70bd9238d5d5eefa125315290a923f471ad797b8fa39d48ab2f70dad067185ffcc4f6176d0b9e87cf4197a0da70bd38295c3fee0e1f06af836fc16fe1fad073696c6c3fbe527bbd1d83492c4f70d250bff964ecab7608b5383d837841c8e1f4704138249c154e0ba7251d8219ae0f77dbb2cad9b094b4e617ff2a0a83494175a73bb04f687e9c1cae0e4f06ec834f446322738b9ddd985446b254db0f7085e3afb7717ff0bbb85bbc12be423b0baf556ee10020dad2cdd85f94bd3559bbb19d9b144c4aa0801057887ffc80b6531530cd9fe44c876371928fa96954dd220b2b0b9585b4c13a61f330fd985b2c1796092b06758306c17d60e55334d8e34491764e9b0410820b4bdb948bb840082bc43ffe0d81041882304ed361771047a82d34de3649b306848398c10925b9ab59dc300414821fa73bad87c9ac6770d250bff9656c1bc20e470fa38209c124e0aa705d3918ec10cd593b8400834942ffe623b0640837841c8e1f4704138249c154e0ba70433968ec8c77599b3d1dc2f64ce355a3b845a8349494770bd90fff91c6cf845623b9c15930ea84771fff1fa0832d4f9b6099ea61dc5ffc90765e72aa1dc2b84129d643b86b585dac2da60bd30fd99416a90773f412eed90f6cffb60b5f2ded5ff6edce64fdb37edc5b841c6d4fdb8b5a85b848fb557db8b5a834f47afd47db841b9cd6c1c6d5bdb8f7798f6c1b3d4bdb8b7882c241d2e63db8b5a9f36a87b71ed73c399b76abbb74adb0fff5b76e18020bad0414830a414520e29066387b9c1aee0df704079c16aa3b70bad0bff85fb415060e6704878337c3efe1eff3e5987b84169e595b356dc5b84156d4adb865a9016ae5b70925040287fe485b76fb3055b5f36ea9b608c70b7382ddc3dee471aaa6dda36c1bca0d27064b8217c8e3568dbbbad82494beb608050ffc828dc13c20b8eafadc5b84146e595b34725dd6e124a735b0ffc87b8496b57b5bb5ad8239cb1356b5b9aa49626a96b716c72f2d5cd6e92b64d5b0f7085b1ca3a24473372d8de5a9ab7471b0f708379ca3a24473372d973b2b2b751d122399b96a92b71ee106279474488e66e5b3a1e5f96ef3360962af2dc313ce4b56e5b94b88c2745d321eb30b69832ac19d62cef33398e2744a39725b86f391c6aa4b7717d056b5896e175a17ed3e595f16e3df20df9300d5b16e18020bad0414830a414520e2905879c16ab0b70e4f057087cda90b72d4905a35c16ed16609b6a82dc7ffc3e562b7ea02dc20041b5a4d4b35848bae4f9221fc928d559e6e10ba179d071a5ee6e9a960a96adcdc7ffc15960bcb06359252c172a58890fe6824d2bb3717ff0ba88345c172e0c5704ab85d5cb135799bb33994b42b33708010578822041c124d4b0b935866e3ffe1fcb3a4a820aabd370ea11bc85ba6e15f24c1aa74dd66cc1001769b840085d04d199669b8578824941b5a1fff06e69ed2c84e2489b06a68cf1c15da081d26c08f7fc164a0d092cf6831448119789b851f9626e90a2714122505226e1b5a0e9d06d6826741b3a0a6307218a702de370d43263953c6e3d5a09ad05a6898c2ce370ab5238ddd744ca125ab2ad8dc24943ffe531b0fa48a7f2a6371fff3e8d8323453f97d1b84929e46c3ff2235914fe8c6fc52e233990fff5e46e124a0a4f360d8201446b208010bff87ffc129a26c104d682c5416561f2b1ecc85b4c17a60ad306d985eac2ed60d81066e8258c10420d750bb85b06e15c21736a60dc2494e3d60a71040287be41bf217f9380d87b8446d9701b8bff95054c0370c01069282eb415c6717d0414830a41c520d7706fb8203c161e0c77043b826dc1bb2093d0ff487b6c13b6091b058d82aec1b0e08bb34f58204c184a55a0b4f5c34942e8a7b80b8f5c5ffca9d60d0d2375835dc1bee080f050782c3c58823f41265951baeb5d672eabd75dc5f41d3d5aeb8bff8319c588242b2b975c5ffce9d6095706078347c2f7e416b0fd19f9cae9d72c4130b5553ae10020af10bff93dac15020e8104048302415ce095705ab9bdacbed7717d066b5bdae46b24d4aa7b5c24942ffe736b04fb85efcac960d370ffc82784109d736b91ac9e5aaa6d70d2506bb837dc101e0b0f0f8787b5ce4b20d8d071e82f64d845796ba9359792cb356726b20b59a30cc2d7717d1c6b505ae2ffe16ff0f7f8219c1aae0a0f058f85d7c3ebe1fbf0bbf827fcb96608b6b935c5ffcc295526b8400824941b5a1ff905fc9a1ac3f921747053b8383c5d726b093e48946aad0d765ab040082bc41b5a1fff04a6826b42e561f2b04e982f4c19661ecb07159f6ac9a960be50ff2820541a0216d5128185dd2fb570dad067183a0c1306086d04b689b42cb570e8f057087f5af357717d0f6f566ae2ffe09c906079c5f42e1d51ab8400836b42ffe098104e483724179217c90ba38231c2dce) (ReplayFast.packedGroup 5 0x49a4a40bc24941a4a0dad06719b59ca6ce55e70bb687db42e7a1f3d065e8369c2f4e0857070f8357c3f5a0e6d067f96c6c100a1ff90fef8293c1bb27b5aaaf3c3494dd3661e72f2582bfc1d3e09df056b9e8ec127d61e78492820143ff256e704a38225ce10e0a96ab73d9854c5e662e706f08391c124e0ba705639626c2e4d62e785d69139ca9ce09ed0f9b8393cafb6083eaa73dc39c3eae4bdaa273c231c1a4e09670f9385ad4d67570e7a07382b7cf1360d4ea073d6f6ceece0d8f2c4d9306c133d7767adb3822d43dc2405b0b5a85e3ab6cf7cdb260d838dc15c2178ea9b3c24943e1e08050ffc8f5243dad6d67849287e8ce2fa536b0bfc9f16a8acf09250fff99a1c169217490fa483a943f4a3743069285ffcdc4e29fd2d338283c3e1e1ed70f8294daab4cf17ff2f398200415e20d2506d687ffc70565da706e482f242e8e08c7067385b9c1cee0b770f7b85fdc121e170f0b6b8342419a60bd90f8287ecc2da60bf305959f69ca74e77e10fbb8253446b23d20a9d3c2d74127a09e90f5b5f69e98860cf6aed3c7ad4b70256873d539d0f4d5b60c01069282eb417b241a7060a828543dde7f26a0d3d69946f2e5ced238d9f4243ffe0e3d3ecc832d4f5197aa7869282f646f2e743d26538391c124e0e6706a382d9c1c7a7d98a653c2bc41a121fb30b6982cacb4ca0c01069282eb4ae4e0c15050a85b7cfe4f09df051b8334c3e0a0e3d22de55c9e1a4a0bad0571973b4964e4327238d52c9e1a4a0bad05719d49c864f17833e93c2adc17fe0cd3071e93572ea4f512737ed87ffc129a08ad0fff85b842d6e0dcd25255449e40a21fff2743825347a424af2b713c34941b5a0ce30bff9209c2eda1f6d0b9e87cf4197a0da70bd38215c14ae1ff7070f8357c1b7e0b7f0fbf87eb41cda5b1b05ec99c6c3fbd48278bff979cc15e267c704e487d1c15ce17770f6b8342488e63d48b3e3c20041b5a1fff2b4397d1c116a172d22e382f94102a0e27068095e043f6616d30459828acbd6145c786929fb1c1bc20e4704138249c154e0ba70733928eafd8f0af1068487ecc18e60e730b6982f4c18660d6b0755827aca58e0b773b3954b1e998e17f70f9b9f164ed0e0b5d1ebf5331e3ffe0cb53463911cced0e0b5d242d9861ad18f0d25046385b9c1cee1ef70487935ec3eed5f47840082bc41a4a0dad33239011c1b921fc90ba38231c2dce0e7705bb87bdc2fee090f04808342417b21fb3063985b4c17a608b306c5828ac1656082b20a399c6c3eed41478fff82534ad6608ad069c8373412626472b323c20041a4a0dad0fff8379417ca081507138349c192e16ef042f8257c19be578105ec87ecc2da60a2b059587ad48e36099f04a695acc16e9404785789de1c174e0d0922399616aef0f0af135c383784168e0d0922398b522d70f73870493939cae70f638729c3c5b841a8d63878578834243f660c730739911cc2da60bd30619835ac1d5609eb3d259da1c16ba1eb530c3d0b6ce87a5a6527438d52411cd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1ed739ab94dcaddaf17ff2b2b99b5c8c960b7eb36bd755cf9ae5f6b38be9592ccc9679ab290a8e35c88c25690be6bc5ffc2dfe1eff04ab8355c163e175f0faf85efc3f7e09ff298a89944ff225e83067582bac2da609d3051582cac11e617ff0fff82a341b1a08bf045b9cd5ec6227e8d049695334e99a6580aeabc5ffc3ffe08b5069682cb482ae16ff0f7f8255c1aae0b1f0baf87d7c3f7e4656a0abd896ce2fa4773292d9ebac13be4c56ab2bc5ffcc566177ea32bc5ffc98ae17bf04ff97a0c2ffe0a8d06c6822fc116e4fcd376e9505298af717d0692935ecfa1164578bff9325c110a1fc706138245c162e0a7704bb833bc15de1fef060f8287c1a3e171f0f8f90a5c1a4a0bd9294b87b84124a0e8f0ffc87ad4124a0dad0fff91c6c13de094d220e87d24135a0b2b0b9587caccc4616d304e982f4c15a60cab0b79836cc3fe67fc129118a5c459de174306a18317441f208f0a94bc22d48e3672b2a14bc24943ffe726b0fa491072992f0af1067185ffc822e178d0fc682134189a0ea70bcb85bdc13ee081f0fcf8317c3d7e09bf0bdf821fc18fe09253e8b9592c3dc2084f0ffc87ad49a2e6d7b05ef5f45e124a1fff0fa49f4729a2f1fff065a836b43ffe08ad059587caccc4616d305e982f2ccf365222a08bc24942ffe4567057c82e94d82e0c6704ab8303c16fe52170f708253c2ff2416aa90bc24942ffe1fa30ffc950ecda116c1785d69905c2fda72db3e595905e124a481706fb91dcc3ff2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5687049298cdc18ca0ba527d996994e87a0d25345b82f64916d68b7b10582b5a916f0d2505d682b8cde6e0bed0bc18359cfa4d6f37a19b8349419a60e3d361187c14ccca0e051c54832dc146e568b318658cdee2fa43378b70884c2fa6f0d2506bb837dc101e0b0f0f879c9643dae0e3d0f828fd04d84549378492834942ffe1fff322b8294c1ca6095306a982294134a17a5043283194bc9659ab3cbd9c9acddae0ae70f73835dc2eee09f706fb87fdc101e0a0f068782c3c3e1e34291328833ac15d616d304e987acc14560b2b04798fd04d8b648b33ceb85c14127a0d2d05969b08c151a0d8d057b87b5c9f9a75dd0558839c43d6209b12ae69806af3af0d25362d922cc2e0a093d3611836343ffe) (ReplayFast.packedGroup 0 0x7ffc926e0d0d0f8682c34111a538714fe91fb4883a382b0bff979ccfa6e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| neg 68 ||| neg 72 ||| neg 100 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| neg 68 ||| neg 72 ||| neg 100 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| neg 68 ||| neg 72 ||| neg 100 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b68 : f 68 = true) (b72 : f 72 = true) (b100 : f 100 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 85, 137, 145, 201, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| neg 68 ||| neg 72 ||| neg 100 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 201 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h72, h79, h85, h137, h145, h201, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b100 b103
