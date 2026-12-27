import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (leaf 40133852274697) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 112711552966797)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 26939175854093) (.fork (leaf 26939175854089) (leaf 44531361898505))) (.fork (leaf 26939175837705) (.fork (leaf 44531361882121) (leaf 82209907356971112272592904))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109329903209914249134212)))))) (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346057)) (.fork (leaf 48932092846103) (.fork (leaf 48932092846101) (leaf 48932092846089)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280490633) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677893785)) (.fork (leaf 106113677861009) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078338053) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 128104984289417))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 131404458746023)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 92487031319406406334308370))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325255864341) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 134702859460773) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 65424767508519))) (.fork (leaf 34638307680279) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135801968418983) (leaf 105015642742935)) (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119311039013001)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 139035177109789777520525452)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 53331750412365)))) (.fork (.fork (leaf 53331750412361) (leaf 53331750412305)) (.fork (leaf 53331750395977) (.fork (leaf 53331750395921) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178546321)) (.fork (leaf 140243660158007591654981776) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133)))))) (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 52232641470487))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 65426781003799)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653084887) (.fork (leaf 135804116066455) (leaf 142056975131983386175389846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 70925010329681)) (.fork (leaf 70925010313305) (.fork (leaf 70925010313297) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 64328208785445) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500738633) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 65427854778423)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528306077753)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276487) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4309295)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4489617) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424097) (leaf 4489633)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407767)) (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4473319)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 131953073193006)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x153b01ef455062a85953b0aa0a550c03e6550aaa760fceaa7607e4aa76039e8aa08d4ec1f8d54ec0f0954ec1d6d056e0938814d1a9fa864a0675137e26c6414d1a9b454ec0c55353b80f920ffe03fb01da01fee07da03b483c981d2e1271a40b54ec03c2c233aa4b216840b4c05a202d282d38a9b654de6a713528a119c3ffc1e3607c407f7d4d883e483fd80f2553620a68872e04afc3228200217211ffe54c542a481528152c0a97039d03abc0f0407ba07cf83e981f548fae03eca3b79543e3e5a0a688a6a47ff952ac0ff80ffa074703b1c0ec8078e03e283eac0fe40fe603fc03fed1f7c8eeb43f6228b812be41dc45478903d0e50aa2a86e105346a511529d12bf363a0a68895f24f51465092bb482614d4878003c503c680f220f26555103c1d1dac8c0f0517051a6183c14d114d48fff2a122339819ce06740675029bc14ec0a7a053d814f893d44cad2901934aca8b0874e03c001e080f12078a03c603c680f1c879003c883c992e8413c74369236990cf40cf7034501ae40d800d2a0a34951850a2c060802e082e18860e85840783a2d5816b40f0e476b34cadd92c29a90a2c06082183b51690b5822c51e1d0ed66a15c87587ff95098a8a8c9551fdf0b072a26346509b1c3f3724ae946540fb548121ffe07fc07fd03b1c0ec807c507d503eac0fe40fe607fdab8b0278ea6b02115a1b491b4c867a067b81ae40d800d2a2a1810cbd83ec0eeb42d608b143f643ffc16ac0b5a03f623bad4b28ba5242e00ec48762690061ffe43500ff1091b429a2329d1ffe53934493028bc0a300519028d039ac1cdc0ea7075501df81dfe07b803dc83dfc0f8207c203e221f181f1c539443250257c0b0a0a6a697e9452813b40b67029a229a90b908b8f5197a1b010d8286c246c3213a0139e067a067b833e819f60794479d219e41ade06c4034b01a900d740d17036801a140adc501f686f14ee41db68a2b0805b3d9462960de7437a237a91bd6900f0870036d80db80dbb036f01bf00dfc0705037414f09a79607a44318827a909e8846a8ecf048e45352149012f60548429882978126c84f052cd05c8464f219390c620c5f03d221751a3200c7a0f7d04004200a29a90b9085c950c009d9c83f4090f519882439201687a442310119827b60de7437a2149012f646dc0206317981b6c06dc0211010980ba886da037001bf8105488af42f6027e9088832e20bbd42330f93091b4653a3ffca66a85ae05af02d7c0b600e7f03a083aec1d7c0f0f03c481f001f3c07d007ef03f7c0fe48fe703fa14dbda6c6853445352257c0b8a86c14361233dc19f406ba036814d840a281ea60a68d35829acb4d8d12be05c54360a1b0919ee0cfa035d01b429b0c14d112bf25760a6885c8450f818c419368592464f217868f454d4c3d4c10c424e2495d43250161689e414d112be495d42e2a19280d8086c2433d033e80cf206c4035814d09160c533642c4145d43ee429a90b0a09da299b34cf09fc61f720a68d18f430481438a332460b1ecf4f4fa31f053447ff94b9d0a180a77029e014d80a70532a07f7d2fda10e39c58535217250ca8d31445dd02eec189c0c56062b818b00cbc0cbe03a401d280ecc0ecf078f83eb80ff2434243250276a8eb54c490fe14bf60b908ca7697d14bf0a5f685d002e881748182c0c170306030681d0c074403b001d881f0c0fa705cb02e6c9dea3fda0add3d3e0f18056e9cc50a6a4325019e0995a52031f9ba1d380f00078203c603c680f2034ff0783a303c28d2430745ad1390076b414d112be040047ff94b6d0814081603a701d801d8e876528cbcd8e848da3ffca3c252c8474781e400ff8c95a4fdd236790da0867a067d034680d84058505c7a2e3916d44a8e0800d2c2440b8396c1e2c51d8995b0a6a47ff9480893d45203293001d900f1c07c507d503eac1fcc0fef03fc03feda4e48b0617160a26ca4e60eeb451703ffca52407ec53f2a1b010cf40d1a294983ffca4de0f36694e0903c84568b5a1f598fbe872721ca11b6c0dbb06f3836e81c5c1c5520e542328218d29082d6124b6115c14d114d48fff171690cbd2dde4d4d45ad108ad151e240f472721ca19eca0db606dd81e851b9c0de706dd038b8139e4341048d308c80f6c8462079b22959fc6486014fbc3ffca4da34ff1f7d0534427428518563029a91ffe16ef028b149941dd685856b210a6a45ad108ad151e20ff481f0401453521725a412896e04b783a7c0f00078203c501e301e340baf07932aa88a48451960783a303c13b40a6a428b12549860e8b5a058388db41daca6b01ebbb58ea91f22c180b103eb71e0f053445352195113b40608028b10c1d099c8de7437a237a91bd68db6036e036ec0dbc06ea072701c800e0a071e217c81c940c4a86264328230bc0c2c063943bca198509e2061e0339138fd1dec89ce052b1484d158c2c2245ad0c71476b429a984720f07476b216100b5810e00787215210a3cbe9a86a03f3728ca81f680b0a1469a001072e864505c847ff81928a3e885d1060b03a180e88076203c603e181f4e07f027980fef8200347c108120585a297040042e43475d0a940a9702a6017300b0a4a9a0b9086c04361219e819f406c4036829a382e4a3ffc17760c4e03a403eb80ff20ffa61a121928160f455a0a68850c053b81440143e050e077723d6d1edcd1c603f034648a38e85f91a7b0fcfa8e18a6a8535221ec0c1251b628d0b46cd0db48db742a082a181b6c06dc06fd837fc13eebc6c0a130996023e0abb8929429a9a34286da46dba36e91b6c06dc06dd837381bf60e0706ff8375821c0242b453f8297c23349102080293ac441521bd111bc097f036e01bf827e4379d2f18ebb6161d46460b0d27ea7e6e1da60b928bbb86850b0fa295064aa29d0b5786dd0a6a44ed146250a92078103e8514ea8c32395c0add4042a2f688b7074f03abc1d7c517e4563015ba59341d699e102e2da011517843aa01f02800545cd0b5c075e9feb24201716a90c848da1721194ed14d28a8a2d7816be05b002d883c3c46ca86c04360a1b090cf40cf7067d035ac0d8806ba036803f198bcc05d468ab819390bdc0bda15fd51530b91040042e4215ba789417c817be2bfa0800cfdf4205015ba5a541d581f3d3fd60add438a08620a6a4653a3ffca2788c4e032c019641d1e0749076701fe80ff889daa0010fff286d217e4133650e52894a39ac1cdc0eaa03e101f111f1c06091209a3ddd0e30ae0206df894bc76dc3ffc4b56511907fd01d181d1c0764078d81fc81fde07f8288da4e9d2002a62e1ffe4fe91f7d06092889a21f81cbc074103a2500982002246d0a68d0f7443f8110009240e56074303a1c0e902413438c222bd1b7e0d06434221a151b7c067a067d033ec38aa06d20368036180e5885109df550f2474f03af80ec40ec6a01150ee478f81fd00ff34016a1d08fdf03ee2904d5ed0a5300e315000460b03c5e801c2d3c0b4c19a9a0150400448da102009252d2a1ffe07c443049406280fc29a91ffe056e2808142a4a1a08eaa03e223e3813b5428ea1948e56074f03abc1d7c07629fed0a6a685f228ac10f6043c280c098044c0425ab2811a2768a175428ea14225ab285c942750ff342be14d48fff02730276809d809d603a301fc81dd6a5c9a0770fff03a403c7c0fe80ffa625fcb2d851781cd81dfc07ba03e003e1a7fb540c8a13a85a905a38604c0ee936f21236853445352329d1ffe50644493039ac0efc07b807bf81f040f8407c4432b03b6da03ecf4f09d3a1b691b749aa746db036ec09d009cf071d01ca00f288f3a48078913d0ad20f7a45b382e3d0d8086c1436128cc40cf40cf7067d019e41ade06ba06cb0345c27b6276720fd117980f488c270292025ec38787ef60800891b52d5941750810049207434b4aa81ba2b18a076d056460b03c5c1fbf2cb60800891b4653b400116bc0b5f02d883c3c1fbc0cab11b2a3b999e9e06c04360a1b091b0c867a067b833e819f6067906b5835981b2c0d170342a9e487ff83c6c0fe40fef967f0fff1301140109fea422d1dd70a6a432a228ac10f6043c280c1407c4b56260113011408da0348c16065f83c5e382c3ffc1e360fe607f7c6d3873581df80f7007c124db0f7793008980a7fac2d3c168e0f9603ee039dc1eee0fbb07834954843f039781cdc073a03a081d127fb50e994c053fa439e54014a000cfe90eb54fe90fc13e771dd5060903ef22d3e7f4c14d19fea8efe03dd03e181f1e4e034325033a80adc4df89695053467efa1e201f3e07f007f5122f10c940cea27f013f849fce3eea520e24209dfb290712af090805c5b3bf648402e2d4ee30ac69e7705a61f8f0400429a229a90b90cfb742a502a58152e054c03e901f58080805cc26572192819d44fca430484a9930268a2b22e10f9667dca23fc0a688cea05a78246d0f98a12e51e02bc45605086310360a127011ac8cf70d0d358517970edea7ca216849f5e4ef9430493eb5995a85a60f0905c842e84f30829a33e850c940cea02d48169886a494484535228ac9f300fce8cdd3f3703ff13e7491981f86158c14471664925399f2cfc720b102a37863105c21c7007e8829a33ccc9e744f7f4675029bc14ec0a7a053d92554995a3f37127b05d08278e8daa467f0347c614ca1801f1087e8a7a512554995a3f3702b7098304b66299624a729f8539868cfa036021b051aec0d7b033d033dc1a340d6b06cb81a441acc0d9627a79287a7af439390e508db606dd8379c1b740e2e846107e845b3810010a68c7a002dc93d4d732aba4b02740e95c206414d1387a8a6e029cbbc0829a2143014ee0536029c4e628200217210c944f43425b03c580add34420b908ca7679da305c0c180c1a05cb02e6e77ac15ba596c14d192b48cea267a233e80d1c06c250ef0ac6278813c950a6885c84653a1748182e060c060d02e581736495546754ef5829a215b89e2e8ce7033a033a814de0a76053d029ec995a24f60ba10b8b4da453c54995b274e080085c8432512d29096d34420a6885c84653a2e9c195e495a4675015ba4db419e50cf8867e433d033e819fc06c006cf0369c0d8c24209df5290712af0a44548650c6464f53bd87e6e48cc865f0b4f4a4105346772a1430160e095f277522b1814d48a2b03ba216a6769c29a91f768b4f051593b683ba414d112be4ee142d307e4829a229a913b44ebe447f814409daa0fbb42c309f2910ce086b4cb70ac6058381f9108008fff05b38468d171e8554036021b093834867a067d019e41a2e06c90368010310bf80c9e442381644243410010ee8cea507eb32564161c4ea72753221ec34c2236d03f222d9c23468b8f42a7015500d808ad74206219e80ab2044e46dd060914270fbb8200210050a688fff2735214e414ee4e7107dda182410f60b0724c5139c10c7c0f6a43f222d9c23468b8f42a7015500d8086c14361219e819ee0cfa033c834680d220d660364810310aec85fc021101110193c863107ab3182d1bce86f446db01b700db406ea0370118601054897f084305864ccd0fff0327217f10d928cfa036120a3820021f91161c236d08d1a483d0aa82e934659053447ff9388911fe0510050d82878995a4d2b272b21e2492ba1fca9c98076803ff03a580fb2076907f702c1c917685a4539b0fff271f81ff00e8c0ec703b203ea81fcc48bb42d203ffc0fcca99e774b04014535217250ca8bf3744b7025bc0972078003c503c680f220efb43be227680c1004ce46f3a1bd11b6c06dc06ff039380dfc4e240330a14c1278c29a90a4c901614d48fff26cd216849c1e8967039701d381dfe078003c101e240f140f1a03c721e400f224df804ed433487ff938089bee8a2f039b01d501dfc07ba03e001f151f1e4df81f9b87ca87ff821f81cae0e5e073701ce80e820e8e43a490d150c951bde1ffe4de903fe01d181d8e0764078d81f101f5407f226f5125390b4462aa0c9535760a68cda743250287c0a1c0b4705a7816980f984dbc66e4137690b5c07d003fa4dc2a6e6937489b84874003af01e201efe0fea92a90c4e03a401d981e3e0f8e8def0739075701e040f720faf92a908b7072b03a781d540ebe07674954a6db23a1c0ec20f1703e103f7e6af46054302e1a9814be83b6c0eed255214d4cdb243ee2276a6d5429a913b44daa03ac83c181eee0e7707dfc5bc843d818248b96526692ba4cad269590c8892b43f3703b401f640ed2494e45a3134a50b45253a0800891b47ff9362d08140816048f812400e9c0ec743b2936347e6e1da20c940b079695091b429a229a9194e8fff26afa16b816bc0b5f02d8039fc0e820ebe078781e240f800f9e03e803f7c0fe487f424aea3b990b8a864a050f814380d8086c1433d033dc13b406bc035d135980fb88586935f087b03049172c1f8c87e962f30948508a42c3a6a8c1fea38143ffc0ff80746074701d901e36078e03e201f141f540fab07f3470ba65c1346c995a4d2b9a790fff03fe03fe80e8c076403c701f141f540fab07f301fe01ff68fbe4775a1eb116b42aa784570fff269a81ff00e8c076407d5134b6695429a99a4e432224ad0fcdc9a5487d903b482d9c8c1b253a1fff27b631548a6a668e21e000f140f1a03c883c991e0e8ed655510182016b409da860f3f370fd10400429a217210c940a1f028713431096c0e5b03bf03c783e2a299612d9932303c2533b89a1007cc07e74b4a82002246d0b908b6705c7a1b050d848cf7067d01a181acc06ba267a12d290a940a9702a60101015d4a145164d05c84653a313c0c500b9702e713f582002246d14d48ca747ff828bc146c0e6b073703aa81dfe07b803dc83dfc0f8407c447c703ddd1db689da043d818248b960f7a43df22d9c171e86c04360a36190cf40cf7067d819e41a7e0d6b035e0365c1a740d66035d036580d0a05b91bf1332f03070844e0212026e9d25c1001105e088e04d53a57a63a932cd9952877e03dc49fa87ff932b493f4878207d52fcdc3ecc3ffc12ce0f1b5f9b8792829a21928143e050e265101f300f0927ea080085c8509722a780d8086c246c3219e819f40cfb03510345c0d6006d003428276c991849fa454b015300aca8c974781040042e423ffc102e0967025a025a812d60e5b072f03a781dfc078103c403c5c1e368f1f04038101817340b9f25d4131c83c341721174c0ba793f50534453522d9c5f700b8f436021b050d848d87433d033dc19f40cfe068d034fc1a9c06ae06b5835bc0d9c06d2034301a441a7406a806b301ae81b2c0682036481ab027b64c3e4286029dc0a700510050f814380ed489da25ad13101153c2f1151e022359192e062e25fe0568878324db22e5c14d1194ecb5625f701da997e40cb66613a14e498560f0645ab821b814d4a8d109b6028ac96b42a378639091b5788a8f011274a38612368534453523ffc98140a2b25ad13045153c2f1151e0215a10acc8631064b0235909380aee58142309d15ec43dd13550fff0783217f026d828ce064f218c62e5c246d0a688ca747ff92fe014fca14c066d0249d1936844804d5024f9184f2ea61ffe086e454f01121484c14d11ffe086e454f013a008ac67fe1ffe062e064f28f002fe4246d0a688ca765f1232a80c5c0c9b51dc03219124e8a57047309ff829a229a9194e8fff065b2229897828431021b12ed50bf8136c029c829ac519c0c9e432723be90c62063a066b814481deecb8652eeb182d0b220a5e02640379d090c8db602389f4c848da329d1ffe090f44872915048d40464055f817f0124ea62e0c9d05344653a3ffc086c0abf02fe0193919b40cd70336029f91154160a0b222bba14d48fff02cb0730d8a1c469a1aa0a1b010d828cfa033d033dc0d4a0d4f0364834681a74078465b512d5896dc85f925ba03be996f40ef7428892e1c0ed4cb8842fe22b1930fc8b7c48dd2d6a5bec246d970209274523a1124bc6c14d11ffe0448029099ff87ff91911158c17f20a688ca743188326d09e88c77868705344653a18f819368500431735828653a32790c9c862e51a5053445352143014ee0510050f814380ed48ef7477d2276896b44b5b4563021b8e1ec16fa328410f00862087b0f798f06829a229a909cc09d7027501de10ef4844904d52116114d6089e42ab49fa259fa1cb80e9c48664e61a1b010cf40d1a034a12b883c2c3ffc965a0746074703b1c0ec807c507d583f984c18299624332730d8e1606c063b3019e8943e3bae0a68cb29443f0395e583c29a913b44a6b029a32c511cac260c14cb121993986c50e0360219e81a3406942576a29dc0a6c0538028812bb875bc14d19614873924332730d0d80867a068d01a5095c23e6a0a68caec43a0072044c18299612d9921993986c50e1aa0a1b010d828cfa033d033dc0d120d1a034a01b5895da8a77029b014e00a20050e233192aed16cf174295472b8e95b8873624332730d0d80867a068d01a5095c43dee943d15560a688b67256f11ac2296414d10a211d320800891b656a9255110fe04400220ca1d829a30c8039be29b5253a92acd14ee0536029c014400a1c072c0e61b14386a8286c04360a33e80cf40cf70344834680d2806d623319179c080085b90d392d80853708847022c2227c477d2a444c1829960e61b14386a8286c1467d033dc1a1c0d5b035c035ec1acc06d62550a2d9c8e9914b2162c053442e42329d0b72252102ea3156d8cc68c77065b22dac0a40066422aaaa689d92c10011236887f022001104100c4a8202e42329d0b720b8e4360219e81ad606d2539705c845b3927f5171e86c04360a19e819ee0d6b06b302ba9154e4a090ba90400448da23fc8ecc887f022002018080a08af6187886e82002246d0a6888b7022e022e81176045e03aa03ab80ebc076103b301d650c124a52428601440143e050e03a6221ec8b960eb65e85075c8535328c80eb8a5d8024301d311456087b05ab882d9327a04ba0929226181d6c8b6724fea2e3d0d8086c14361219e819ee0cfa06a701a900d7406d00593aa4bc192c05028b9743200e6f83ad90b908b6721b4a2e3d0d8086c1433d033dc0d7806d2035d02c9d8bcc299c02ea217b859d43468533ca5960b90c30d073d22d9c171e86c04360a1b090cf40cf7067d035bc0d880d66035d036580da013db22f3128182ea4172117b405ee0b01053442e42116114ee04e821b4aa77517b6062e19370b6721b4b0d845c7c100112368ac624f8221fc08820491024903a3c605039ea1ffe49b624f323bfc0f88bf370f93040147ff81048868a3a3a93ba874e03c481e4092a49c811306073607d181e161ffe49d303fe03b1c0fe449524e408983039b03e8c3155495d1f9b925680ed049524e40898308a1c35414e61a736019f406c04360a1ae01af6067a067b834681ad60d6624de01569f7241001123685c84653a16e40ab525de0800891b4325126bd08b8045e11ea0eb6a4c1a165892e2499902e4216e40ab40b8e436021b090cf40cfa06b781af00d8806b0121001595153c0a9f058b094842ea4100112368ca745af016c446caa5e9436021b050cf40cf7033c8359848e6ba665f4f091b46cf21b410cf40cfa068d01b0a4afd257092f4495453b921b010cf4067903620b8b4f36c8d954bd2b04c0d813085058b02cd9166e88471aa0040c82e42329d189e0628031482e5c0b9c0fda458382d1c0b720b8e436021b090cf40cfa035e08eec9fac2e3941682e3e7e6e1fda0b90a893194f3f370ffd05a105ab83eed426c1f927e6e3fda0a688cea90cd0fff24a721d91846e1da614d48fff2461924f50f00078a078d01e390f220f0e47932aa881dac860804ed071580b590c1e0a688fff249403fe81d1c07c507d583f980ff00ffb43f623bad38ac05ac24968257e115c29a9151e240f4394294d61b8429a9918a12711f9b90d08868a146907fb81f680fdc87ca0777a2c1c145648ca246722b185bf6087b105b2a484327a125243f422d9c91b828c94247214d116ce48dc02e3216f091e88937247e01eb9147e37f103ce2c52c27728936447b97e585352172586f684c004bf812c00bbca8e6489b091b4493aa6b91a34868e468fa19e819f40cfe06d581b141b5448e303d7225ec0f388449711105c842e4ad6fc53dc079c42ea225f8a08414d11b0cc7a0067d83d190d0a198e237001e710f5c84e8022484fa13368d7120fc2c8cb42d287e8930648c682d082d5c4c1807e1584107e8829a308d07f7414d11ffe08ff04af122ed0f140fe65f9b8fee853523ffc914e84e605470a1081ffe146903e283eac0ff00fff07fd03a381ff687ec6115a168416ac299d7ea30a6a47ff921d490f00ffa074701f141f5607f807fda1fb10a2c48790583896cc912a432f637d422d87ff82b185bf60b5614cf0d42c426007a1479b322047a4286da46dd236f91b6c0dbb06df839180e50071890f50de746f5a36d80dbc0e2b072701c94481e465a1ffeb11a7e6e0b0e0a243d618200a29a90b928fff04b7025bc0f000f1a03c721e44175e0f0e47932aa880a2d0bea080285344535217250c9446f723a5b210512dc096f072f83a7c0f00078a07872257c161c449a0783a27680c1242e0429a229a910f60b5705158a2c9315287855494a4f0d11f6046e077da1df10a1d0d820802848e429a229a990388827045f022fc1d8c0ecf075d2257c161c449a03ad227680c123d61074d221ec16ae0a2b0d34237390dd08db6036f0530d1c560deb23d001d4131f08eb763700143886c01d4a14d489da0200a14d10b92c7ac4286029dc0a780536029c01440143e050e0587112688fee8a9a054d839d81eec07d103e723b7d1f2e87b0443d82d5c11f60609056ba1c251c2e8db6036f01ba80dd05f7e0802848e453531f95110c0887039e239691cd4887b03048530d8f400e66426402978133e98ad138d04014247219518f9285b205b301fc41fd60fba43f523b9d335007aa43da221ec16ae08fb0f801182d2dd80de74d34236d811bc06da0388820a90ac22cfe8f8e45e70ee304014247219518da6851c051d03e1c0f9007bc47bf23d7d0f4a8b57043d8182411f61f002305a5bb01bce9a6846db023780db40dfe041522658507d1d3824e24765058711268533a25b30e4087c541f340fc707bdc79fa3c48534829a31dc18ed094c35bfa01b010d82867a067b834680d3206a206b581b480d0c0691069d01a901b3406d623bf91e1d139e045029bb091b429a31db509a404e813188112450a4f032123685c847ff916694c76432c064f2277817b605fc42f1060fc53ca89eb449d08d79a85884c08ed08e7e439e2396988fc087b869f47660ee305e2097912a78da705c845b391bf8161c25b30e4087c5486d28b8f436021b050cf40cf7068d035ac1ade06d2036c81a440d7413db147e11ab42ea414d112bcf58a161cda5e0a688a6a42e42329d1ffe0ffa074701d900f1c07c507d583f980ff007ec63858257c161c449a14ce8a6584b661c810f8a91c2511fe369710c006a696a16090e54a5084c052ba84e603d0a11c44bea8b8e522b83cd90bf20b6b094627a1d25ee866c033d0346d1936c55b0366033dc0ba886364344017b009e22184023ca1ed908440512052f013214a9414308da6a63e14d48fff0775a28ae240429a90fbcc6fc8dd705344286014408da63baa0b0c46cc897f0586225fa14d112bc260c611f05a902d3029a90b928654637522edc0bb80cbf033001d141d8c46e81dd5078507cd46e78515c6d38a2423f1c14d48a2b0a1d03dec1cf719ba0b9284d044cfa1300c9f410051c56871846db036fc1bce0dbe04cfab730268423fc8cdcc6a5058391b350b4c1f9689351b263902260c12104662829a2172112be25b30e4087c542986b6c117c181b010d8293db033d033dc1a34069406b581b480db2069103f2a2d9c8bcc05d46356a29dc0a6c05388ba105c84653b0da588440bdb02f702f688ad270f6168e46940583814d112be07e545b3914b114ee0536029c460d8340a1a090cf40cfa068d046b13f0c16188a1c46762341a14d10a74053c08d6234690d1c867a067d036781b5606c5233189080327414d14fc29cc34e409169d19f406c1429c01ae01af60cf7058b01b5a32b42a785f7046700e40890800ab415960a68853c8a1f053462d5a29dc0a780536029c0287c0a1c465342c302d3e24d515742e441001153c212e57dc015950d808425033d010311ade082e09edaf1182e4294848ab88eee8b78460442cb4637a3222904d1c568e2e438c236d81b760dbf06e701c481bac0dbe8c7305be0f80112592dd80de746f5a36d80dbc06da03750389821c00b5b544505c8630702c1c4b661c811306114384fc29cc3467d01b010d828689035c035ec0cf40cf7058b034680d2806d609ec0c2994a42360202ea266d008b0c55a044f823bd4dc410010802891b4247211b811bc09364415212940844c30216ce0b0722ea1cc38200a267d09a0c60544cb025fc8014b0942e4c3ffc8b7e45f507fd01fb11f7c87ac43db223ec16ae193d21cb85f945316447d50630a6a62f523f6d0fc08f6e447d8182416ae09da0c9e85f9520ec51a48bca45d71f6d0b678bab0c5f865b060922e581ea11ecc9f00224b25bb01bce8db6036d01ba821c02a2261a222d9c160e14c34360219e81a340694048daee95715e84480951b60285ab864f4872e20b644cfb0e0d21c08dd646dd836e845dc22c71e8f04310587021ed44e41684168e05a6058710ea086a4c5af0c5521824524214994453064f61d0429a91ffe14690274c3a1a263916a1168e52668931168a39021f151210019395338327a8ac00b07029a2257c4b661c810f8a916143f1410011236853442e42329d1ffe064e464db156c18bc05fc465b217b817b40b77132130f780b04852e0e1ea2119ac3c1721194e8fff05b390da5171e86c04360a1b090cf40cf7067d034681ad60d6f036901b640d2206ba036484f6c884428fc1dd2a17f117b605ee05ed0326d0c5c0cb6429a2856916ee0a6b02c12229db03d14b8161c450e8aab0c7a22ad05d494e285c88653a31dc53380cb643089a8d829a2172112be1c810f8a89f8539868cfa036021b050d700d7b033d033dc162c0d1a034a035980dac252102dc817518a7aa99c5389053442e42329d19368c9e463b82efc0bc20cb64d46a2dac0a720a6b05772d808e1ec2d9c161c091b42e42329d1ffe450e2287872043e2a27e14e61b0da519f406c04360a35ec0cf40cf7068d01b641acc0d9622892a6700bc0062e227305d4864da31dc18f5141e8a0614d20da48daa433d033f80d800d1f08d61cc3829a2329d196cc4f84257014e823588d1a4347219e819f406c006cf036ac0d8b136e080085c84e4087c544fc29cc361b4a175119f406c145df817841a1c0d76067b82cad1acc06d652670cb645ed017b80b7410626269033790b180c2710a60416457742d9c89b0a8ca170f05c84653a326d193c8bdb063bae0f848da1715166c86c04360a2c6c0cf40cf7108421a444298f87a1ffe059621d6112651ff4c4be421890e9d0b0d124e0a6885c84653a257c161c1c810f8a912680fc08b570304864f424a494c357c18db040d8093db033d01b480db20fcf45b390da551f805d445ed82f681936862e21bd032d94c8487a24296013207b742b1a242d1201158c0586890b05c949292b08c2685123c235829054e40a42082e4234690d1c867a067d035780cf806c50e510908131fc14d1114c095f14ce8b8b4f79d11c509cd11f616ae3eda0a688a6a47ff8276813ac04e9079b21e8512be0b0e0224896cd980c14d10b9085c9620ca2d5c10f6193d21cb8a62c416c895f0587072044b661f15222522d9c86d28b8f436021b050cf40cf706b781b480d7413db22110a3f0774a85d442f602f6c0bbc8c9b4260025f80c6243ef1e4f0fff03f331094298686c04360a19e819ee06d2036c81b58886890e046eb2c52c1b760f2e46dd011244970045842280f3f829a21721194ec37b21aaa3d3d86a2c32c064da178018bc05d4465b22f680a58856a0a6884e804e7996982e422d9c86d2a8fc02ea22f6c17b40c9b431743de87ff83ef9114c053442e42257c161c299d0e40896cc3e2a43d347db22d9c86d28b8f42fc81b010d82867a067b835bc0da40d66035d0365827b628fc02ea217b017b60bda064da31680c5c063107a730f7087bc3ba561f701e590892e25a08008a6a426a025ec0a483a570268210311bce84220cda236d8425238de46f70c4704d3c14d114dc990a14d49c555296012200db4879646db025ec0a487cf2877443d04218a89c8c9e90e5c48261252505b2a271877e07964224866d08782437d47a72438121f08b261f6c8b676b89171504bd83ed90f62c3601e9d053442740273c0f2c8f3e61d910e5c4826663a38aa886f036d266f01b6c1c6e489f05a105a781698874a887b86a5087b0fc10fff7e97193d045310e5c874062aa301e1e8624e21469058703f3c0a68c35261ca213a0139f0e561c5c92927e73102f33c10a6a61c3a2a3c0a80054208702722486940dd646dd836e8301e22ee34bf3f3908178603c86f6697e4826437b02682267d1e8e88fb86a70f4e520990da1164c14d10b908ca7462f818b80ba88cb65222030d814b6856a1c9c946c2329091a4246211b811bc08fa553d0b6751f306da4bf2a36d811f408f706e70466848d46a04361416980c620b6711bb87c5419368b8f436021b050cf40cf7869907b252099f048bf2a2c785a78fb68f8aa40d9f9b8ff78535228ac0c1266160da406d686590a6a4817aa614391285427e733f371d2f0b570fc50520196d3f371ffd0b5a2115a903d54560a6a45478903d0e50872946dd836fc1b740dd754450f26555107158860ec2f454790fff218e8fbe85538592829a21721194ea995063d818f00ba88cb645b5814814f3c3ffc86341d1a194e8d9e4e6a86d09f9b87e185ab886a51394fcdc74b4a620327410054670233d1d7684e9c15b4856c44cfa15590fe41a054c721a0a1a0c8685433d033ec0da40d8648dd064a217990bf80a68c2344200a172512dc096f099d065446f3a37a9578e37ae84b01e160ca8871e03940189544b8189a0b4a1e160a688b06216f90bad12be3f37476b22d383c2c14d112be3f3744b381cb80e9c0eff03c101e240f1807901eb08ed68200a14d10b92c2b52161a162012be3f37420a025b812de040e040f82ebc0bb404ce443d8379d0de886f646db01b701b7e0708070781c300ac4055815af0534611a214d112ce072e03a703bfc0f04078903c601e401e1c8f0744afbeb38200a1725846e4233420a0259c12dc096f025c01cb81cbe074e077f81e080f12078c03c801038175e05da03c2b099c1e0e85a50247214d114d4865442672379d0de88dea46f5a36d80db80dbb036f01ba81c340e37072701be41c1e0e1e0390037180e0a0710038f01c9421c00aaf065321949301c063943220333c0ccc0cce02a421360188e8779461f213880a6209366136a10c412be04e8555f048e42df0a4a509401a6d045b058a82c4021ec099c98a9437a237ad0dec86dc036f036fc1c1e072503860156022e2194a0a688ed644af02d3884728c0f05ab013390ca88de7437a237a91bd68db6036e036ec0dbc0e4e039001c780e4a0ca64c0701df10c728666031322c185c5826b010c041fa8783a16120fbc10050a68882604afbf378938bf3785352275a117429a909d292e227d2267e1ffe2e021f7d0fff03f3307701dd68b4e210721398160e2e2c10c0029a91ffe09d6079b2b805fa8c8601115608ae033ca33d90cf8867a067b833e80d2006c0069501a381b4eebe614d4851620fa9081d0bf216ef421b41f182c2814d11ffe26b017160860083f407ac56b326cd00fd8a2f6453bc06c829a22338143c243e5c58308f5c05043120f8217e42dde85844fed41ee42c22e0287ff83ef9274e86da46dd236f91b6c0dbb06df839180e50071814fe0865c0f6c87ac5340099c54b1c29a911fe0a2e2009107250a8005420870293c0391206ea46eb236d81b760de706dd1072838aaf63e823417260a688fff208c104a80fd8c18f20c8a29ec14ee04e804e783cd90f42c1b642fc85bbd161e2e2c1716a80187ff903ac2016891a42462379d1bd684620238902001b6c06de1fe501b680dca06fa0390839380e4a07b650cb81949389890aa03d6218e818b44195467d0d505160c0b0f200c8fbe869701a600d4a0d4f80b540f042fcc11387ff810c47e96848e429a219511ffe1c554437810e80db48db746dd236f9161e0db6036e036ec1b7e2e2c17dc0d5051b8e0dce03800381c1c8c06e6070301c880e500718067d034b80d3006a506a7835d81af606c5036489dc50bf206524e262a7f0432e063a062d01ed90f588a1a209d90540122c88fe424a05d8d0a3c0ccf0294a13d909a904ca091c8a6a432a23ffc08e084940250815210a5406700533a1925136e05ec05fba4dd50aa20aba02ca226380b30281a0800846202350245908188471055d0159916342cea080085c847ff8178817ee84bc42ae010702b3504750b929c55436d236e91b7c8db606dd836fc1c8c0728038c104688cb417255066bf390300818182ef43ffc0b4a05a207df2fd143f6417251ffe16ef4300818180b4a05de4715a38b90e30bf3906db036ec1b7e07ec46e7037581b7c048c5511011c40f6c858402e42bee06a828cfa06bd81b140ab440f242b2a31fd1da416e40ab42cee1ffe283303f62168881c48dce437421ba51b6c06de06df838ac1bd607267b1f091a42462118808e2058517160bee06a828cfa0340034b80d3006a506a7835ec0d8a04004200a12390a688a6a42e4219511ffe407f07df2d3d95c5a40801fe501ed980ee8db6036d01b940dd406fa038101c841c9c409b041521088085c047a02062267d126c855206f5237ad0942046e02b3236ec0dbc07ac42ae01c140e4a0a1a02ea215210ca49c4c4855018d00ce0063a202d226dc533c10010802853442e423ffc105608de041f010310f5884d04be302ae814340deb42b324dd50dbc0bde05ed81c9408548b3a4329271311136058c80b5407d08030401603ca38ad1b6c0de7082a1268a03aa36d81bce0e467b1f0fff036d01b940df407020390839387f6e406b0f6d3eb669e30401429a23ffc5ac807ac450d101850e4a86de06f5ac378329271312154063a062d101698068a31a0802848e4535219511ffe07a1525c21bd11bd486dc06dd81c800e0a403f0415223f9105617634298825580a3c0ccf0f94a13d90c7284d405df04bc8200a29a90844085a0217013950a5405320503219250bd8263a08008401429a229a90b9085c944db82958140c898602620261c133e85d44206237a9177c082b0417836ec0bbc882a4b8421c14190e047a028f119c90d50f57d0ca4a1ad4386236fc0decf63e14d484e602a30fd280802848e429a229a91ffe07ec42d1016145c583541467d035180d4a0d4f06bd8fd3813ac04e9079b21e857ea28ac616fd8b8057ee03fca03db229587fbe091a4246211887f6a8a1a03d6211b811bc2d440415211e8126c86ea46eba36d81b7e0e460394a1978200214d11ffe06e95547836fc0f588726051f028680ca4afa65fc6218e80ce8082e0234860e14802084702128b3b9fe1a37390dd28db606df839380e4ca7f20b92848c5fdba36d81bce0e46032927131191c0a0e02ef22f584cf41b680dd4a88a0a688fff1fce81ed913bc3fa303d6228f813d48c5a0653239190e4c8db606df81b680dd406e954450401446f0b510551e082a423e048c8200a12390a688fff052b0fe300f58846e046f0b510551e082a4246211e808e209364a353f7c829a228f85f4c867409e3a1b491b4c8daa433d033dc19fc069006950347c6396888f540305344329271310c740c5a0280a281909dc84c404c3828f8487c5c220a688fff0715a38b90e30aa6506db036ec1b7e07ac46e7039181bac0dbe051f02469091886524e262a88808c40471031d031680f6c8a56050d028192e1084c404c3a43e87ff83ef95c5ad3ca1ffe04311fa0821ec7df43ffc7e8a0fbe42c20fd01fa0ca9dd549c87185531bf3982d2a83f87ff810c4506685f91f9c8a93869ee3efa1c56946c230104014535217250cf03eaa42a482a6815360739073b03ab80eb0078103dc83dd80fa007d107d381f501f5e07d80208017640b0a09da0304015b9f8dcee7429a4fc390b423eab14838fc3c1f2ea9111f88216b00f9cbe8c1f353ead1dbf0b5a7d730a6a5f7081f397d660f975f7703b7d145c087b056ba1c250e148e16470ba1c311b6c06dc06dd81b781b7e06e5037501c841c6c0705038f01ba00e4a06f60870019497dda12320b48f5860ca8899f4268228380c9288fe465b8337c4d185d8e5c0a8566454f0b1685352fae5145c0f9a5f5b83e5d7dae8725436f0385df6841949194c86441f67a39391b6c0709043d8ad78535219510cc286660667821ec15ae8709470b21c311b6c0dbb06df81ba81c6e0705038f01bd821c005484623a99d84cfc3b7d7b123e6a0b4ac20e0a688a7a053db7df85a30d50519f4067c17168b869a8ac3e5d611e9f2a5c583e6a14d485c9432a2f98d176c0c16030703078197e0660074381d140ec20ec6078b81f081f4c0fdf03fd017601976051603040f9e50b423e8b077522d680fbcb4e10fcb0a9e69c105851f4381f79086cf9de0a688a6a45ab03f5d0fcabd0917160860045ec8a77050f0276841ec2e010f353e731f3b0eea970107de82c28f585169c1f967cce14690623a38e90e3c8db606dd81b680dd4072106e781c91514429a913b40c475a8b8e3a8247229a90ca8b58d45630303c7aec85ae02d902d980e80074203af03afc0f100f7f07cf81fc01fd40feb1ec683b9d145c0b5a1f10051a410f6053445870a6744b663e23453d829b80a7204e804e781e610f40900b46f3a36d86d8214c3436d01b010d82be04033d033dc0fd48d6b035e0365c1acc0d9602dc8f8a077963f1e0800ba4b020623f1d16cee95e34e48fc745b3b995853522769f0ec942c493c14d11f8e85a20a38aaa980f68887b1ebca2c1816ce3d941f020f77d14f40538050d01ea97c10079842248e2d16f7c5d6c12f624e0530184d08200a14d114d485c942740273c0f3087a04bad8402d3898865246f3a1bd11bd686f64323036d80db806de06df838ac0df206e803860177918560bd602f502b5d0ac20b3e04152123134d08542020f09b69edb2e3807bb407984224b8a58200a29a90b92975b0e262194918b4063a03230e4a50888088e0c1c21088203c082a42682379d0de88deb437b236d80db806de06df838ac0df206e8038601779155c0c2b056ba26d9167c054209190400448da14d10b908ca74d950a5d434e4b7df15910a8501a0c8d074342217190f30867a067b833e80b780b770bad819e41a340d8e0348835980dac06c9065b21949124ea510031d381d836d236f91b6c0dbf038c255382682b9744cfc51a47b0c8b0607e3a2d385c5823597a630fc745a70f5f50862218057162f5e576180b560fd527de1501214d114eeee9614d4851670f70b67751f05c9432a2f461189c0c56062b832f80e90074a03b303b3c1e3e0f8e07d701fd00ff23d2b1eab8f57c1ddc858512d989831e98c29a9145c0b5a0e26239191b6c06da03752b30853522c184b66299d11bb8db047a620eee451702d683898aa87472321c991b6c0dbf036d01ba80dd214181e8e043805444091a424623f6d1edc8462023883f3d0b72250c45b381b0151f0067a0fa2a1af1dce414d1430012ec0d392530d14eea52a0b420c9f4723236d80db43d1907edaf4701ddc8b4e1f9f040149d381341133e84c931a70a6a451705060beb416887e7c10011236b9511e7821028102c045c045d011780ec0076503ae2f4010b443ada0b72f3fa194e868a468ba19e819f406d2036104f1c69fa2e3e0b720eb642e422d9c4a1886c04360a19e819ee06bc036201ae80b388b374593217c9e5ac100112368a6a5e59210200812087e043f81100088204910249039580e6c0e86074781cf9796885a4028b0276879ac8b0602dc839e9798017221cf4bccf421884e9d489e211d430822339e630161408b08d064342a19e819f606d206c3247f829a213a0139e073043992c2ac805c2d9c4a1886c04360a19e819ee0d6b03620359815feae0d15d50aa70ba90a6a5d49872c85352f2590e820ebe078781f001f3c07e95e540ea4c773416907944a18042c2819e520b68d960b0a23654360236190cf40cfb033c81a14793023311f8d0534453bb7e29e3c228bc1cdc0eaa03bf01ee00f7c94971e3d214d1161c3c81453d829dc790a20a351988f7a90c0219e50cf406c041473c7c50c0219e50cf406c078f71b2a12860f7a85352ea4c76dc172177e68e5e074f03bf81e2c0f1e05cd02e7c0f0cbc094218bc6b847b119a829a229a90a2c09da1e05a1690161c25b314cb01e1116ce3c4d453d829b80a7208aa022b09f950d8086c1433d033dc1a34069102dc8f14108c824fa123689274473a3ff848da14d1194e8b6702dc8db044a18a6a9036021b050cf40cf706b581af01b2e06ce036901b640d220d6606cb03668278e3c0f1e122247808c80448022c2a804127c853805358291876368cb654eea31a815f623b842cca15a848da14d11ffe0927444f8239c08b0a3ff5d35029ac0a6c052e10a62295c090c861c03200160547728572058da404848da112474d6231e08b1076a45ad2e9c85352145813b43c0303b522d6977b416901236853445870a65825d81c3d4e61a29dc0d80a16c0487a19e81a3409274232078485352ec7477343beb43a201d881f0c3a930ee91c561dd68ef6d0f740f8f07bf22c380b723be00d95094307bdc14d114f60a6e029c8ef2c7bdcef610e923a920eed05345dd8a139814f60a6e029c8eed475240772476f02c380b72077142d102d9c5166250c571609aa40d8086c1433d033dc0d2204005ddda11204a481a84115f0400448daa649124e84760d379acf872d22d68523e087b73d13bab1dd40e66c75221dc61d34887b733b073a1587a51cddd04ea481dbc28b805870a85051a0a5b309e3ae20829a22c1851a28a7a6b4f055e063f8b3b847f8a2ec76e007cc029a2ee0509cc0a7b053b813a0139e07e4073d8ee141ef60eb70535214581e5c8f3f5227bb57858307cec35ac0fce529707e402e42329d76e28b061db9218a00c520fda4d3926ca81a0ca2c4433d016d91e144bb0e1ec51a5db3429a90b908ca75dafa2e98195e0fda5db18ed9013b42ce002c2a8a29dac0534829a22c184a189d69383505c85da5217441facbb53029a2ed5514ee8bfa615613a720170b0e1459ae21829a229e8383422fd117b21a290cf40d1a06b5a3248200214d10b90bb2b5d9921528152e054c02e60ecf914f40a7b51cb0ca747ff82c3816ce2c400e61a9f85234686c1467d033dc1aec490e0a68a5941d96a29dc161ca48a38340b0e4fcb0f9b155ba14d114ee0a7a02c2b4f192ca017150d8086c2433d033e80cf20d1a5327043105873ae9848da34680da4092749e3811900b8a9778090d0464090d0400442381200165e040c420c0b268455822b80b908ca750c0219e519ec867c433d033dc19f406900360034a80d1c0da71d7ca18a00c52ea8e123685344653a4f1c75dc05c545bb016e8124e8cb6423229e69d75891b86f3a5e39339c2da83e8c8f7608008a6a42e42eab90a940a96054b815300e740eaf03dd01f480fac05cc05cf03e6d75920ede451702d6822e007cc492724f1d241886d246d3215000a840546033d033dd722416900b7226a9029a2eadd0cf406c005c72171146e48ce7053784a311b4c88e7044f833dc1a545326194e8fff06b581af01b2e0aff48e7a2cd908a078a60b908ca75d1b218a00c520749076703e3c1fb4ba9542d20246d43008679467b219f10cf40cf7067d01b001af4068e11dc8249d0b6c8b1214d48776451702d6814d489da5ded0400429a2329d0b7222c55b60896144d5206c04360a19e819ee069906b581af01b2e06d20348834e81acc0d96036b0e9b874ae040c442301094108e39c842c12530974d48c375c8304005d322e8f5d30c22594644246d0a688927452d23ff820021059c8d4134874963a4908190400448da14d1139c2cde420b0225808188927452d1acb820021721194e8fff020b39ed82002171127dc88e70254a1219108c95be0800884673910400448da14d1082c082e04178a320124e88e70243229dc0a7026aa0800891b44230114808188927420b28c8829a2e71109cc0a7b0537014e414ee04e804e7822a808ac3a2107bd871587448077150c02a2ed1b6c2d68523e0eb773d10400453522d9c74048e6f075583e181efc946f079529f956d2e27e1428b05d6c0d80876e467d019e86d8205b905ad035ec1ad60d9706532e72018b41838441701060595c715872b00b8f436021b050cf40cf7033c835ac0d7806c406cb81b480d220d66035d08600732e39e245ad0a47dcf4420b808300aee4595a2f18920c1005091cae78422102218110ed9860800877403b9239681dae876c42dc8402d1bce8dea46db036ec1c560e4e038f0e7203070882e020c094902f4e0b264ba8a311d0b3006190b05040042e421095a7dcb8b10c0429a90b908ca75cd52305c1834074403b103e180a2c09da1cdb01dd116b4b9e21236a180433ca33d90cf8867a067b833e80d6406b6034708d5cd69ce69911fe2180545da60c8535271587334399b1cce827681ef60e7b177b0771853522769ccbc2d683b8c2d9c72b025b3732b0e9a45ad2eaf82002246d0a6885c847ff8e3805f0636c10a61a1b010d82867a067b834680d280d6b035e0365c0d0c0d6606cd01b5872cc844804470229c2ad809274c1c216f0084a08470254a2bfd0b048a6b02970853115be0572030e22f7c0cca8b3b063384f6c11ac2c9a0800891b42e4266d008b0b8af4c1c2227c105c04180493a2cad15dc8bc647ed0a6a42d08a2ed28e6146f145b0276973c4123914d4865442cb02d586fae8a2f051b8147014740a3b039b039bc0ea80eab077f01ee80f800f8607c78e1950862386d0e2b0276870f68b061c6503ca92eb60ca64329231680c74064607bda2d9c71b28b4e1c6f0100116ce38e01c77817190b780b771c8ca19e81a0c06b20cda0116130708afa020c0aea82002246d0a6885c84653a34681ade06c406c701b48124e93db065b2291871f08d074342233dc19f4069106b301b580d922524049f2948c4a201838458f01751084a04241c090aea8200266d06c0e98384349220b808300cfa06bb0b2a820021b010d828d86433d033dc19f60d6f035d01a1427b619b40c1c220b808302caa0a688a7a6c3504440447060e10844101e7199040054ce896cc5f0613db1b6082c9d105c040c4211066d1203c0444026824fb04d7c10010892387d1c5f096cc5f0619b409ed860e1105c04181bf90f7b829a2e2e514f405c21b0d0f7b829a2e2990a700f7b45b38d6f8715e388843692e26c6d541b010d828d86433d033dc19f60d1a034881a15b03c3ded16ce35be1c4b01719711085bc05bb81b491b549464033d033f81a0c0690068fb607829a21b010d828d86433d033dc19f60d1a034881a1408b0b607444f829ad0aac329d0b8c967645bb83469196c867a1223a30980d64058e15dd36c51b4b8f7b82e4abae8445a383e42682391d0e4a975b036e01b780de20e1715b422f5c56d4139814d48516029a2172509d02ebf5c2a8f2a829a229a90b92b811447f828b8552a0f5f5c24a1398139e04e8079da3ca910f6100b4bad8379d0de8865246db01b700c8c0e2b037c817791856097e09b1380145352275c10f6175b0329218e8707c8b06150a04f1dc1e4b0c12f1c88660800891b429a21721194e9c3d4d95069c952ea0d064683a1a110cf40cf7067d019e41a340d8e0348835980dac0d7f0364816a94a200b6702e3216f016ee0927465b21120148c093e529189490163c05d4420622ba9157c04c602be05f4853521db90a2c09da1c000e0056ff6246d46db01b681c5613a71740236ec1bbe070527492e011e550534453d829dc161c36931ef70589043d0b0c15d74222d06db038ad080c363d4cc61b2616cedb0a123685c642de0dfa10cf40d1a03690249d112c59da0d200dab1adf8a6b9112c0469127d0400422caa1f022d414d114de0a7609e3a5d0849ec0daa49eab0a685352de4013b40a6a428b0dea06f9a8e57039d01d05bb7c1001123685345bdc8dde1116e045c045d0247c09200760143d8d66c161c074c475b21d45143c0b4e12ec04868200217210a94054c07578a1ec6b360b0e076f21f316b5a17ca03d322d9c119c0b26482997f3829a21721194e8c4f0314818a80e920ece143d8d66c0eec8fce5ad683d69143c0b6705a7023381e6e8b27451f035dd13d48cfe0d4d0400429a229a90b9084b404b5839781d3c051604ed0d66c54ee0ef743b521e116b5a0a1e046701de12ff484e80224828f8544626aa12368a6a5b9c8145813b4376f1bb6a12441d0cdc761cdc07446e3b37681b4c8a1ec0ee80edb6e3b091b429a2329d6e90371d428c01468146c0eaa1acd81e911ef4b5ad050f02d38119c07944274011246ea6246b121f043110c0219e50cf4069c06a3826a913d484ba062d0919026841721194e8c17060d01d88161c07e45ad682d9c0f328449109a215d94300971a0d65091b429a229a9194e8b5e05af839fc0e820ebe028b0276854ee359b077321ea5161c0fc64be602338143c05c4436021b090cf40cfa033c8345c4300243e0802848e429a2db0d0a180a77053d014d80a7029790a348d6446df88411043f0206c12540b0e14ec83969523e087b02682d9100e688a1a07352323c34ca865242382391d0db81b920a68b6f6472b0d66c5df68a1e1ccf0b0e1b708da6454ee359b03b8a3b696b5a0b67076bad6b1089235c44cda234190d0aa0c1433d033ec1a3406d2551104014247214d114d485be050d828786d9088bf023001184092c0752475326cd0191e24e04723236d81bfc07110715014250b40853016f7359b14e6a2d387a7c8601120ea6766d78da86164c86b9435d219e819ee06c150510400448da14d114d4887e043f811001cac051604ed0d66c5df6aac84733a39e96b5a0b0605a701cc1147c04e805b3811610d0aa4f6467d829bcbaac29a90adc14691b4721458161c0eb75b4b83a6910f6babe169c260c10c00d69c16ce0b4e05c7a98304b66a52a0802848e45352d7dd0884088604438206c0a2c0b0e1b300d9fd11fe35a70bea297b829a2329d1cb4a91f043d813416b4e0e7b5b2202d9c0e68b66115910a85036541a724398a17191a0caec205bb819e81ccc8cb6433c834680d280450029005451b1d4d94429a414d1086235fa072d2a47c24a484d044c3012e81cf68b671b0d0d9100e68b64f44e7813a1762414d16c6c363f451f028fc0a400731554b8bb0808b084501ccd1b340260093811c8ea45a5437363a022c266d008a035c45d890d07528fa33dc08d252560800891b429a21124114e0448044701cc53070897b042381cd15d840e664a6e855bc2ad885c64493a19e8535c868e43548148018ce0cfa053f22959233414d10ce80a6f053b029ec278ea4f60369236991b54867a067b833f80d200d2a068f8d81d089029ae6c05091b422c266d0113e2aa330710400448da229c0890088e0493a60e1108e12a611fe21804bea299d829a229a90a2c287b156422c186b3635ad1ad82d74d6b2805344653a86010cf28cf6433e2a6750cf40cf7067d02d380902069c0360034a80d1c0d3606d383cb9535404490274032d9303604d23047053443b8a3b691dae8b670224828f809d035b745378d711336899df5060ad6f9adfc60e133fc8554022805f0422c4319d223c36ad0dac867a067b834680da406c12ced0400527b05d0808b099b40228067f8206414d16b4c359c1daf2e0b6b51232c55910a3101dae93a74a99359a0a6905345acd014d153ee0f4f54b22a310274e254c0797213a16bb46cd16a4c339c0ce80a6f053b029ec49ec6d2243008a6f053b356e82c423439716086004ce2a7de6a12356d42d0851a41d6e1c566b07040c5514892787cb216a076f43dedac0c14b065b417250ca8b571462b0315c0cbc074a03f021945168c05a8072323f6d1ddc8db61a8b17d687e3839ec4b5a3eda14f65d0a14d4b52e44ed03f3c1d6c355e1aaa216b80e80078807bf83e7c0fe00fea1aab0fba851781cd81dfc07ba03e003e181f1e07bc42c209579716c18201f9c0a6a428b01f301cf40fc607db22c3c6a768f7a075b839ec1f6c8784143d81f900fc4a56c5c5b0da75f730550020b0159517b630454ca526051a9b03c181f76256e0ee13534421b07748200210d82ea8086603b50957820641f301f6c8eb607e70d4a01ef4d49e161e9976161e2e021423871581f8e077143c201f901f8c0eb7073d83dec1f9e16f1143d8d4543f1436d80db4715646b2053452d1a16e414de0a76053d029ec4d521742614d053444e7a4589a7f231380e900766078f83e381f5c07f403fc81f810b4ad3860c10d3be171c85b420bd084702c122ced17be78ae0b4a0b0f17160bee05c5a9de6161ea106513628a308b30a6a44ed0bd950b4234de42d701d000ebc078807bf83e7c0fe00fea07dd21611841c1568610a159a61440f9603de01d680e780f0607dd83ddc0fb80e7703ac83efc623484310453029a90a2c053458e381e5909d031c503b8216b01f6e85c9432a2c7b46894217e02c28d25c6946b4ab4715a1c591b6c06dc06f3838e81c8c07220929218950c4c85f60339019850ccc23c8428306499a4ca37a91b76071e12d981124207c20f808b10a6a4e44849ad1b6c06ea0870015210e0a8dbb06f5092e065763cfa14d48654428f0150814fe347b4715a1c591c5c8db6036e036ec1b9c0de70380038e81c7e0e4603730375824a484d04312a18990cd0066159a42337d21c4195124d68db6037281ba81bb606f2037e037f80e42345b0330ad1ac1e7c903e49eea4b8995da1bd11bd48deb533981b701b7606de134b81b800e02071e037401c946600a6b70c4b048e453521951196e0ccf0334014a00c4c8936438f236ec1bd40724092921341497022c74d43048e453521951160c235919c1226dc61aa33f2453f8d06d196e05260667819a00a503425125c2379d1bd48deb46db036ec0dbc06ea037e037f80e42071e0392824d913be0c4751e4230ec0c9284c8553b0e2b438b236d80db80de7072301c8824a4a3c8426528f2832a219850c3c33f75a030494949708e2b438b238b94be08db6036e036ec12fe0dce0380038fc1c8c06e606eb334886f3a1bd11bd68db6036e01b780dca06ea0f97a84ad0e020720037401c9412fecd2209a08de746db07ca50898c91e14d4865459f4819850a641c89125c2379d49da37aa091c8534453521988678a04d046f3a1bd11bd48db6036e036ec0dd406fc037f01c1421c005484295029780a6207b14278024d94978093707a729004147c0a1a17d324f1d0da4867a036002d9c2e24246d091c85344535212e8672a24b846f3a1bd11bd48db6036e036ec0dd406fc037f01c1421c005484295029780a6207b14278024d9126e240113548249d11dc24bc07a7228f814342fa649e3a1b491b4c86d4433d033dc19f6069c0695034dc095284d2045389aa8200a29a91c5687164717272251b6c06dc06dd814c41b9c0de703730375824a484c9190e020a9107c8f8a0802848e4535219511e7cb3394715a1c591c5c871846db01b701b760dbf06e3837380dd80de703800381c0e340e3a071f839180dcc071c0391037581b7c125242682438066a8054859302255c14be0494053308f890cc2883e1478811c10c9204f90ca104014247229a90ca8b33d465b8cd210a4a09ef04bf824d9419420aa0802848e4294a1250094223e24217020a911fc84c10322b18f832a219850cd028f128db0a6a42df0cad90a3c0a7f199121b691b748db606dd8379c1c1c070e070f8389c1c7e0e4606eb0386c09a0a3e719648cb3c2c54195165768de7437a237a91bd68db6036e036ec0dbc06e5037501bf01bfc0e1a071b81c840dc007010707838780e280720038f01ba00e4a23e7196c8cb85196e33005363a223c08a011621236848e429a23d3913be0529424a024dc128c04a111f12cba80f6288fe452b0286808442fa6433a090042e9aa6a9425f040142e4a5cec0c8a047c02ef21941105485ea084305c9432a21985199e066811e42311d17d45c4e14d4865459648cb3c65a206615964214984efc1951196e9a5e08a0045842220223c34daa6c753ff24100803048e4535217250ca8866142940333c0cd028f6049b28f21188eaa9d2e430534492921341648ca2c749d30a6a591ea36d80db406e1037501bf00e4210e0195221c791c7c8dbb036f037a80e0c32464295054885352ca600a90a4f0038221c150db80dbb0390037a824a4b20d09a1091b4247214d114d4865442950c9190de88dea46f5a1b701b7606de0372037680dfc0e36039001c140dd0072519302129409280a5f053305d8c095807b142780198547c4b26a07a7211c1147c0a1a04158be99307093c74cda236a9111e0cfe068f89278200a172511bc0c6f041528f2113ec864950b502fb8218412390b928654449b224dc649e8cb70338019c80ca08c4745e78186115de063942bc011b82524246d0ca886614331090044d520927444f0112422c414d124a484d0541888b1c1e9c87b1451f028698ec41005091c8a6a432a2371c1b9c0de70703838e81c7e0e46092921341641a8db746dd21b701b7606e606eb043800a90b219424a0c87047c4883e0237012882e608c3f033909788330c1005085c050511fd04014247229a90b928654449b229982ec6066151f12a3c4107c494208008401429a21725506222c707a7299f40f628a1a051f0177914ac2fa64260819d0278e882a4369236991b548422033d033dc19fc18384348034a81a3e041604170a8058e5c14d11c9c872846db036ec1bce0dba07170494909a0a4b80935aa0c4458e0f3e458303d390f628a1a051f029585f4c867409e3a1b491b4c8daa433d033dc19fc069006950347c5470091b52008249d113c522663880770588ea180829a2c4701e7c89cf0bad8c52c21c031ba47272c5243944c55863688db6036d038ac631c4ff60802848e4535217250ca88dc706e70379c0df00e07071d038fc24a484d042a4212f812fc097b133e81779203c87164717210b8132c06dc06dd88f891c0c0def02382269c092804a00533a53180ce006390ca10a6a42e4a19510db40dee037e038681c5609a709f521bd11bd48deb436e036ec0dbc06e406ed01be40dfc0e0f070f01c800e0a0710038f01ba00a90b16358b3232dc0a6006700339013c00ca08c4745e7818e508dc9da20ca885be186b86618200a123914d48654449b229982ec6066151f1230b8298c841e133804708247229a90ca8852405270293c624689364330a2c1846b2c5120dd48dd646db036ec1bce0dba071713ea82df0c4b91b6c06da06f7038ac134e13ea437a237a90db80dbb037c81c400b148450061785ce508b08c3a0222083b426cc371c1b9c0de7071d038fc24a484d0533e812f8203c84704195244f18558134127d489ae105c0e2b82c2ae2c8805ac3e5855c29a90ca885be185fa2c1846b2051604530955c5f6c0f3e43cb2c2f161f29c55436d236e91b6c0dbb037601be01c0e0e0e03870387c1bac0e1b03940c3a1149e0661430f094502c54402d1bce86f446f5236d80db80dbb0375038681c9c0dda037c8383c1c3c070503880c39c21c0c38214d4865442df0293c0cc2861e0b9c858a8247229a90ca885be02a4214c80a620661449b230b8497a162a0b9286da46dba36f91b6c06dc06df8379c1c8c0722038c0494909a084ca0264017790bd20bd60260898f80c928f225546103214d4851602c2b0bb94a8077097160bed80f2ca44f18558c294616428bd146330ae829a229ec139e29f7079f21dc138aa402e1bce8dea46db036ec1c564fe252d610020a688a77053d1c3d85878c261145e073603aa03bf80f7407c007c303e3d841cc239116e0e56074f03aa81d5e0ebe03b103b39841c997c2004c20510fc0e57072f039b80e74074103a201d25841c2d9c153cbfca5c582e2d5c35091b45352329d0a2c2f8e543d8c1ad0b600e7f075d83c3c1f3c236543f4a1b010d84867a067d019e40d7806b01716ae0582e42329d60c08c4f0314018a41fb4a3bb435e219e80d728e820b908ca757cf0c1290ba205d20306030681d0c0b9b07eb216e40ab40afe435b235b919ee0cfa067b0b8b49bac19e80cf2b8b6606c8e6b03bf01ee060801efa0b908fff05df81751358c2fde0ab40a9e1162a1b010d84867a067d019e40d602e2d0acd0400448da14d1603c887f0220011040e7ca4734537829d814f40a7b127b045885b382a7815d486b246b3219e819ee06d2036084f1d0974b8b05f70301917c18a41d80b410010b90854a5f892fb342002246d0b908ca745b382a785f922ff209ed8bc45105c040c455b821180acaae9213e7a8f010d8086c142f0019e819ee2fa4468d035ac0da40d6605ed016090b780b770493a32d9093854fe0800853442e42329d1ffe22c442dc815680d8086c15354815950cf40cf706b581af01b2e06ce036901a441acc06ba06cd01b58278e2e3f02062211c108c0b3b42c12335c17b6061c465b217510c80863205df8295847aa8ffe0b908b9a05cf81e190ab4be92080085c847ff82a580b980b9e07cda159517ee8d8f528006c989e3a7e186af25dcc8de414d109d025d25139040042e42a4445f5a854a054b056682e42b869173e078642ad08ccc9bac2118206414d134ea9f961ffe291102b2a2fdd1b1ea90f0d930400448da22e808bc091f03b001d710ab405b9059ba1af11af4867a067b81b001b4c91fe5ed02f8117bba988c4c420436076f01da80ee80edb17162e2d86b7a957035c41721194e8ba605d38313c0c520659074781d945e821dda5ee00ede03b501cb00e980774076dae1a82002246d5ed2845c045d0247c0ec0bc624cba9f661cfe0ebb07f3af5785352bd550b5c0e7f03a083aec1d7c07c007f381f710b4a0584028b0bbd81dcca62c504d0585053521721194eaf3545d302e9c189e0629032c83a3c0e920765076703e3c1fd40fbf42d28bd045e081dda086c053451d028f010d7286ba453d019e819ee0679068d03458dc94bc2d11fe0b4e178f8bcb51d0c0fbb421b2826848dabca90922994e5e4e8f775302a82697160bc89086c0f9607832180941303e581e0ca5420800891b422e022e8123e07601310812150d148d17433d033e80da406c248ff0b67054f08f51164c93c748cf86b985352bc0d116e0e5703aa01d780e988a2e5ded1c56177d8bbd50b4a2e2a43ad01cf01f74bb4e10fc0e56039b01d000e58a4d45cf12eae1768abb745dd22eec177321e201efe0f9f5db10e5e073701ce976c43a781d540eaf5db12edf1770a9351145e07ba5db10ede076daed8877f093503b541d100ec40f8603f8093503ba4bb595c341d6a5d962ec5170d01ef049a81dc25d382eaf17510bb291f3e07f0170d0fba9763a1d101f0cba8e5cb82ec1570d073c873321cc532a065525d62ae1a0f79053442740273c1e54900b1e770de746f5237ad1b6c0dbb036f038ac0e3c0725476d2e78170d07709755048e8247210c45d382ea844978126173acba885d40874407c301fc05cf01dd21cdc0f7f5d3d2e2c172e2e9785178b9e076dc39781d3c0efe03c40b9e03b54ba505cf8ae2d0f792e2d1f75042508190534433a04f1d0da48da7433d033e80d7206c0036601ae00b8893db14d72a3f00b248b2642348c6a86f501c9024a4ae5d09a12e75171681cf00ee0a91f09292b9a826843a69291aa91f06e721ba524a484d046db036fc1c5607265cbb040154908b9751c8c872646db036fc0db406ea0374843801234ac35091924a70b9304004535217210a940a96054b815300e740eaf03dd03e7c0b980ede49272a1ec278e8f9b4369236992418867a067b815000a8406b906bd093c08f6432d9148c948e0800891b429a21721194e882e020b02cad15dc8cc602f008f3d196c85d455148186818fc2146124f252e0801067c51baa7cc8535216940b44255543de01d680e780fba12998fb7822ca116916ce13e0044702e3d4804a7d6520e291111ac814d1153c1a7242b4229ec425ca8ee550206c0865b2948c2ea42a9c0abc17520db491ce0c982a8c91b6c0c87252105b902ad0969c9bac16a141942b1859f48b0616fd8b7e156441f961ffe16ef03048ffb87ff8b7285be2adef07fd01e381fccb71e1e4c0ffe5b930a6a433c0b538562c2de9559107858200a29a90b92865456e4a315818ae074a064fa145813b425d21098211241c8c87254683236d80dbc067a036d037ac48d213a703d12b40009a0899f47ada25fc099220aa56443e6a5b8eab221f8f0534453523ffc5b1e8ce602a282a385b4c0e8e03b201f141ff6a40f472721ca11b6c0dbb06f3836e81c5c13a7125c0a0c409a0899f43d0a1eb1458e0a3e03db229581434174250e90a6a432a219e00cec0cef074b81f280ed206615098211241c9c87284683236d81b76067a06f3836e81c5c246909d3892e07a34b405564c0a6a56bb22a1c5b020a6a47ff8276809d20e8e03b201e855aaca31a14d48fff02d082d5816b409da027481fb11dd687a152ca2a94853523ffc5aa00e8e03b2014585ad085a105ab02d680fd887e64775a9651530cb55c46b2aada5a882d475063040142472aa3c54962d20448d2b51008dc08de1418a20a91bce847a42cd0fff03f323ffc169c05a20775aa9dc3f64b53838acb53656443ade5a96ab221cf725d2169f1c3d96a208bb91bce8deb46db2c8d836d236e91b6c0dbb072301ca10cbc16845a76887b55792d1f0653a84c108922a140d95034191a0e867a067b834680d2806991234834e809a42d054c118aa3c196ca9aa42388b4805176a8c4127025f091774a96c246438ad0e2c8db6036e01bc01bce0e4606f301341133e9c3d4200a17250b42292106532194951768bd6064782fbc366804c2440d02669136e213042248ac885a003d3e56441fa20a688a3e0e45a60810c240c2633950a6a47ff8b2e01e4c07da07f703a5c1ff687ca07fb81da41ffc060904ed0b3950a180545095383bbd28902ce0540b2cc81668885f859b885a1599d0534453d2a9c8a61a416cb6ec1725599e8e2b46db01bc01bce0709071d013410c4c85e956d1087b0a242cce9666016144ba470f62890a27203f7216883f4429a9151e100f472721ca11b6c0dbb06f3836e81c5c13a7125c03d19518c85a1107f9448853523ffc2dde2c2207fd03a380ec8078e03e283eac1fcc07f8028b0b25519cc0a8e05478903d1c9c872846db036ec1bce0dba071704e9c593485a105ad0b0f8775c3ffc41fe07e64775a2d3961f429a91ffe2c6742a3013a40f42ac8c15758eeb8a342a918200a14d10b928fff05ad021ec46a021a910d5083fc0f58a19346532194953f80a3e06db03168435a87b643790385d0e188a1a052b01b781b7e06e8037b01231123484620b84212e8133c8bef0217099a8200a17251ffe2c480775a2d6810f6235010d48b0c11b6c06da03750acc021c00ca64329286b50e148e17438621b700dbc0dbf037881ba00dec091a4268220f817ac130a1ffe2c4545a707e6829a2a34d14de0a76053d21dd909822c392b2c14d11ffe04d044cfaa0c4497022c7586904d044cfa10b892f41eb10f6ca68012b687a18200a379c0e12219342682267d15b4856c438c2108010be4aa209a0899f426026de8200a29a90b928654433c0af9d12dc096f025c012e40f00078a078d01e44175e09da028b013391bce86f446f5237ad1b6c06dc06dd81b780df40e4e037f038d80e3c072503132189557ee86160330a337c0ce4215b032923bd90b42a31a0a688654430c219a00ccc0ca644fb0168416ac0b5a03be23c390f0a8ed6450f096515afc100514d485c955c222a6815360e7603ac03dd80fa207d403ec0207808200bae02ec827680a2c2bc1443d83b7d579885a105ab01f391f34a5945525065442b521c251c2c8e1746db036ec0dbc0e4e038f01c950f94912d0e12870a470b2385d0e188db6036e036ec0dbc0dbf037281ba80de40dfe0390839380dc806f1037f01c140e3c06e8039281bd80c4a9252426821309573e8b5a08700246909f271320ca8ab920330a337c0ce4170c43292194116ac09ee027c014252ec611fa091c8a6a432a232dc0a4c0c6f12132329916ac0649428201418485ca2d00a910a6a42e4a195156b8860e060f01d141d8c0bab0623227680a2c0e3a471da1c791b6c06dc06dd81b680de20dea070b04e9c09a0ab6845ad03ba956baad920802856c456d2880120c4168416ac2aad07eba1f9545fa1c1a5553282c0a690a6a42e4a1951565e8c56062b81978197c074a0767817580cb809da028b090991c8c8e47439221c951b6c06dc06dd81b780db406ea0378838d80e3c0deb070b84e9c0c4c84d0430c2acc01ddca82f159a21684555aa8160ad88ada5100015582614438151d4123956101c56159521269587c29a913b42b2545870ac887bdcac691f8e8b0e109821124542825d20d95034194b6698262ced2b145588a88b5161c213042d0a5b390fda168416b4aac2274e887b1d35048e4535212641cb48b5a04ed021ed0fdc12390a688a6a447f8ab4d0a180a7a029c0287814362ae215778abb50932073444ed02c1c08921c3d42d082d380b4822584c0d81840e45c50f1469c627c285429a913b4ab9e518c8b4e02d202c39462cab8d0b420b4e07bdaabf858729cd853521d081d7e07aa43da227681f8eaad445ab0323c445a065249d385b7c392caa483f54ab3d1f8e8b4e1338aab89565a3add28782671540b2ab9155d8ab114b5429a90a2c21fb511693a782d082d381cf60a6a44ed029a90a2c21fb546213a79502a2d387bdc2c392e942c1d4fbc99c55014116508b4889f022701118111e40920b0a97de160c25d251a3267112ca03ed916ac1f8a16ce293e0b8b0b5a54e90c8f047d88f402d049490493c29a91ffe078e433c0f26847ba44d847b0a0f829a2339c0ce80a6f053b28b485b382c392954323d51dca29c392693d60b0aa9461c560e4e432f0dce4374a36d81b7e0e2b072701c990cbc3618b3b41005091c85c9432a231581eb69c4c472321c991b6c0dbf036d01ba80dd2141808702a4085352a44d0a8ca8ce0802848e453522a3c481e8e4e439421ca51b6c0dbb06df837381b740dd70a0c2a40838c2a92d1b7e0dbe283127cc13f2aa2cc0d80867a068d28518535215000a84054608702722449e00dd75527069ad0cbc16884f9828b3515105c94300018142ef41005091c8e2b471721c611b6c0dbb06df837381bac0dbe02462246908dc08de24db0c0f1e0f2a03498f0b5a0a0c21aa8447aa24853521514151e20ff201f1b2d50670654436d236e91b6c0dbb071d01ca0ccfc1ca121ee5062119e7c8221c017de151101924329411a5500c716469dc123914d48a263e0d0a6a4607828b80b0a45c20b928e464392a36d80dbc0e2b070b998b82002246d0da48da746d5219e819f40cfe0683019f01a3e045949f00116934e0249e0b0aa7e20cf435be38b4194a3834a3260a688a3f47bd05c9461501859351429a9144e065250c40ca68f9da8bd85a7070693e7c100112369d6e0493a17191134171b0d8105344653a2df816ee0cb64290031980c221996148c24fa0c6013d2121c9a9a50980a77508a8088e0a26040c82e423ffc0aec93e415d529cd44838241809041a7246832341d0cf40cf714c921a440b6c5dde533a2180387b0aff42c0aa70d0be00cd702ea2326d0bc0193a194e8cb65237a2dac0d828cf706ad035980aec8aea43088aab85c721b010cf48412194e8d064342a19e819f606d206c31cd1848da329d0b780b772511091b429a22ddc0b8c85b60493a227d1eb4859464f410014c6a8416020c0aee90c022c3930641721194e8c77063d032d918b617524de41a2a0b90a431194f0d1752cb091b468d08c78ba8c14d11ffe0eeb42880ffb82e4a1808181c177a194e8b8f49378b8e8603818880c40062105ff210a87ff83bad0b523fee0ed085a90e991f3b0d6b294b86e7293711b6c0e2b497f0400436221b150d8c867a067d033f81a0c068e033f0a13422cc2c383926288b12d99a9a823704fa82d225878583a45e8587098304b66268254a5099a10c24329d161c260c12d987c5452940b8e45c7a915c0c9c866c25191925480f18ab82c284bb046b229400f9d8530d080086c143612503c38340cf7067d09aa40d0c0d174b970534453b9c3d848da8bd916ec068a468b219e819ee0d1a03488249d08c8942e350023d505772106446b414d10c6228f8027b2326d0a4091121bce8deb46db01b780dd406e80870091a930628a5871724a48b7a4379d1bd48deb46db036ec0dbc0e2b072701c780e4a10aa0e250c47853526cb5299c35790d60867a067d01b0947047c5c159e8ab750e70aee44d50c27836229570362c172146ee260c11c202e3d171c9e87433d035791bec1721154e05e00b251f1342890aa7031a0b2b82e4a8b1c51e206494d0f04c80c9305c9533ea2fbd1fcc1721153c056642ad02ad8415605d442f023c08266125287cf01f480fac28df51a7063111ad0584505105344537829d8278ea4f60369236a90cf40cfe03600347c446c1f320b0a70f618ee32da160c70f6161c25b308b30ca7464f219390c5c63120c5c90060b0a9f3e0a68846447bf058549f50449303706da46dd236f91b6c0dbb06df846fd45dc4bb05116a2325170077142d207e285a7016883b943ae90b443ade463a8b0a5160246e14d48a2b099d0d064342a19e819f60d1a06c302e3d3ef02e3a50f21002513625650fc504005444891b8db627cf848da69c936540d0645c7a99945c74a23d44b434190d0a867a067d83618fe041721194e9c3d4627818a41f7ea3c01f9d05c842e88a1b87ddc6b58d4d41a29253c345e4b6613e0022ca1169111c040c444d0249d1a34a6a9433d01b0025422e3e089c69be14d485ac49d10459528a845a85c7a2e3927ec246e497c93d6080085c842062175148408dc60b908ca742e90305c18340b9b02002a16450c48d06433d019e542d411654744091b518f210010d1c8cfa033e08d84206414d1509c8cea0c62a1a1119f40ab726eb14420a69091b422d2a130952484d43f248e20d424100108b2845a444d01118206429a91ffe04e61420a27687f7c27683c7429a913b40a6a47ff83c6c0f880faa03f9013a413ac07a1479b28e604b6693d60b5894ae11fea09a09a0a16a133f0534450f0286d20d4287814360f5749d60f6b868d01b491b94246d194ea7d942d8016c41e1e0f9e07ef08d950d8086c14361236190cf40cf7067d033ec0cf206c4035d036681a2e06b003428a0101f8ca7715210014d10b90a76451d0284d5143c9f7e0a688a7a053d9a9a8200217214fb627e142b422b3d19f4055c055d019f00d8a8dc208008534536829ac014f411bc13e6015a1159ea77142a901b110818867a021401b003f7c1216171e8b8e42da02da9200c1a380d848ea6177e8f3e0a688a7a13388fc786af2940c358410010b90a7ca42a502a580f7007d202b3235794cc61ac2171e8b8e45bba6cf833e240591d9c14d1194ea75443bf01f040cac27914675029e814f60f7a53da219e50cf40d0606af01b0008b28b67054f017110afc159a16ce0a9e0fb8217214f3c056646af2357d0d62867a067b833ec1ade06ba06cd01a30121ea2f6046702c5c474085e018d5040042ad02adc081884660487a1a291a2c867a067b835bc0d740b17164d053442e423ffc4ed2851013b921b010d8286c2433d033dc19f40d6f036201ae80d6006c911c223de916ce0a9e02b3217b84d682fde0800a77142b421b110aa4067a11aa840c90970f7a8200217210ad08acf42a90154408188abb0ba927641ef5097b09f50a6a4289014513ab41001153c212e436021b090cf40cfa033c8345c0d60090e4487a159908cc7cfa1ebca1840f490534537089d390f248cea045320b5829a21721194ea723460b8183018340ff64675014403e76273e0fae21a3119f606b14de3040053268343c1a340d6b139689cc519f40d17035801599156e235d4061091b46b381b08407615d20800891b4563815400b00840c422881098124ea3c6121d053442e429be14df88a7a029b014e01436051011bb8530d0d8086c14361219e819ee0cfa036701b481acc06d6035801fa1153c0b6702b322ad80ab405d442e421728177e05e002f084dd50c840574433282bd932149b40388820fa121007e89379a14d114f414c351bba384937626ea91e68d178567a15a108008550055b840c829a229bd37347cec466a867a03622463829a2339c0ce80a76053da66d8325022984dba91aa132e177a0a6885c847ff81748172c0b9b03f2282d514f40a7b0fba87ddd45e42fde4d609b3a0b784fba383426710487a46f0171e846602c823c1848da123914d486544293014940cc28936466b01294124e93ee068d2347d0cf40cfe4d6505c9432a2337d27cc17804ce8164a0d800daa2ebb068a468ba19e819f406d2036104f1cfe0434691a3e867a067f01b001b5413c7171d23eb0bbd040142e4a9099194c8bef04cd2192510b6042e02cf095a82e4a19510de88dea46f5a1b701b7606de071b01c780e4a9a2e4d0a311e4d0a0c47461d0337c0bbc8bd60ca105c942f4826b830c42e3d3e7691720a688a1e050d8f4782e4a1951175405f605f788fad4cea311e09c230fa0ccc19420ab482ae1bce93d21bd51c3a0a690a6a4292025ec26c4329d196c97420369219e919ac2e3948be1a2a0ab4483e0b6c05bc304f067a067d034680da4942210d608670819091b4248a488820021721194e85d102e9019681d0c236d0819262349110aee42db02dac124ea62e196d067a034507cc9121c8d1b467b81ad84c86040c5018236682a8239f8653a32d916ee84223e4a175214d48532030f2600831803179222419e819f406d20361246e820021031356c0847090d06120613091112f74335c094c160a08008ebb078783e7846ca87dc4360221ac10ce5c6e1cee84360e59074c421b07598200298580ee8077603b503b780ee097540433260d930a210d87cb41001086c1754021903c181f7e0fbb0206219e50cf8867a067d01b000d1c0da746f50f77421b0edb8bc70de787cf25e9874325fe8f97a4840623c246d0a688492074783a591cee8cea3de7074c077325b8829a22e3d46ca0cea03b41c44871728f84b94c17210c9c8c9b4fdd0178031b43aec1e1e0fde07f381fd946ca9f1c0fb905c9437801ca809848bd60cd5040042e4225a812d609bb0ef5068a468ba19e819f406d20361246f829a2339c0ce80a6f053b029e849ec88e6414e1ff40819053442e42329d48d08c17060d81e6527d084490683a1a1119ee0cfa069d01ac013568a764145077403bb03b5d0e5813e8468321a150cf40cfb068d01b49228416a0168c92ee080085c8454b03e789b5c17210ab80acf45ed8b3682e4216e40ab40b8e436021b090cf40cfa06b781af00d601375458b08eed17b62b3e0a688a6f053b029e814f613c74ba101b491b54867a067f01a281a3e090e5283890f8200214d119ce0a6f053b029e814f613c74ba101b491b4c867a067b81a280d800d2a116224a3111ce14c9424321144105c10324abc8602147c90ce0cf2867c433d033e80d80068e06d3a4fb868321a150cf40cfb068d01b481b0c8ea20cf2867c433d033e80d80068e06d3a372829a2273d07bc1694169c1dc20b928de7072301341194c865245eb10958bad832990ca4864603220950c27d4919648b78de7832a238ad0e2c8e2e46db01b701b760de7071d01c700e50100b0330a1998a36c36ec1b74715649b824cc42a124e486df836f8e2ac21a810cc103208624fa249b893321a0c8685433d033ec3c0c0d860b8d044a2f51061103190665863d1f0282d30fb6848da34190d0aa4f6433d033ec1a340d860493a12a02e341118d42430bc2e729c555064993082e423ffc17f485ca17f705a2458b0534444b0148449f41b091b9410011236a16c10ae0927833d033e81a348eae0cf40cfa068d01b480d8413c74751235941ef0c3a0328218e02ef4931429a4100108b4845942232336832285088535239190e488db606dd81ba80e0a720a14ac1ec649b824e542a124d5926aa29a90a8010e04e44948182e4a32990ca48638212b0dce4374a36d81b7e0e2b072701c988cb4933138aa86da46dd236f91b6c0dbb06df838e8e064512c091888fa08c0046508cb4323c11f614261a0c8685433d033ec0da40d572deb12b10b9317470a690b6f47e1046e485d060803f1292c83b8c10050b92899f42682132809924f2614d485c95252292790964043c0a25864f4133e84d04b7a032990ca48bef27df22680a4088e3c21c0062548e7248d924aa38b90e308dbb06df837581b7c10e00e2a96f48a4088e3c21c0248d436d247381b6c109c188f1c550bef2512c1b9c916f47130400448da21fc088004920743039dd48fc85a51cf513c748ef08af468321a150cf40cfb036903619237c329d171e8b8e42da11a882dc81568171c903b15ff13c70e238ca786ef0381c9d244c1909844bb105ac1140b6ec16a02f1284261a8c06a52e3917c2194d2384119aa2e3d171c867a3d0f14c351b681b01486e1b0a0ab086dc1c1f0b0e2eed0b8f45c722daca0bc246d121e890e423212f386c3237a86dd270ecf7e4100521f4123a080285c9454d02a6c56b414d10a440c260ccb05c84653a1b100da4908a09128a0713ef040042e4219f00d8a040c44bb85d4827c0650833d033e81a340d173e33053444e72430862f2423829a2295920bc29a90a4c0c6f13ef048e4535215210a12852520790a6a433c01820328418c0196c8c760ba905c845fb017e82ea414d10a1c0a1f07b724eb07adc1080261429f92e840d564a21a18482e4a2ffc0c08177a08408e6a14d4a3f80ca905c84653a32790c9c8630062f018f018f6856618de27da0b6817180b8b18260d81091b51fd8ca7848da34680d2804a9124f05ba05bb1288863786508677033ac330c246d0a68893a05b502918147e8c96112e21004d36a26d911b68e6a0ca88661431c8321c328412390ca885be04a3819a42dc44380244c36ec1bde269a0a420b6a127d091b429a2329d16fe0b6a02da05db0493c14b8254c4f7029a484b916ce0a9e082e86c18d6406528653a3318635419e819f40d1a036901b091bd429a9145c19421a2e8cfa0361016d85c7c8ef848dc80c02b3484b9233c8e821a3406bc11dc892782ad016e459b4239d0b5c2da808c82c9e194ca22e0ca505510ba90679433e219e819f406c006d382e3d46e82e3a0da406c247510da705c7a2e3912368ca742dd02dd897748d5d0890415e153c8caa0800868a03590243d08322bae0b928bd7155f091b433ca19f10cf40cfa068301a3808b492a508b30e3a438f236d81b760e4e0392016b08cb4246d08b484594222a31e82e421b010d84867a067d019e40d601f2502b422a7c2ea4246d194e93c738f106c54e40a33e8be3c246d2360329e278e5e2e154c15a20ba88aa608190d6b0b01091b433ca19f10cf40cfa036001a3901e410982c04246d194e8b5e05af85c48d622341d19ee0d6646b7206a10579440844701541059c34192ee68306089005b60aed040046830357808b2884e159f0b5a11a2250610db48dba46df236d81b760dbf072301ca00e30865e4352869616ac233c4727285911b6c064625211a6a0e130b561134046592dc084b21b7c901a459f089b0819068a06af1f5b867d01b09162c1b0146521b0a0a688a7e4d3a0b8f85b386ca85c7c2d9c2c9419e819f40679068ba2f686350b2b848da16e40b0a05c44a2022da8113e249e460c07e843c901ff82e8413c74369236a90cf40cfe068301a280d800d1f0dc903bbd16ae07ee42dc816140b888459444f93ee82e422d5816b422ed45d383f390eec8fda4e0d22c5848da19e50cf8867a067d01a280d1c8b7e0800890f4487211989e74363d0d94867a067da11689d3a2c9848da5d08278e86d246d5219e819fc068a03600347c45b6878443b521e19121e890e447381190493c10011236a2d24487a2439372407e244750239d0b6c1dc5458a1dca127e237e0db48dba46db036ec1c7407282797125250b504d08200a5b882e4c2d9c160e05b90b890400448da29a94502a2b3115221170123e076003b281da1278e8a2e036927c883a64246d14d48491074303a3c1cf48e9649e3a28b8145406d243962399d0cf408ce3e430a6a5150a14583e4c29a9453c85160f250a6a514708a690a2c3fda14d4851603ff03bbd2e8413c74369236a90cf40cfe03450347d0bc429a9145c0a2603f421ff81fec0f6f49e3a5c000da48daa433d033f913a489c40fd087c9074b01da00ffc0ff609e3a1b491b54867a067f034180d800d1f446d17ed28f7222151168893c274e88b7072b03aa80ec40ece44cf21f90ca913c74369236a90cf40cfe068301b001a3e225a112d888d83b8c185883fc161497645061446c3ade0c4c8e3a438f247581b6c0dbb0fa9839380e48865e0800891b443f0395c1cbc0e6e03a201d242e8413c74369236a90cf40cfe06830347c0b0a045a422ca1138113e20a80819045a42230223cd61c2d9c161c1d6e0b890400448da11041cf4a1340e6122120b9305c9436d236f9423a8db606df838e81c8c07180312a32994420194a0b92865450fda39bc1d560cba1107887a00b928ca64329286b51c2c8dbb038f018950c4c8bea365d05c94715a1c611b6c0dbf06f381c241c7e0e4606df02b690ad88ca642f5018e5080292524268225fc10be20aa0ca8a1ed4715a38b91b6c0dbb071d039180e5006254313232990ca4866620ff05c950c9a36d81c9c21e2439221c951b7606de038f0385c91c432990ca490aa10d6a5c80312c29a91ffe07fc03a303a381d8e0764078d81f100f8a0fef07fda1f99278e97420369236a90cf40cfe03450347c37240eeb451702d6810f621a910c9a86941b6c07ac43750438043540ca6432923168435a8e17438621b781b7e06e8037b0246909a08462025d170882e4a2b69431815b2433c100608028e2b471724900914c100543268db603750393821c021974392a1c9923cc86de06df8385c0dd247620b928654465328628329417250e120e46056d215b1194c865242f502fb82ef418e018de45460b9286544322832388ae41001121e890e42329f238200210c90bcc1b691b7c8db606df81c60935c10d02064100112368a6a4f8c82439121e87ae428883dbd08e808e60f93040c8473890e85bb059c8200a172512fe04c0276b128f126d0bdb0ba905c9472721ca11b6c0dbb071d038b82128189a118c4f3a0c3c271e16ee337a0ba88cb64362a33e86d3c246d0a6886c046c3a19e819fc0d1a035605170493c246d0a688ca74254014b82e1417160a5c84220938235a0b908ca743272327918be062e02ea21b110d8a867a067d01b001b4e126e0b8b0586054f11a385b381124161c1c25058713e8844f092785b3816185c7c40bc9e5c37b80df4698a08028a6a45430403d1c9c872846db036ec1bf60dba04fd2237841541b691b7c8db606df838e80e30102f0c4d0d1a03461b92848da1721194e8b5e05af83f781fce05c542ea27c6836047d742e4c4a810514329d0da406d9066f0cb686b781af0162c1672274e4faa112e12920e508dbb06dd0506023b6487a0d889f390d8b04501e7d045008b30a6a42e4a1951183c0c1f07aba311d0a48097b4175040142e4a195112fc101e42ef221bc1c5687164717238bd2e728db6036e036ec0dbc0dce06f38381c0ddc0dff070301c701bac0dfa09292402c21c0085b021701225187c90514339019c44ad411e8244c19510db48dba46db036ec1c74072808128c47868321a150cf40cfb068d0361827662e3a1c7693eb09b10db6071d06268c9e84d08f9b20a285bb106382e42329d182e0c1a15d7091b42dc816f03e4c4c420b908ca743148b178222892782002243d40d40419115f05b9171d053442e423ffc158c1fa45008015990bdc205850328821d1a0c86844342a6b590cf40cfa067d814400da406c906c302fdd171e8b8e45cb02e5c9794100112368534503da29dc08b2845a420c81114124e84a604a7977a903c881bc457c10011236841902228243d124e8d17467d01b080b782e3a40d48d17467d01b080afc2e3a1236890f448722318094c249e08008534468d219e81a0c068a036002e3940b28a770487a1064f55c15f822cc14d10b908fff02b7081111a0c86844342a6b590cf40cfa067d814400d920d8605fba2e3d171c8b9605cb9e87848da80e90d148d17433d033e81a3406c205c7a4fd85c7410010a6885c85016a2e6840608a770e4981165109c103208009f3b0f9f090e8200280843e76090e4214010311e2c0f1e0a61a1b0919f406c93fdd0400429a23ffc14ee05100e498116508b48bf74427011201b1e840c4fe9819e81e2c0f1e3d130400429a217210bc20ac70fdb015b8153c05500ff421b010d8286c2433d033dc19f40679068d01a181a2e06c90ff7010313fe88a77022ca116908907f4e0800891b4487a24393e320426352705c847ff83c581e3c0b9f0f798bf782002246d0a688b8f45c722b980b6c045a4457a29dc129e1f3b0493a34690cf4068a04872109808188f16078f14c382002246d0a6885c847ff81b010d84867a067d034681a2e06c90493a2268094c040c448722e7c0a202fde171e9fa6171d0590171f0de7037c0668426741721194e8c4f03140c9b829a217211a0c86844342a6b590cf40cfa067d814401b0c137545c7a2e39173605ce3d0f0b6a02da1e068567a15a139ec0400429a22a780aa01f910fbe229dc3e761f5c42062345d109c0cfa0457a1b0815cc2e3e0800853446832341d0d0886854d6b219e819ee0cfa067d828780cf20686068b8361808188b8f4214016d811b4121608009c93022ca7d9022d42da881fc2c3c3ee08679433e219e819f4068e26ef04004fb1a345d0d188cfa067d81a100d620459422d22b3d0ad0884e3e7b090f448724e5d0d088cfa03581f5b8fa985de8fac82b3d3e8415a21abc86b0433d033e81a3406c23e610e2b4717236d81b760e3a03940403c312429a90df80dfe050b2285d0a22277e11ce249e0b908c4e03fc85d482002243d121c88370214040c820d040c86fd89fa833ca19f10cf40cfa03471f32835824c1419f406c2171d068a036007c585c7c10050db40dee037d020a9134c5c7e1bdc06fa04d304e484630927820021618e53411d0206419e80d14243e0a688a3f02db0112849f41b013cda867a0d89090f4d56890e82c21ebc897b8b8e86cf27a303684329d16ce0b8f436021b090cf40cfa036901b400c9c8c9e463b018b865b41231292640f211f616ec091905b902af0b368715a1c611b6c0dbf2b3106da46dd236f91b6c0dbb06df838e80e50071820590400448da14d10b908ca74eb4216583d9e84080204821fc088008af46832341d0d088685433d033dc19f40cfb036201b481b3406b003680361839440b8f45c72175116ce0b6b02fd032d90cd87aaa080085c84f4aa1028102c1ec80f628b8e82e427aec171e86c04361219e819f406c40358072880ba885fa055b0acf82e42329d16d61ea3454f82b983d6685fa3d3305c84f5482b3d156c05d44362219e81a0c057e115f1e6f0c9d05344358272d919f40a770342045a8653a7a740ad08d5e433d01b488d441721194e85fa05fb017510d8a8cfa06d391a882002172139021e8542a502a580acc8d5e4358219e819f406c205c7a2e390b6c0b6b3c0d053442e4279943cda0b8f45c722d9c0b6c0b6b0f03219e81abc06cc06cf072880ba885fa02b422b3d0aa005f20e5aa1931143e18da080085c8436021b090cf40cfa033c81ac0e54c10011236853442e42329d1ffe0967025a025a8096c0e9e077f01e040f100f17078da3c7c100e040605cd02e7c3c201e2805c721b010d8286c246c3219e819ee0cfa067d834681ad60d9706b3036580d6006d00342815a1159e93e80d95229dc139e064e464f278ac3c5a08af457b8227c124e85b609208576856f811502c0c329d1ffe0cd70c39091b4f0c02e3d0d8086c246c3219e819f40cfb068d01ac00d0a0acf42de015f83510249e0b6c0b6b0f03219e81a0c0d5e0f0122b982b4429a90bf209da0edea2d9c0b6c0b6b0f00278190cf471b612368ca7468d01b488d74246d254422be123685344653a2e390d8086c14361236190cf40cf7067d033ec1a1e0d1a034a035381ad606d206cd01b400d0a0927465b24fa00a5c07784200a14d114d48ca742df06ca9113e14c9453b8273c115e847103bd215c40b028619066b8140019368efa423c218d90a2404c8052f023fc09e2192546db01b881bce0e1f071d04949099c858a041d825f80c4a843e46779c74829a2329d1ffe0b8f436021b050d848d86433d033dc19f40cfb0687834681a9c0d6b06b78365c0da406d9034301a901acc06ba06cb01b581a2e06b0034284f6c27d01cf602b326ca914dc0539053b8273c3ae01d724224011502ea29d8a42c9218b8192c0cb646138337915ec468e194e8fff0ebf032d9184e0574457b03379192c063c027a06a0823c4329d1ffe0caa030e016050ae406654d400325811b40500048784788457a2bdc5754246d27c64a8e1236845a422ca1120129e249e14ee6caa0800891b429a21721194e8fff0e99873a9102e0e9b05cf81e1939869cd8036021b050d848d86433d033dc19f40cfb068d035bc0d780d97036901b581a2e068502dc874990a20090f448724b7111ce053904e78249d0b6c0464058b015680acc8acf459b231dc192c0cb6430e0199515bc483e080085c84407810200812073e4e6c0737c394405d44e50217e8153c15a208009cea440b83a6c080c07864e6c0730d0d8086c146c3219e819ee0cfb0687834681ade06bc036901b580d0a1cf742dc8742d16ce0b160e7a9cf88e7c22a78158e0b16048da14d1194e8b36459ba18f818ee0c960477a1298196c84594457a14e415ce19960ab4159a0ad08a9e0f09091b4653a16d816d60ae609470249d196c88af4253031dc2ce410010b909cce440b01d7139b01ca20e6f817510bf4055c159f0ca7436221b150cf40cfa03600369ce68c329d1abc86b0433d033e80da406c205c7a2e3916d6417a39021cc14200217210a940a9607cda15990d608cfa036102e3d251c2e3a0a6885c84e56a29dc391805d442fd072d8159e856842a81cb58e338ca7820021721157605f20206219390cf2867a1b3d040042e42724c25401ca202ea217e8159e8568455d8154020642a7c17ec15a20b9085d442fd0157018f40acf46af21ac10cf40cfa0b8921b0816d62e3e0cf2867c433d033e81a0c06c003471299854f9c6c89f421124e29429a91c568e2e46db036ec1c0e0dd608700548848da329d0d8886c5433d033e80d80068e06d382e3d171c85b605b591ae82e4a5e4538b00df642ef21b7038b416f8e29c1b00a61c14d1194e8cea05fb015a11abc86b04358a19e819f40cfb036901b080da20b8f45c72193916d649ba358e37fa19f41a960802842c3519051614d50401421d1a6c870f858a86832341d0cf40cf7034c834e8a2dc29a9145c329a14d486544517107985c7a2e3916d646a20a688cea053d83bbd0f9207fe07fb17898d9514c385871c2f8bae100f8537829d814f613c74ba101b491b54867a067f01a281a3e6e4a0800891b4d898708d10fe04400220839e9115e8b670683a41602bb414d135a01b86453d814e414ee04e80dc607060e0241b0138121b0a14d4887b0a2424e9d0a2c06da46dd236f9214a0db606dd836fc1c8c0728038c1b4c833d033e80cf20d1a068b9b9282002172110f613a7436d236dd1b748dbe46db01b701b760dbf06f3838e81c8c0df606f781ca00e3010350da606f90379e854a054b02a5c0f7007d203eb02038173c133e1dbd0ca7432a21df81e2c0f1e03c221e490ef094c345b3830b80d8086c14330a19e819ee0cd6036901b58196c862e0ccb05c84653a195137780f7a03f203f380fd08f2e4a61a30b8326086c04360a19850bd8067a067b83358d3dc2d9c171e86c04360a1b090cf40cf7067d019e41a3406c4036901b581a2e1baa0dc901dd80ee86e7614d48654476da1e51121e8c2e0c98223380cc284ca03d2214c80a286a5a0b908ca7432a26e481dde8ed74617064c10cc285ec066b146682002246d121e890e423201198d54c10011236845c075b26d1410f66c5e0800891b429a221ec274e86da46dd236f91b6c0dbb06df838e81c8c0728038c06d3028901b6b422e022e81d6c874c43b42121516ce0cea3629089f34dd040042e426ca836b81b5642a502a58152e07b803e901f58101c0b9e076f24bb099f41df81e2c0f1e03c221da92f126c6236a28b6707bd01f901f9c6a0e0a688b8f42e2233a827246d2a14d48516273707c903ff1a83822d2223808906b0e0b4c0b4e03b421d3114d49418451701b691b748dbe4852836d81b760dbf072301ca00e3069f61c568e2e46db036ec1c8c0728301d0bcf0bbd0a6a4a0c228b88e2c1001123686c046c3219e819f60679068d01a1408b48459444701120113e044e0493a1df80f70103216ce2e3e0e98890f45b385d7c68bc246d14d485c842e4a329d16bc0b5f02d883c3c1f3c0fde07f383f1935e28ce6033c0403d0b8c9811039421b011b0c91a346dd819e819f60aa7071701b100d0a05d449f4017b020b43cbe0b9085c94d6e817110d8086c146c3219e819ee0cfb0362035980d0a057449f402a9c1e5e85d44615817b0d48c29a9302297cc42d105061145c11c50fd306854bb8033ecbaac249d113e05bc28811a87201f05bc044f81719287022be12368d1a0d5417518388a36d872341b110cf4363e111c116a0800891b4653a32d92e8406d246d5210310cf40cfe06830347c31921166123685c8446d216d809380aee4555a17900bc2327a0800891b42328231c08188472124f0ea703dc03b6d28b486a946ab2355d0cf40cfa067d819e41a2e06850487a4e5c48741cb10b523a5a099c89c744bd89a68457a127046d417790e308dbf06df13a785b586658200a195110ae1a0a2f230448115f072846dd836e89d3c113820645da8d3942368487c33e8368414d118bc05200ccb0a6a4517139b836201b480dac05d4465b22dac9efc29f91b0e8cfe0d59045942271798844d0223820641138bc342b6c2bcc21bc415436fc394c36d81c564f5214d4891742a2048a85352289811f6245e134c271e14d48a2b2fdb053442b703d3d143e1874020021005091c8a6a432a23ffc33e6840204158223833541a3442d902d980e840ebf03c501f440fe20fe647f583b9d0fd487a047dd227681456087b0cff01e6120168de746db01b680e22082a42b0823e859fc68c833fc67c208028a6a42df0682c0e78075a07cb83c1c0fbc07e007dba3cf90f78077044ed028ac341a8431043781169105486da46dd236f91b6c0dbb06df8387c1c740728038c0403c341e079642c5102c829a228f8c104663833fc1e5a340851221bec8df7436e036ec1c9e07193399087b075b8680033fc3cba09a86782184e2bba0800891b429a228f8304009760bcc211613002082e044f980a8200267bc307060961ffe67a21ffe19b1431803178335419df0cf203f981dd68fbe443d999d8ce683f1c28908eb707bd998a848da14d1194e8449051f066d11a0c8685433d033ec1a3406d206ab83618196c8a7e4337014b8862410c4ce5417e10c9019860b908ca74227011651a0c867a06b581b100da405d4465b22af816ee061a0b05040142e4a1cf00eb40f97078381f780fc04abe0800845a442304588200264d108620846021286610334a98aa43048fb687ff83f990c123eea1f8e199d47bd86634a244311d09c01362188e8c2e0cc30a6a47ff83fe81d1c076403c701f141f5607f80775a1fb10f428f364515813a4327a402e1d6e1984331513e515af0a6a44ed028ac1f34149943c29969829a2329d08920a3e022c234191a0e8685433d033dc19f60d1a034c835ac0da40691034b034e81acc06d606ab813483046142f053f232d919b6160a1f9e04014247229a90ca89942422102218110e07450398a399932a0195446f3a1bd11b6c06dc037d039380df265160b9292524268213289f8429a90ca88e2b438b238b91b6c06dc06dd81be01bec07280a63019850c3c5c66327a07e5079fa402c797413282ef429a91bce8deb49e1a36d80dbc04b1036d01ba8c98c1721319085ca324506e82fbd05c9436d236e91b7c8db606dd836fc1c740728038c0403ca4a41bf01bfc09df141f044e055f06475098c18d231d50534422702af808b28d064683a1a150cf40cf7067d834680d2806990351035ac0da40686034b034e80d480d5a06b301b581b0c04d204ef063ed09788449051f05154135685c642b80aff829a261f9147e13d20802848e4535222fc08c00ea643a8228ac10f604c8052f05235141e989e1b9d091b429a211651a0c8d074342a19e819ee0cfb067f834680d2806d2034b01a901aae042a4c4e812f0124e8a3f027a213f853f412f8415414d1147c13e84683a5c0119ee0b6b061301b58332c2268493c630d0cf40d0602270459831e0cb682e4234680d2806a206b581b100da405d44227011651a0e86844342a33dc19f40cfb034301a901acc06d6036803618c4b4379d1b6c1bea3140133a1ffe1f9a14d48a2b043d8134127868deb425881b780dd012321b6c379e1bce8db61bfd05344653a295c11d60a7e4254a14808d6c246d194e9883064d26224124e85bc02e322dac196c8cd7031e02778c18c14d1194e85b6051f8171927be46a20b9085e205df817843066091b429a2249d11ae05bc04f5a13d913bc8a6b047584a982002246d14d485c84653a3ffc189e0628031501d241d9c0f8f07f502e5c0b9c0cae03fe23efd0eec8fda47ad227680c12087b0515860f119ee0686068d81a903084867a034a01ab81ad60d97030e06120124e889f02de01609157e840230630534449b828fc278604f4425d04d087ff8363c1b3c60e60800882f041709eb87ff81b201b3e05fc193504004206221b90cf2867a0d0305b602240aee82002246d0a688927446b816f013d485824535810a0a64c249d0cf4346a0818975e2f3105344613014884d5c10011a0c97d2433d025d8bb8c114029e81508433d16dd83c9216a43b541fd90b523b9a0fb285a91dbd0fc642d307f6822817fb832a232990ca48c6f213b092742db024f90d208d26433d033ec0d32069e2f910d1a468f219e819f6069c069b97c88a6e95968200214d10b9084b6077ba1de1147c279e080085c842a502a5c1e56844915d50709470ba36d80dbc06da037501ba021c05f7a0db48dba46db036ec1b9c0dd60870048c8200a12390918891a447b823e8126c88db10550e464893944b872d22d3873dc34191a0e867a067b81a641a745f221f8c8b4e1dcd07cc45a70ede826909aa86d393c785352145809a090aa4a340deb82002246d194e8d064683a1a150cf40cf7067d819e41a3406d20348835981b0c040c49e381719111c0b7702de02bb9196c89274332011a049f417210b928ca7432a21840185c0c2b0330a177919ac05ec065b2175116d60aaa15dd0400448da116908b2888e02240227c80cc100510ac085709cb0db61c57089f08b1116f201f0b8f49790b8e829a229e825ca4f1e0800891b4360236190cf40cfb033c834680d0a040c4493a111422d42e39090a94430d850448127d045a422ca2238a52c19e80da44f1e0cf210320d0a941e067d836185c7412a50a5c32da1a0c8685433d033ec0da40d8609e394c38247229a9095409570a91119b171f171a1a0d13c7171f0dbb0e510e464392a36d80dbc06da0715975286c30b8f8435010d03b8437ac9f54246d1a3406940a648927820025d082e00040c422ca105822c41a152e008cfb033a0355c53f414d10cf2867c433d033e80d520da72deb09970647050886178311d1c74871e46db036ec0db40e2b06f513ea82e4a1bc01bce0e3a02682311d0bd2130a08028716438c21b701b7e0df606df05c7c41542fa8324c4f3438f4100509c8885b138f09de09e9040c433d0679829904e48332a1b0519ee1b5a0b92899727e314b80bbd05c846b781b10162c05d442ae1062830f030e84cd432d9233e1b020a6884f646a3a1a910cf40cf7036901aa8b7ac14d1194e8d064342a19e819f606d206ab84f1c196c852c14fd13c714fd0e2b4934236d892bc3ffc0c101f9a1ffe060803050fbe8200a17251b9c86e846db01b780db40deb092921341132c0997279314bc0e4906de06f593ac82002246d0a6885c84653a19e41a1e0d1a034a034bc1a7e0d6b0362036380d9c06d2036c85a150d828d87467b833f80d220d3a06b3036680dac06ac0b4a05aa0124e8521049f25ac0196c8b77052d830dc19bc8a7e42c1226fd0be4042904fd898f82e42309809ac8aee4332a27980bcc059118d70400429a21721194e85bc052d053252d2e0cb642910309809ac8aee420e0179808188428297705c8461b85a2066f4246d0b908ca745b5816d828be12f2065b2249d186e0cde4a64a1609137e859a2b35091b4653a530d2cec165f42dc8171916d605b60a2f832d9124e8c37066f22cb8a64c246d194e8b6702e3216f016ee0927465b25190184c1662467d81ad015dc8b1e02c7024f90cca8d27467f06d88693036bc289224fa0800891b429a2329d2c068a5a0535814d814ac0a5b0a2f8249d0c820cb642e3230982c280aee42bb215e80af8161c0b0fa58fd080408c6020c011e4127c84844348a33dc68b410010b908fff0206258a02c62066542f201751155685f446ad22fed19ee1b220b908dae46d7a33e819f60d5b034f02aad0bcc135a0b9084dc0262826ad0ba8869e42f2033ec1b5e19962ba885aa467b8d7e8200217210ac80a9f02a801751081884c50be9040042e42359d0d688d6a467d033ec19fc0d2e0693036bc1a7c093e4332a13590bca09e62bbf0400448da14d10b908ca74ad28249d0b6c052102e322ddc196c8c260ae48575119ee06aa06bf029f90b5495de46b3a1ad11ad48cfa067d833f81a5c0d2606d7834f8127c8665426b2179409e4083612f5040042e422bb90aec8a9f02a8015f00ba8840c426289bf834301a441a740d66036b024f909ac8aee4332a20e813cc11b20a6895b3049f21a450d248d264693a33dc19f40cfb067f01aa81b36069e035a01b6014fc84d6457721995143c0bce18d7053442e422418118c08c7053f21aa919ee0696069d01b5809ac866542f2897a82e42329d0b7814c942e322dac196c8c37066f226fd0b0489fe05f3864286f3836f89d6410011236853442e42329d0b52153e0ab4a22380890156c433d01a041a0c0dab022ca21b9084808470ab78249d1a36868e468f2347d19ee0cfa067d833f80d4006c5069b836a809a209ba426f229ac14b6145f28cf053442de02968a47419e41a3406942a290400448da14d10b908ca7422c234191a0e8684433d033dc19f40679068d01a641a7e06c4036901a441acc06d60368013442a408a5a0535814d814b6145f0493a24f9196c93df02ea230d809bc84c505f302f7808188c9a441b8331857741001123685c84653a112408b08d064683a19e819ee0d1a034a034fc0d5c0d6b036901b640d220696069d035980dac142f02e322dac0b6c145f065b2249d186e50d60b908ca74a64226f90be20c3702ea232d90c220b6b02e3215f02bb41001123685344224822380890040c4493a16f014b404a9442794c882002246d0a688d06035f0116508b085aa424082238089004320206233d90cf88cf7067d034a80d1c14cb124f0400429a229bc278e86d246d32369d0da8867a067b833e819f60d060350019f01a6e0459422c21124111c04d10206210904dd41001123685344360236190cf40cfb033c834680d280685022ca1161111c044802062249d108e05bc052d04a982de04a9834c834fca41429a9185c0a4f09b51328171d0b8e4a5da1b01186e067a06b5858286dd871e8653a52b424e052d60ca88cb7030a146d82e4252b4278e05c64360219e81ad606c4294d05c846d32369d19ee0cfa035b01b14286c160a0800891b444f0226c08188679433e219e819f40d0603470416422d41fb90b4c1f8a1ef485a20f7d0691127d105a188f0401448d2123111b6047c10551488095304014247222f8117e245e11dc12a61a548d2b467b833ec0d3406a1026889ba83752375d1b6c0dbf072301ca48cb4172515b4856c42b081580246405de42f40626873f2168873dc3f1d0b441faa1ef685a21efd0c3e188f0db6047d10f689478e4684ed0a6a836f0725861b032d927be1752123685344653a14840a444a220a688a5a052d928c82908a7e826909ab848da14d1194e8518028c8a7e829a2329d16fc0b77065b21488184c13df05558aee82140aff8393245888c4c2c7c332c51150b520b4e0fd1077142d30eef867d0d1782908223c4d5c1721194e860c060d0581874d22d3875bc1da50b4c3ade0d0a8cfb1b0d0c360ba909bf42c1233790952884f05f30abf848da14d1194e8b7e02de02ddc124e8cb64523024f9184c13df026b22bb90cca883a04f3097a868321a110cf40cfa068d0345c97bc4540200c246d194e894e05bd02439196c919f0d1505ec0bbd0400448da1b010d848d86433d033e819f60679068d0345c0d0a090e4487a2538124e88c6024e136e89f5249ad1bd48db606dd839380e3c40b20b78418e1ffe06c90368017f03264134112fc177a17ac177a123693d7194f06f4436e06f9892924ee4268414d1089204e808b505600bbd0bc7184f04480457a2be85754112022d4184418b6199627981c7a148c1996080085c842a60b1782dc87e282da02da8944433f868fc1c251c2c8db606dd839380e3c4f2e11d410321b76385a1b7637aa0c4c90430c4b05de4260882a829a2329d19ce0674196d048e46f3a37ad1b6c06de037501ba021c00936447b848c8200a172512fc04be02ef21330415434190d0a867a067d81b481b0c12f2171f0401492921341132c097f10550401443b810e44154123914d4865442df028dc0a38092b0497025982a441951194c91ce083c0c4782002116908b284190213040c8200a29a9182c074403b101e301f0c0fa703f801fe41fec8516043b810e4105486da46dd236f91b6c0dbb06df839180e50071802dc83f5916ac465a1a0c068a25bd05c847ff81ac00d920acf42b3217845fbc1031084c22be0c123c1a0800853442e423ffc0a92054a054b815300e70073a03ab03abc0f0407ba07cf81f481f4c0faa43eb03eb8101c05cc05cf04b5c1dbc895e097604cf926820b8f45c724d10202a8d5e4358a19e819f60d1a034612f7829a214400c101f660d848cfa035810158200a4cb0171c86c2467d01ac00acc0f96443b810e42618082a436d236e91b6c0dbb071d01ca094244c991a34867a036002e3d0b784a860a689320433d034180d1406c025f50d0f03690246d25e40b8f4360a1b0919ee0cfa06b30345c0b7805b90493a4c4109382baa0a6884854487a286c23cc1005201e872846dd836e810ee20aa22a4345e0a688d5e435821ac50cf40cfa067d834680d0806c2034602e3d25ee8a77252f091b4487a24391276094e124f091b4653a16f016ee092745b70cb6829a2329d19ce0674053d029ec196c86d246d5219e819fc0d0603450347c121e890e448da116508b484a6024e09278200a14d114d48ca749532339819ce06740675032d90fb286d246d3228b80cf40cf706af01ae41af4056607cb210e010ec0c0f05ad020a90db48dba46df21f311b6c0dbb06df839180e50071808f6046587cdc30180bfc177a0874082a46df236fc17fe0604038c05de8800082a85158a6a892707cc844f0223c493c16f0493c253c16ee4a321abc86b0433d033e81a340684036102e3d171c891b422ca1169129e049e124f0dbb06eb10e08723065286db06ea85bb016e812368ca742db02dac124e8cb6468fa33f86d5429a90ca88fff05c721b010cf40d6b06cb82bf915fe8619022801e790c3884ea066b0311d0cc2861021b9095f0a690b6b196d0cc703360cb6849b211e8415417251bce0e3a24bb04014715a1c611b6c0dbf06e70379c1b7c091a4268220f8415418990c4a92524268217a40bec177a08028dce06f381231085c0a6a44ed099f82ef21300238414d1194e8fff04af82d9c234e11a345c7a1b0519ee06ba06cb01649198c309e1b6c0dbb06e701c241bac056c487002178246415b115b48625431322fac0bd0177a08028e3a438f236d81b7606da03750373c1c2c484e08028e2b471721c611b6c0dbb06df837380e120dd606df12138200a39390e50872946db036ec1b7e0dce0384836e81bae0ada4415243808ee436d871d416e4239e903b171d0401429a2329d19ce06740675032d90fb286d246d3219e819ee0d5e035c835e823d88e464393236d81b7e06da0374847c90862056608a80f9682462246908e20462059ba1700593432990ca48c5a031d016490b802cda08028e464392a1c991b6c06de06df81b681c2e06e92073083f1235040146e7838580918885e0ad90e3a438f236d81b760e2b072701c90855416e457f41b691b748dbe46db036ec1b7e0e46039401c6085541b691b748dbe46db036ec1b7e0e46039401c608cb4246d194e8d5e4358219e819f40d1a036901b0823580b8f45c722da80b68092745bd0cb6848da14d112b604ae124f0b77196d0b67022482e3d23402baa16ce0b8f42ba24160360c19e836941ae919ee1b0614ce152219f41b0a0802848e446f011b887d4172522c019520802848e472721ca10e528db606dd836fc1b9c0dba06eb91758200a12391c8c872646db036fc0db406ea037491758200a12391c568e2e438c236d81b760dbf06e7037581b7c048c448d220a911ee4366167c2b5e0b4245ba1b6c393a0a688a6a48a7a257c09cc04ea04eb81e791e56845002248456822c436fc11f440da194c86524322019180cc28c6e0bbd0d064683a19e819ee0d6b06b302bfd16fc2baa19f41a1220d819860870452e14d490bd08a5219e0834421d841541005227e8e2b471721c611b6c0dbb06df837381bac0dbe21d90401487d844a522720c47489b8e3a8200a44d11b6c06da0874882a8200a39180f9885a602d281f651f2c90aa443b01ca121ee20aa224a111b188f0db6037510e08200a38e90e3c8db606dd81b680dd40dcf0415243808744444d21c086ea46eba36d81b7e0e46039490ab8200a1f310b4c07d94882042a91c9c87284394a36d81b760dbf06e7036e81bae43f208028e464393236d81b7e06da037501ba421d020aa21ea41a2126c882a46eb236ec6dd437382464100521868e464393236d81b7e06da037501ba4105490e00874221d8853c12390918891a446d824d90f9888f702d10f9b8247229a9096004b1126d0662061704360795c236c49b4246d0a688ca744af813a008920aeb4359235990cf40cf7068d01b481a0e06c1065b2116119ce0b77044f8418c2e341725194c865245e7817790c8c4196091c8a6a432a242a5096004b10547824d90dd48dd646eba36d81b760dbf071d039181c5c0729210b1068484086548849a10e01f2c85a50f990654471d21c791b6c0dbb0715839380e4841e60c8819860b9285be070f839180b1486524615019182ef430a82ef441980ca8848c46e72373d0dd28db606dd836fc1c560e4e038f01c98201e10750623a419c0fb28652483f0337c330c1725194c8652463702fa82ef4329920ec06660cc3106f0b9305c9432a241ac0cc2906703eca32990ca48bcf064385de832a21998194c07d942d307cc847d03e6d0b441f320b6c249e194e86bc036902cd90b7432da19ee06ba164d067a0d810c2b0bbd0448124f0cf71acd045a46b3233dc683c10b84cfc35d919f4359e091c8a6a42e4a1951126c84a102370152113be0672061f2299d17d405f60a1505c9432a230a80c2c409a16ec249e0c4c90350c4b08f6126d06c0433d0d6b841522469107e2b6a0dd212320b928654461d818780bbc86140cc305c9460382ff82ef417250ca886264312a30ac185c05de461d066182002246d1ffe07c407d501fc880cc10050b9284be04bf100386df871882062249d0cf88cfa0d1d05f90304018240fb28f9645a78ace8535219510cec0cef0cc3040142e4a1341133e84be04bf01324099405de441521c611b7e36fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17685 21780 == neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 84 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 84 ||| pos 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17685 21780 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 26, 28, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 84 ||| pos 103 ||| pos 106)) (b8 : f 8 = true) (b20 : f 20 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b48 : f 48 = true) (b84 : f 84 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 77, 79, 97, 169, 206, 212] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 84 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b39 b48 b84 b103 b106
