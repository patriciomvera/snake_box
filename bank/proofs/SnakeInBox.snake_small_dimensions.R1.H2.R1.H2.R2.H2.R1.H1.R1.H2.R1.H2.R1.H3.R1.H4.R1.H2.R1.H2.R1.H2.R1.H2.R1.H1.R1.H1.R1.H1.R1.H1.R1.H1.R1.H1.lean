import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 9866109059) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 17043571204103) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43432789794823) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 48932092846103) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 10671595675) (leaf 12550660251)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 1384489) (leaf 31338833174537)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 103915460010125)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 64325255864341))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (leaf 134702859460773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 34638307680295) (leaf 65425170161715))) (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 17248559295) (leaf 12953559225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 124807791796355)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 56630151028807)) (.fork (leaf 56629748359175) (.fork (leaf 56630151012359) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 42336231399437) (.fork (leaf 100344827939109294114947140) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 121510062301381)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295)))))) (.fork (.fork (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)) (.fork (leaf 131405666967751) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 114912858316945)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327403610181)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 136903762026697) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 69825498701903)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 105785658223678075989245982)) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 6778806339) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 16309313731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913457) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (leaf 112434528969722038816768052))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833403)) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (.fork (leaf 17114816755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276537) (leaf 4211007))) (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4211023) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4292959) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4211055)) (.fork (leaf 4260207) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456841) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4440469)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4456913) (leaf 4489681)) (.fork (leaf 4440531) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4407775)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424165) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4440557)))) (.fork (.fork (leaf 4424181) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (leaf 1925131))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825761358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 117659287601196) (leaf 11543470124))) (.fork (.fork (leaf 14698250284) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 112162400469046)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 12214755382)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 13825957966) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004)))))) (.fork (.fork (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b1b144f9a612120ac89734c25242cd2089c9334c30042cf20a790b2c824e43c813c6987148294413013469860085c441c221e409434c2a742d961ecb056985b4c3ee60b2b04dc836e416860d43059e8b6a62dba0c5c9ad4c33b4193925a98f998a6a273530b3d0f5c4a6a610e20c710b28825447f912ea9840082a7416a60dcb1b14834ac15a61f7306dc826e42d321e9904c08c2a61bb20c5c9054c7b242fd2081904544dca618021fc106108aca63ff2083505fc48ca618b216789e94cb3443fe92d298ba9824cc18e12529857683272725316c90b7487ba41c5121298bd98f8a62ea60e2b1b14c340c168526298f508f30274530d631514cef241a553229854e821f454913c2984698312a58530ccb056585d4c11a61f8b0625828343e193fc98714828c4130137c994c48372a4f9308950fd44ef2615a616aa95e4c2cac679316d30f6548f2615a616ca9ee4c2a542ff12dc98f22859e26b930b530f6985d4c13a60e2b0fe58f4427d930c01184087b226d930b5304c049b2617c62b0904f187b8c124617a30f894b32669a20caa9a64c2004153a09d90f6c8317413023f498fe58274c3da5374984b58381c56113b498b4e82dac5a92176b0fbd82d725a930be30435879ac4d120c6b04b585e8c1bf60e070f898248c13c53a499988822a25493167d062e4c9263d920cc90564836241c1208a89224c5d4c1c55384984058302c2ea608d3071582f2c7a213789860d8286c18d6166b058d823ac75c13d898be8835c25b130b610b70826024b13097b063582bea5313175306654c6263cb216591f44c2d7416721e409b44c208c71a126898435879ac18d6096b06fd8381c59132b090f714d226561209e29244c79043da209f89444c5d843dc209809044cac2416693f0985958bc2613aa16d30b8549c26115216b11d484ac2617c60d5304a987c4a7a130b9904624b4263d92169d04218247414e20d7104d885ac43e0a39f1063582c6c1a76097b04548243416ba0a9504fc8356c16b6175b0b35825ac2ed60c5b04dd833ac1976167905e682f743fba0e210bd48263273e31ec90b4e8216c12b6167905fc827e417ba0a9505ae822a445e3270105bd4f3c62d3a0b5d16188e3c249e30c6b0f754e3c63d92169d05ae892c41af60b7b0658859ac12d60a71046d87c6c1ba216f911484d5c61c560b4292b8cbe443c8139718b4e824743dd609eb06f5831ac2cd6096b04bd823ac14b60a7b0b3c82af445620b5c9238c30042d3a08430b1c878e43c82086b13c0831ac3dd6085b04ad82bec14e216790f7e87c1417ba0bf894d8c25ac16f531b18f6487bac13d60c6b0b3582c6c1ab608a9054a827e245630cfd0fee838842e120c6c9258c30042d3a0c59052c879047e630b5d05b585dac3ef52731860087b241086091d0fdc8216c18b60a5b0635859ac12d6086b057582c6c3eb608eb054d837ac1b763bd10f20832c448612c318f758d0c618d6097a9218c29c412e23ad106e885f4411520bcd04c482d3414c13bd1860087b241086091d0f688eb8414e20d710510826c42d620bcd045483234152a1fa89368c2a5410093ad18f64829c42d0a0dd1052a822a259a30ad306c54d34618ba24d18ba98372a71a30d63066282aac11a61ff29fa8c7de411f20b03046849d4676223e509da8c30043d92097b05bd87dec18d6096b0bb587bac18361f1b05b58e1427ca30c010f648216c14b6165b0635825ac1ad6086b058d837ac123638518f208332415921fc113484fe4610b60a7897c8c21ac6f230c6b042d49e4611f20b430f798234c12552391860087b2412f60b7b0fbd831ac12d6176b0f758306c3e360b6b1a7049a461c1220e09d48c7b2416361f5b1148c22a414aa0c849648c58f43de20b5d05648a24612f60c6b060d482463d060d430702838ac2ea609f29d88c216c66823311863582c6a4623098904544f4464bc20a9c9688c31ac12f639109288c2ce416b939118b4e82bf43efa0b5c9088c2004153a080d0ffa8f0441a7a09810fda8317244230dcd1e404f046153a0b530f6985d4c13a61e8b071587f2c3fea0d4305a1834f415ba0c5c95f0c350c67c30a9d040687fd4176a0d3d062e497861a860b430b418280c18b921e18b1c829e27dc30c6b04354bb86153a17bd063e8317275c31ec90f688388414e20e090b58822a269c30cc90564879041c121ed11070c22a42ed20a7097b0c5b241bc6166d0f3687c7256c30801054e87c445a0217851e1088a8413020b530fa98334c3da61753046982b4c13a61e730bb987a2c1c560b730b45821cc3f963a210f66835f41a860b431cd087a7415ba16dd1e60836e43d721fa50fba8360c187139a1854e83174167a1eb904dc829943f3136a1840085b2414ce1e6704738c40245430801054e87c445a023c2104c082d4c19a61ed30ba982b4c13a6088b0f45838ac10e61fcb0f66835f41a860b4319608380c74420c5d069e8f3043fea0aad043a4e8862d920de305098384c1c513c21840082a743e6a08b5070f8d004798217530f454ff063d920d7104b882f44116208a895e0c5a7411fa0b7d05ae4f70610d61e6b0635825ac3dd60c1b0f8d8870619920ac90f64835c412e20ba90bb4822a2658316cd058182d0a79831ecd06be85fd269830c010b4e8e90418d6086b058d825ec3c8233410b3c8ed0619fa177d05ae4cd0618021ec9052d8596c12d60d6b06f58246c19920ac90bd08262414e20ba904544e90618020c1b042d833242cf21fb90bbe821844f021e409420c2e2412720cc90fdc8246c6f030d6b0b2d49e062d3a086b05b5831ac2ed6085b0fbd859e419fa0b5c9cc0c274416120ac90b4e8306c14360c6b0b35825ec11d60b5d0b3a8388279030c010f64825c41ae20ab10f588c20613a20bd11f80c79045e0308a90f3589c0612d61f1a9d80c30043d920b910bc8829c43e0d2d01840085b242f1e084f06a78c4061302210187148334c5c030ad304394d8062d3a0c2505e285f742e8a0b5d0b6d835ac2ef53401840085b2416a617b304c082b7c1c51) (ReplayFast.packedGroup 6 0xa709a9aca7542ccd253586658f0d419392935844e83274103a2a189f1acbb8464520cce9b1ac5c0c14b2167915b4837e2646b0d931aca824aa786b0de3071589352686b32291c6a8372c2f961fcb0ba982b4c13a60933043987b4c61a92bd58f898ac2417461ee29eeac5a7416ba25b9192a825ea73ab38591ccc4a7563d920be3040a828543f1e165f1baa88b942c720a79118c8321279ab0a7d0fde8317269ab0dad0b9b493562d2609429c6acc8a47e923de8986acd95410e120d5844e83274103a26189baac37ac68aa217904b582ce472d123558b4e82c6c3e3636150635825ac10b60b7b0b3c829e414b225109b2acbc6418e126558be88b56274ab0b1b1b0a8c95618d616391fc84f15613c62c558b9182d7268ab169d0f75837ac18d6096b04bd8296c652a0b5c9bcac2f8c14f2085b063587d6c180e168516cac59543e253595846982eaa4b2b0c6b06b58301c3ff62c8890cac210c123a1eeb0f5d82f341ae13a95844e8207461293295852c859e2452b16a105b44f2562fb61fdb0635859ac10760a0710444c2561c563fe50ba9898625e2b1ee5068482b243f520a1b0b3582a6a462b25150f644f4563d9217d106e889456127e1f1f04544a456197e097f0f4f858fc5c2b20a911084d85618020b1b0f8d831ac12d6085b0f358dd62582b0a9d06018dce41685381585768ff92502b3929044e4c05614062204900ac240c16853fe5871582cac2ea616d30bd987b2c72520c9c91f2c94a4153a0ccb0f6585d4c2da60dcb05958317414fa0a030b214db9615da0903064e8af242c8532e59eac82c6a45cb177f12724f3963daa392912628350a49cb0c010b4e825fc787227390f20832b410d60a6b0f35831ac2cd6096b042d8256c10761ebb04fd837ec2d761f1b0b9d8381c2cf20a7913ec892c410b20a59066c85af41a72163d0f5e826f4141e33a5066685b342ce209710be887c7c415133a58f648b294734a2025068f886941abd39a58f648217c3d7e21a59584882a414e217d106e887be41c1a08a9059a823a411992ca5854e8378c1086091d05c68b0943e8608c3066182b0c10be0baf060f833bc415209950bd2829c412e20b250be882f3410160b3f0bd6821b42ea60c7f0bdb8352c3eda17f104964b096404a0d1f1054829c42fa208931ca2480963d920be3116285f442ce20a7106e682ba4186a20a9050a822bc14de09ef044f85fe41b0a17a504ca8360c100609430595834545e1122c5870689c14112638c49a62c5d4c3d6524c5922485eca718b3a4505c68e514115e1f1f06c28360c568a315912944ad161086091d0574827a412e21737043682f32728b0843048e8ac2441520ce304b88328c2f5a0bcc9d22c7b2417c63e851a228791c750a16c69a22c5a7c430a0a9d1c428ce144f0a0c5d0601829f42c85278586e585d4c19963cf899c2c2a743daa392904a18350c10e61f5d056985f2c18b921859a428d0127d0b1ec905f187a5c14ae3a858f89882a464f20a71050e83744115134859c428300c62093885871582cac2ea616d30bd987b2c72523cf89382c5b241bc6166d0f36825b41b3e1e3f0b8e882a442720c5105384c416680a2e050f6a888125c0b3cf9066585d4c185628f906c28881614fa0b429e02c5d4c199625289a02c2a7418ba0dcb05e585f2c2ea608d305698332c1c660df30515821cc15e6169f0f3c887e41b060b1705578e4a44a5121f984008a3e41b0a3cf90b7485d5472520a050b8085cc279f3089d064e85fb415da3479061f4a3e617c608af05c185e4c3e252f79840082a741c560d2b0ba982b4c16a60dcb06c58260418ba17610fde82dd43fe92179860087bac1bd60c6b04b5821ac14b63758993cc5a74677234790b5e829e268f30c010b4e896e467721679053c83164137a1e410466829ac2cd616ba99dcc210c18b63eb90b3587bec110525b98b4e892c416ba16791bc8825ea7d730c01042d8316c14b60c6b0b35825ac10d60d5b06f5879043da20c5915ac4a2e6153a09430b4182bb418ba3739846e8364a4e730c010b4e8f0e43c82086b06358216c2cf20a79125887af43d3e2688909cc2a7419960acb0ba98234c1b960c4b062e8280c3e193c398f6482f8c3da20c590b3c8316c67b2166b0ff2828541ab609f893ecc59e414f21e3912584cf661802085b052d831ac12d6086b058d837ac6db131d98f868f0a415953ed986e58bb6653120c9c9b6cc790441521ed105384ab661802169d05f185b0c3d86172f0b71837ec3ff60c6b06b5821ac2cb637599194879024eb31e4104ac82d7256b30805061a829c246b3097b05ae4f56618d60dfa96acc82a414e13559862282914159d3959857287d941a6d31598f6585b4c16563098972cc58e43c813659854e87ef414fa0c5d06e585d4c19960e2b184c8310c5f3138598400838c45e3209810570831c25f330a9d053e831741b961753042582bb4193a16f51accc7c74109a170c9cccc2004153a1fbd053e831741b961fcb0ba98274c12661ed30fd8821c41a82349986b08260249330e291c4cc207415da1f1c984cc240c12852099858a823e27e3316930f8e4bc66100216c90718834c478d12b198b268cc663dda1f1c918ccde443eb53d198f998274c2e562519854e8350c1686168311f4484662d920c9d0b54835226c330a8506d7498662d9217b3150cc7bb41c513219960c831c2443309450f924f0667c520b52960cc34843f6134198f568dba248331693064e4e0663d5a21e8940cc332c3d9617530b698372c165632e893f4cb62410013be987148afa65c0217ca99f4c7a0c47d30c03062e4f7a6100209610670826024bd323110f204e7a6100208e10f308260243d30b531f74c5d4c199636e98476832724dd30be90ff4822a255d317090f204cba65dc236289174c38a413e20d489674c59ac143534e986f185ab45dc228e985a18c3a619260d629074c20043d5a0d4904a482fc41512098095b4c356c2cd60c5a91b4c332c2ea60dcb19148a1a24ad30ad304d94e5a614b60a7894b4c7b2c2da6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7f040085b24153a26190f76823b414d22a43052485b041412098104cc8c2a27b8708010b6482a743f12268305bf8e90c3d2e1f57056b8275c12020dc90be48cdb462061e990b6e8266413ba0917191a87c5c15da08ed067287c5415a21e57063887c24154e0c190b22826b42fae08a3061287b6c13b60c6b0b358301c187620889d21cd60c54870801054e8378c5d5226190f7682a4c11da0b9506ca8351477fa33830f4e8377418721ea10bfa4ce0e153a0c5d161e822f42fe93583840085b243e3a0d6907148a474130216c10660836a24d0716c9044e835a466da0b7f054e8c40c1bba080c9241cb7b41c353883840085b242ee21f7105248379a5e070c011ee0825c43dd60deb0635825ac16360e1b1a81c332464920b890f204a40e1ad20c1c9881c2004153a0e2b069585d4c15a60dcb0fb9831741c320db89e01c2004153a0c5d06cc837744c5209809801c378c16160d2b04ea8dff63d260b4293fec2de42ff13bfd8400832cc3fe638bc91fec35a411393dfd84c4836c419d135fd860087b242d3a285d1fde82b24199217090684879041312367c957ec5a7418360d1b063585dac12f60c0704038ac243dc626c90fd182d725efb17b30fd985d4c11a60ccb0fa58307411393d7d8f6487bac1bd60c6b04b582c6c1c363e6904544f9f6166a16950f894d9f611520b1b0f8d8226c18d6096b0bb5837ec16f609071c3ecac2413c6172306918b6f27f7b169d060d8346c483a0c6b0bb585c8c1a46097b16decd17416b935bd84e58c6f413a61f0b04ea4c6f6199616cb0f6585d4c15a616d3061587dcc165609b906a183014170534bd860e87c72497b3c3d139c4e2f6198a0ac50b6082022417b0ccb0ba982d4a5e7b169d068482b2418360d1b138e831ac2ed617230691825ec16ba371d1a2e4c4f62d92170b0f8585b4c13a6173304e5821c4647b09690f8e488f63ec22db49e1ec8e446e392c3d8400827043f31243d846987d4a707b1f1b04b5879ac16f62a6d17eecdc7446a937dd840085d0417313bdd94488af0257bb080104dc85d042d713ddd8f848228c433a271d153682b2253bb0aa104c04c7762ea617b290eec36d413013edd966e8ab7416860aed1cf682a7255bb092b04698312c15da376c966ec355c2d920e290bd9821cc5b9a17530569838ac1b5617cb145c4ed7679aa0a9c95aec244410221e4091aec79247abb0c9d16aec8f241365355d8b248352410ca1e8894aec344418221e4090aec30042d3a0c450b3c829e43c72163913ac4c9764dd21ec8912ecd1a416d62d9d142e4d17617c6080704838af5250bb205d0b4e4c1763ca20c70902ec21ac16d6256d1344831ac2ed6095305d1837ec3ef63c5496cec5dac3ef62bc092cec26b43cfa0b4315148598a433b169d0435879ac16d60c6b04b585dac1bf60e070fbd8ac246e3a1ee312b68278c17462c54904ec3494192d3f1d9be682b225e3b1f1b04544dc767682169c938ec5a741836241d0635833f42efa2358968ec381c7b99351d8b998cf243e39391d843587902523b1ed9056c85e52423b0c010b4e8d3042cf20d81067e8ed4416b9321d8f2085c2415913c1d90f089f62583b17b70f7285ffa483b0c1b068d831ac2ed60c0704038d2225fdb3de904384dfb61ab20b0911f682b2257db0ac919f6cb3a413b523ed870d8de245bdb096b06f54d7b671da080092f6c5f341a5939ed9bb68292c6dda16d3046e85eac1b2536ed854e8212c1896175304698372c12560c5d0b418250a49db0ca50bb24e3b61a421f2104a64c3b62d920de306f282f9413a9376d840085b2413220d910f864cdb613b216d90bca4f5b64a523c6d05078d9624adb0be30435879ac18d6096b06fd8381c3e262b09155a4e9b63f463b489536c300416220a110f204f1b67c9a35cd16e68a1b4141e29cc9436c20042d920a9d06aa87d54141e38491ae4899347a220d650fd2829941c56092b069585d4c11a60ad30b398592c105608ab0fd58312c3e560bab06c58e8b412060aed0f8e8364c103a1ea30714881d413022d2d065c837643d420c5d0f6e8f3025a5b0a9d1f168308c185a0c5d1acc85dd419793e2d854e8388c13ba1f610f5c4e8b6100216c904c187fb410a61f1d0b76838a46f6a098104d1827841b6a0d751e604df3618360d1b063585dac180e08071ee6cac2415c52dcd972685eca6b9b1f730569834ac402929cd840085b24153a38491ae4899347a220e2b0495834ac2ea608d3056985ecc18960bab0fb98f53418ba3899071485bb41206207504c0837643ec209b89ea6c5b2414062499054e85bb42e2a2bb504ee8364a7c9b0dcb1726c5d4c120635709326c20042d920a9d17da8240c15da0b430f8e838ac12560d2b0595820742ea608d3056985b4c1ba617b306b9833cc13e60bf307058592c1b96082b0455829cc12e61ff3062587cac17560a0b06c585c2c1c52171506c9881d4130231f506aa8d0343d3a16830bba8f43418c60cbd05ec85f642f293d0d910685f64197a0925071282ab41c463a0d044687c343dea0c4d04d04e8362d92175105548f422441b1ea30bca82f641979340d854e8317414460bc30f6e825142d46088d1acc85c342ea2178d0626879e42fea0801059085c84120a1f250bca4c7d610020a9d04ea8298c5aea0c5d0b518288c3dba094504468d6642e1a17510bc6831343cf20d0515ba85d942fea0b210b908329256eb0c490432821243fb209a096bac2a743d3a16830bba8a9d44cea0cbd0f5185e94155a0e22933ac20042e4217f4953ac2004185a0e230bd287d143d460da9065e82c341942094c903ac2d441b6a088c97dac5f8c1bc537b5840082cc4452a0d4c95dac20041b7216b90b908b6d613c209809adac30043d920cf105788232417cd21b58f1c829e27d6b1ebd05ae4bad6148a1e450bd349ad62cf22b6904fc4aad61a4609e2995ac36ec12d60a5a9e5ac216c4b2a165a9a5ac37ac68aa096b0f1c8e5a2616b0b890664482d62d3a0be30b618ab642f5e16e30b1c87fec6f020a789e9ac82a41ba2) (ReplayFast.packedGroup 6 0x34189a9dc7f5c55fa0a969c9dc23041301293b8b64883a445d1213b866585b2c3d961753056985b4c1b960d8b05958af8278770c3d1f5a4b0ee18d61eda9a1dcd8a4487708010b64838ac2e56175304e982d4c2f6625a893edc2a741bc60b4306a1834f43fea169306c588f24193939db85708d26253b708010b64838ac2e56175304e982d4c2f661f331c6d4cb6e2e060c750b91828f259b709e30f7187af458a938db8638821c460ba0d511fe44fd6e1a1a2c8b06be8e16a4eb70b1b0f8d8226c18d6096b0bb5837ec16f60907162d4e56e3fbe3e3504f38372c71aa2d28972dc31c41b96175304994e96e1c52099306b48275244b7305b122d4f16e57d20c5c962dc5a743dca387c922dc7b946bf9385b90e5879fc4f35305b8f728897240b71e550f894fe6e152a0d0904f687ea24f37256b158d8237c6e360b4304f089bcc54961f53066987b4c11a60ad304e987d2c10e61fcb0b4f8aa6e1bc63929128c85f8c2d262fcb18014926e18021ec9043582c6c3d361e411efe822a26e370e2b138dc5d4c16a62a4a958dc20042d921ec9054e8378c72d62a6b0f9a822d41c3e0b0104ce826b479821fdf0f458262c1b16178b0f7285d4c11a60ad304e985ecc1c16174b04b987fcc166616cb0695823cc72520b4306a1836e413720c830fcc833642fc60c930f4985a4c60061f1d0f4a835a4180a179505128e32c1c520caf05628ac64195208450f78821c43cce0c1905648306c18d60b1b0fad822a42d62168492b5c598474d5396b840082a74132e1f9711b48d1ac6955366b975185eca4cd70c0305a14e9ae11be2a6b840082a7446d234ab1ea98d1ae55563eab0ba982d4c2e960dcb13d5834ac15a637ca93d5c2a741bc60b4306a1894642d260a83059e87c7413721f7305698e32c60053eab854e85dcc1c5609b9059e8350a55570a9d1c948f3942f660b3d12294d2ae1bc617e304098b4ac16860e2b069585d4c15a60b5306e587dcc1b160db91e01826e25a570a9d06f18300c3d261693062e8372c179617cb0fe585d4c11a60ad304e9831cc2ee60d0b0485821cc3da60db904dc8e4a47f97358304ea4bf2e71961f1c9be5c7dcc1b162bb504dc8cf2e117a0dd91d258f3025b970a9504544d72e3d9216b10b2a822a4152a0b3490e5c378c3fc6394a9765c5b241bc6169304c982d0c165630950b6985c2c3d9623fd04ea4e32e520616c89465ce4a4612a17b30fd9821cc16861753046982b4c2d260ccb0fa585f2c2e3a2519060e4e52e1bc62d8b13858c92c1026230a9725c20343fea1ea11d25c270413012a4b911e8200264970de3064e82274102616c906f189e2c2ea6169304c98986416860d691f8449e2e6be60de29dc5c5b241bc60c9d044e887cc4c312d8b840082a741bc61f35045a8387c1bea1e8b06c585d4c15a617b30b65834ac72523c8b920c82d0a59170cad0fd6835f411be16c906f18ac2c2cda1e6d0b8e89c2e46d209e113794ac2e4016169f1185c2a7472523ce50bd9821cc2ea60ad30bb98222c3d160e2b066985f2c576a0b430b6e83174167a0d3d15ee821d41be9380b8ba9838ac195628e89005c5b241bc63d5311f98278446d20c9d14f98227247e726f3064e897cc113935f3871588aca4be716c906f18a7ce3efe3ab310f9c35a4152630031b79cef241ac526f384008332c46d21753133948bce3e2a0ce506ac82f1269e70c010b4e87bac13d60c6b0b35821ac3cb6097b06ad8790416f20b5d0fe885d642e062b289ab9cd6a41c5125738bd9821cc2ea60ad30715832ac2f9634e89b39c26b43efd26738fb08db2274e72fb3063585e6c3cb61f5b0f9c87abc2d3a0be31dd187a14108a1ffd06bc4bece3ed61eeb060d8326c12b6083b0f9d87aec2f76167b057d837ec7d662ab298d9c332c7b2623689f59c7abc108a0a2e9b59c5f8c170526b38fc982e0a756732b306f14aace69661eae9959cc2544567169305a14f2ce1b9a17d10f384d2ce18021ec90b4e82f8c123a38630b35829ac2e360b3b06bd8281c3c82325d04a08af8c15ea285305ae8ac247726175d059a820b4155a2993070a85a543e2a0a950bac87c4c11520bed0bc9821a44fa60b7f1de98293c10ae24d293e9c244477a13bd3840087f442cea170304c683634121a0dcd1d6987a04142e0aa716a982f8446d20de91b744eb4e49a6094e9569c7a2c1b1617530569898642d960c9c9269c20041afa2d531ea98954c17c21f610f338da8413021ee906768bb6416a53d5384098378a5aa70a650fd2821ba4aa70801054e8e94c4ca6088106ce8f0846b7a35a89329c8da46dd13a538f74837a4725236a1063385ecc3db224538ba985dcc137128538b4e82f8c108616c30f61859744f2709fd0b714ee4e2d3a0b5d15848cc4c16693d938ba982d4c7bd1359386008332417821f4894c9c2cbc122e1fcf05e787b3c105e1e8f1a6487e94155a0d7d1389826e42ee61f73047985d4c15a609d306e5834ac2f162be09389c598417c222110bd34cc4e5c260b2f04e78245c185e1ecf0f4785c243f4a0ac90b308fb8a5c27091d0b4a82a5458c60c9f063f8795c17de0a3f045f8793c17da1fa50b3a87f442e060d8d1f718373417c2176695f1c30042d3a0be306fe87ff41a7e0d2f1b9487f44159217c105fc4fb8e2d3a0b5d158485d74166a34e30fe7830bc2cea170918314d38e3d920be3048e85a54152a1f13045485e4c10d22c630baf82fbc147e08bf0f2782fb469921fd10b81859d446d20d7d06c6826e41b9a17730bb385d4c1bd2174b130c8d2f258c717090f3a8c18a48c70c6b04ad4e18e3f3608db19d14c18e2d3a0bbb06bd87f3416ba17230f964ee8e2f361f5b19d1c7ce42d0923a38600889746bfa2bc104bd87dec18d6176b060d82dac64392ea38ba985dca6d47169306f149a8e12922d5d044e4aa8e10020a9d0715824ac1a560b2b0b9585d4c11a60ad30b698274c16a617b306b982fcc1c160dcb0619832cc14e6097304d987dcc1b161ecb0f99836e413722f61070c82a645f6a0bc71ee18e20c6b06))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d2f8f6482c6c3d360ce904544a4be3d920b1b0bed822a410aa0da49b17c216c2cb60c6b06b58301c3ff62b0906714b0be2d92302f064e8bf3c13520c709817c20046b9e1f01183b4bf3e126617330ba985b4c3d962619064e48f3e153a09430f1e82d0a6b9f0ccb0f6585d4c2da60b530b998e7a45c9d2ecf8f76832726d9f2463040249b3e559e26190f8e4ab3e1bc61f93060e48b3e16a61f53066987b4c2ea608d305698274c1c561f4b043987f2c55360b429da7c200418e2294f05288228413012d4f8b8a836a26a9f09cd0fb34953e774e0d7d18a74a53e139a087098a7c945c57ae09cd16274b93e2d92087106388c1ec13523d5c9927c31a41462393b0b244b13e100216c9053e87ef41b5a278f064082a0413220d27160b49e3e100216c905bf8ac3c631e16810f4085dc43ee2164916838ed72631f330f040085b24153a1f35045a821741c3e0b01044082fd43d160d8b0ba982b4c166616cb0438831c4113a0c9d04b4826a468012b0f84878a39a661f35b71fbb897dc19960acb0b6587b2c2ea608d3056985b4c16a60a8b06e5832cc13660d8b0b99821c418e233f71407833dc76b9280f840085b241c522097063489a8c2c92166504608282267ef08010b6482f2462ee1f01183d497de100216c9044e832744dee0bc918bb87c044ecd26f786f18204c2d920e2904b4821c412660d33059985d4c11a60ad305598a1da7eef17b30fd985d4c11a609330665838ac3e960871044e832746d4609430b268eeea62ef16c904e48c1dc113a0c9d04d4831c412660d33059985d4c11a60ad3055985ecc50ef0a8b17eb4c1de2d920ccb0b6587b2c2ea60ad30b6982acc13661733063882aa46ab935b7840085b24153a3e37070c8346419ee0d010f808d06419960acb0b6587b2c2ea608d3056985b4c156617b30545830cc3de609b306c585ccc10e20c71169b8272413e2355c969bc5b241c520d310fba82fd4136a350705684f8de2d920de313b387f2418263b5d1ccc8372c1796175304698332c3e96089d060e859344a693fd7849882e0a5faf0cb30645826cc1b16369695ebc2dfc178e0a0f16eb4f75e2dca219c96ebc7b343cfa0a7d0fde836b451ce24d70ff387a5c15ae0a171f8382a9c2fae0ba50b328849c4a8e1f16926bcc15c72ae09e50b7b8387c173e0a67052f8ed74424e16e506e58951c2ea60c6f06858599461d93957840082a7450ae1f35045a837dc1a3e0ddf0f3387f7c17ea21270b728362c433a0ad3169d85d7a50af2f971dae4c15e2f1e084f18938be5e1b960bcb0be58961c2ea608d30569822cc3d66088b0f458332c2d66168b04398327411da3697840085b24412e09c90b7685aa442321649043287a24140216a1043a82fd2412f08010b64838a42cd2081d04a4859242cca0a09050087b043eea0bf4928bc253c16fe36171f0b4c45e3e6e1f110f334f85e3d6e2e178f8887d9a6c2f08010b6482734682e0c81054082644582f2e5b1dae4d05e7fce0b3704db820dc3e6e0de71fb34ff9e15ca0d5705078cf9a4fcf16c9055487aa42d8933e794738bd9c13ca16f7070f82e7c54da1e7d1dae879ac14be0dcb04b58951c4d1217530703831bc1a162b09187685e9474da1eee9473c2b7c5ec237c91dae4fd9e3f7a276697b3c7ef411be27678b648378c73323b5d06e582f2c2f961fcb0ba98234c15a609d304998332c1c561f4b0515821cc3da60c711cea8c19c12d209310f8e8da8c6d6609429833c5b2440cf0de30714826a43e3a17e3060e4ee9e2dd21ee904f4837a41afa2b2718d38969e2f6e1f4f0f8885b9a634f16c9155385e3c1a9e1787050b8efa4624d2aa796538929c1bce1f1105534b29e150e1f110b834929e7a4e17cb0569821cc4e4e1f1104738299c72512727859b826dc72512b27863b820dc3e2209a69e93c200476ba0b01044087cdc56c21e669893c213c76b9212794ae830027c4f09b11e594b89e3e2a08590be24989e135a3a27976583272544f0949108c859a41c513c278be882012584f0bb306b18274c1355382795ae83002504f3ec70b4e4c09e136216709013c7b9415ca0cce97e3c5a741a6a1e35192e82c6c3e360c6b04b58216c1bf60b7b0b3c829e43dc63c3b04f14fb1e498e0d35192e82c6c3e36089b0635825ac2ed60dfb05bd8f61a498f314715848be1c448e169d060d837ec488e09e30f8d8226c3e460b2304b585dac16f62dbc92a3c79ac6e922f8694a3c2dac3c81314786038381c120e0c6b04b585dac18361e6b044d8911a448f0c6b058d825ec5b0e2447860087b2419920ac90584824244bd12f878b4e821ac16d60c6b0bb5837ec3ef63d879b9d8278a5b0f0d1b0bb58fcea4b0f0dcb0be585d4c15a60ccb04398a0525d0f16d7044b87f5c6b6a0c1b068d831ac2ed6097b1f9d4d21e2eca09d49243c2004153a0e19068c834047ea13f07840085b24153a16810f4085dc43ee20c5d0f248b41e698a0dca9a83c340c413125079f03825c41ae216b106588fb227c0f1eeb06f5831ac12d6086b04bd8296c42b922079f748372a780f0c2306c94b01e10023de91cd087ae4500f0cc106384c01e5862371c9003c20045fda3de9199d8c6ca4ff721b51eea4efee17c6085b052d831ac12d60c07051d8ac247cf939fb854e8378c16860d430b498300c19260c9d062e85b2c127a0ad310bd4f3ee1206381505a14d3ee2d920a9d06f1834ac16563fe5184a82b4c2da60a930b5587b2c2cc6089d06d1825a43d061f3d05824e5ee1bc6297b8665838ac7915217b8b558598a7cf720a906b84b9ee70f6367b8476832747fca0ccb0b658350c2ea60ad306e58362c67c1387b8f5b87eb4177d307b840085b2414a20aa904c0822842c913bbb8b648378c3f260969060e4f6ee45660de296ddc2a7415ba0cdd05164e6ee100216c906f185a4c3dda0b430495834ac612a08d30569859a4196609b306c585924101a1ec105044c2ee101a0add05a14fcee2d3a241d1b9dc2c8c3e462dbc9d9dc79942f4a353a999dc7ae43f4a0ca1061c4b4ee2d96) (ReplayFast.packedGroup 6 0xc6b058d85f6c1152085506c48269296c360a1066f82efc2f8e17ef06bf82dbcdac3169d04219a7043e1225df0fd19e484acc20c6b060d87b6c15f60dfb28a087d24146a16a504f19b884104956618f6485a741636097b045482d741b121f49050d8abf42cd61fdd0fdd8c18ad8c362c12a309d6842fdd5461860087b2418820a41067882bc42de20b290b6b82f5c170217810feb8225c12ae0be7068b87c5411461fc50f6d8276c18d6166b0b758286c17f635b50fa4890fc18321690bad0d5a843d3e0c010f6485a74cd420cb50463820fc2cde1f5f045b8228c3e1266410bdd8ed7c3f7556a1a2c0830dacd431eb70b4e82f8ca14216c30f618270c3e4e165d04ae87ffc15de0a7f0b978c0fc3e2a1f090fe29d70413b60c6b0b358286c9d8150a1bf90982863efe5e4105df5fc862f8e4e210fbf87e8c16de0bbf0f84835fc3d92169d1c5f9e484145e1f1528a0831ac1636097b045482d741b120b590fa48cfb4184979218b4e8210c186a325d058d89d6c18d61edb057d83094dc43083d04fe53886f84216cf0477835bc2dde37cd181f93b04dc820c6b2520837ec126a0ae2be10c30043d92169d2ce0829743cba0bff043f834bc607e1f090f8a9d70418d6086b058d93b0411520a1b042a836242cd6292f04ed83364184a0a9906ac87ae43c821f730fd082b4c5a5e16cb0bf68cc62eb830843060d82bec1bf6454113c9567063efe69c19c5f8c0fc6f9a4ec10635837ec15c60935202082efa9d830c010f64821ac163617db1f0f822a410aa0d8906d28d64ce28162c1860087b242d3a0be306b682db4144e0cd70b878277c11fe1eff06ff836dc3ede081f0fdf824bc11461f150f8485cb42f761fbb063d831ac2cd6176b043585f6c12f60bfb05ed8309416b20d5905ae879043f460b890b9c8e3fa8a831ec90fa482b241b122f011a345c50617421e40a8a0c306c3db61f490b5287f12bc8308a305b75b90644b63bdd182d8c2d447456641860085a742d6a166f0f8487cb294831ec91be68c0fc80820dfb0bfd831ac12d60b1b066d85f6c180e0a3b04548ac2410aa0d89059a826943e2a0b44a020c7b242dc60ae31c3785f54146a2b0904548f2541c0e0d8904b587d24134a0adb0f8482d128703095b06ad831ac2cd60b1b04f58dcbaab030cd106d45960649e23e26a2c0cab7c2d1d798191b48378c81020ad3066987dcc2f960db904dc9f20416860e2b049582cac2ea608d30b6985ecc1c160a730b8587bb42fc617151fe55f20610020a9d06f185b7418ba0b3d06ec8350c1302092b066085b0411a60a730b498b53a810308cb06958350c168657010ba99ec02ae030de31f5585f8c5a557b0186e5894644d9d6b018b648a53c6d46323ca980c2004153a4d01070c8246461fe1eb8a680c378c9c0261010409978028a0308311fcd5e4062f6608730ba982b4c1c5617cb1a5f584065ec209ff06b288da2bc03343f06b287dfa9c032fdf2d0082e943dca2a3f1ea98d0fab4030b5732009f004547e3d531a1f825945cf57c018fc487eb4e802169f173d5d0065ec2213b0bdf59006f00209df30005e006180248010b20980029003177f1bff82c7cc003097f0bbf8383c3d3e27fe9bffc337c4fff2d3f137f8bd84199616cb0f6585d4c15a616d306e587dcc1b160b2b06a182034537e1ff4937fc5a7c687e0a650fd289dfc2f8e0d7f1a7fc2dbc49ff38bf0bf74e3fe15c617d506d24c3fe1bc61f73056985b2c1a563c8a93bfc5b24757e0e2b06958ff942ea60ad30bb685ecc1b160e290434823b4101a1eb50be382dbc177e0c010f648228c3e1208ad0bdd87eec10f60c6b0b35825ac10d60b1b0b758286c2d36325d045482b243e9227c906e08e09c1b42169094dfc2004153a2111069e87a8418ba0ddd0f5c4eafe1bc60b431a5f8372c2ea60ccb120c4d2fe4c7e3dbb064e4e2fe467e346914138af0412f60b7b0635825ac18361f1b199fcc9747c3d233f85b58b6744a8d2d3f951f8f0fc166e096518768342c16161753056982d4c68bd263f854e8f57c6bbd2a3f84db8bd8412ca23689e1fc7adc12ca343f91b48e89a487f097b06038af046911303f869a8c97465ca0ae297efc2a745d9e0ccb0f658f57c2ea616d306e582cac6bbf27db062e4977e44ba282715e0825ec16f60c6b04b58306c3e36325d05644ab7e18021ec90b4e85c6419320b870f7b8303c11ee1777045187c24104a1edb04ed8ed7e18d6166b058d8286c6cbd3d5f854e85b2c3d960ad30b698362c165630ba90afc7a5412aa2aa31edd4d97e64ba08a906c487d2254bf1f7306c5836e413722e4b04004d17e100209b30fb98352412920db904dc85b0453b9379f8b6487acc19962e6895cfc799471a1339f860d8d0c4433d3d9f8b6482d4c19a6175305698332c10e6357290cfc5a741836091b068d8907418d60d6b0bb58301c2cb608071584859e414f23c3b0f714c27e180231890b4e4fc7e2d92080b060585d4c11a60ccb0fd98d5ca463f0969044e4f47e10021f210fba4d47e10021f41043a4e47e11520cc905648262455d13e1f9a81830025c3f39db04004d87e10b60a5b0635825ac16360deb170a4f07e3d920be30435879ac16d60c6b04b585dac10760dfb0f8d8381c3ef608a910548ac246e3a08550671897be166a17a3064a87c4a63df0ccb0b6585d4c15a60b530bd9826cc52752aef94448200265df080104a4820342d4221dc9a77c7c6c12d61e6b05bd8849c5fb920ef8b4e88674424e326f1b8e8c5bc79021eeb06f5831ac12d60c07052d85fec56122a6e98b7c5a741a6a20a9058d831ac10b60dfb1537cb36c14f1326f84bd82dec78df0c6b04b587bac3e362e149c37c5a7417c60843058d85c6c3e36089b0635859ac12d6176b057d837ec3fb60adb04838ac2415c608a30bee8348c168a09fd0f8982af418aa1ea49957c35c47f8209d10f204b2be7ada0cbe9a57c2e9c2dca09e69c57c30042d3a2dc9053c8296418b23e889b97c82a47965272f853c834e4127227589997c36b41bc22c2e9e97c362c1019)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801054e87cd4116a0df4ace4db124174a0ad506aa8259416ca166504329eb24193a089d1a0c8237c141e79091cdd5eb26153a0ccb0b6587b2c2ea60ad30b69827cc1b160b2b06a18250c177a1f5d324482004153a7909050c824641a320d87040b82bdc13ee0d0f0f878223c173a0c77054787ddc16ee0e0504bb87e5414720c453a4490524424e086b0f35831ac12d6085b041d87c6c1c0e087910548ac24166a089506e28f07a82930be32bb8923c410b60a5b1054831ac12d617db0603828ec561225ef3a785c926100216c917278a53c18e2324f07145b126cbe24388a624c2004153a0e19048c831dc2f0a0ab8ac24cd2d42ce168498fbd8c9bc2ed60b6b109358126971225870bc292e2446d20dcb0be585d4c15a61eb304399cec2b7130dcd10775ae265dc20962a5c4c22e42f0a322931d858e262d261642a1c4c2004f91217b3043985d4c15a608b30f5985fcc3d160ccb06698352412926489064e88464cd127909040687fd43d8216a104c059a2610020a9d070c82c641a020de31a0c8282413260a9306625f226f812648905079a222991317852af85d226134e1f8519875922610020a9d0f9a822d417e96889854e8378cf212080d0ffa8590c15ba241904008332c159616cb18f785d4c11a60ad305a98322c13660d49197787b0410e97d099eeb8849aba130a9d3c84820343fea6909069e82934cc117909853e87ef450ad6909854e8378c101a1ff5069e998243f260b83061585d4c3d660ccb39d85982610020a9d044e8961c4d460ccb062e85a842ea61fb51b645f0261b160b8b056985b4c2d960db320f859026181a0a0d129487e347a5216caa404c30047c0e23551e0e8216c18b60a5b0635859ac12d6086b047582a6c1b765df10f20832c42c720a711e9a89cc42df23a90aef8c31644fa56df18ba98de7a9be32a4b3af8c7b34abe30d7d29d8597c61c560d2b059585d4c15a616d30bd9826cc3d9641f1b9d882272fde32aef39d857bc61afa2a4b152f53bc614f2309f0b3c55bc610d63c6f0f3551bc65bda2210bd78c26c47a695af18f758dd5495e30c6b04bd8dc72a5e30d41056858bc63cfa1fdea178c24f418b97cf1987698ec44e360d0aa678c37b4172574f185f18d8bc16461f13062a82cd4138a1ea4a478c30042d3a0b1b0f8d831ac12d6085b0f3582dec4e5e1678abb8c5a742cf20a791334879641a723f30a5b8c300410b21fb9049c87904161222f3055285d229ae36c710f3f8d9ecdce165719cfd8bb2c7fc979719a5f834ac16563fe5056985b4c1b161ecb0ffa9dec477156e719cbd9e4042ea60dcb1a5f834ac16563fe5056985b4c13661ecb044e87adcf8e373b10b328e6ead8e31f890f3f8e5ec5cf6175306e5822ac697e0d2b05958ff9415a616d306c587b2c3fea1f7f13139dec61bc617e30b4982a4c153a259d063285cf41b4573b1951385b22a76308b931d8d4c04195a169f0507879fc9b637c1104bf8383cb5220ba50faa8359412ca0a650fd2984c43d6e1e9f0fbf85fbc2f8e653105ab8337c16de54b10ff48c97416360c6b057d837ec99620d7f055682efc11466d60a658c5a7412ba2852aa58c5dfc1afe0aad05df87c2411466d61044a9f4c49e620ac91c1387d9c53b62014a798c5a7410860a1b048d8df3455fa166b06b587e8c3f7616fb183187f7413f97d318435879ac18d6096b06fd945045a39653185ab924c42cde0aef04778d3fa92630cdf0bbf835fc49fd6131ac188d0ec3d6e1e9f0be382d5c3ece0c190fbf8337c16de177f0b1f85fbc155a0d7f05df87c2411466d6105e88225413da2f1513e48e09c7dc20c9aac18c5b241bc673d1071485ecc3f6608730ba98234c15a60ccb071587d2c2f960d4305a189464559e3f18a5e8ccfa4153973d184349c9443d3e0b570f5b9f3442f8e0cdf0bbf828bc3efe0aad0fb3830641afe0b6f05f199b44628e08930f8982efc2fde1f09045185e8c7e3966d18b1f82444102238270be899c4410d60c6b064d8fe6c177d7cd1b32893344c6a20b42a668c378cf1a217330b6987b2c7e3178d1840082a74529e0c710518824c46d461f1d066585b2c3d961753056985b4c16a60d730fb982cac13020d4306608e6a4400d6351840082a741c56092b069585cac2ea608d305698274c15160c330fb98362c3e66294f0638828c415a20ac1066085fd43d7208bd0fba599461a62294f0499893447a316a518b41835d43c9972518b648347412d2081d2a288a53c3d6e4b91055695182a8a30a9d0499834cc16661f330ba98234c15a609d306e5825cc17561f7306c585cac1a862c15062e82cf41a7a1eb9161e85fd2972317c70f4f8337c3ece0a2f0b2283064197e4191048882044704e671104358374418d60c9b0b1f8fe6c155a0bbea0c8c58fcfd230dcd3d88888447b820deb1ebe825ac10de0e1b1f0f56a46100216c9054e88da4cc220e29244887c741ad2300305698334c3ee60d8b0be5836e4137233cb1e01522461bc6169304c98857c7e120b42bf88c31ac3dd61e70b788c5a7417c60bfd0ffe8d862ce230c011f8087b22f6230b1b2988831ac3da21eeb06b854c4618020b1b0f8d831ac12d61eeb0f35825c415621e40b288c329c175a1686bc88d24442d6e0bad0b3f524462d5a1ead043b544463d921eeb04f5831ac2cd60b1b06ad89b4411515611853a83882cc2317b30ba9838acae020b42b508c59141ba209f8b908c30d464ba0bc5161d82c6af82316c904e4832a4f3020ba506b28259414ca1fa5055687b2417c66c611a1d9f7841ada0b6d05138335c2e1e09df06ff836dc3ede1fbf06738228c3e120c190b9685eeca5c21fbabef0db784182e56a0b6f0c2d5ca3c259e126708597c14de71e1054f567862d6e0877049b9c786114641e0a8f0c2c7c99c208b6a0f0c7b2417c66ce10ff2830541a8e173705378599c3e120c190fe287b6c13b652e18635859ac10d60a1b1c1382b22d9c31eb72670c7b242d3a0be30fbf92d841aba16c30f618270c3e4e165d04ae82bbc143e0a7f181f87c24eb82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec3046787b9c2e7e172f0fff829fc607e2eb52802826fc900b63a936948f22aa00b1ec91108837343dd609eb06f59ec4418d6166b04b582a6c1c3617fb22808332415920ae3045485c242faa1f69124d5b7e6a9f27af92cfc5d7e63cca6328aafcc2e943dca0ae531948333ab3f316c906f185a4c1686092b059585cac612a08d30b698274c18661ecb0f9988c7cb8f17af98b6482724e5f16af9871587f2c4a3172f9930c94be62ea6397ab17cc216c2cb60c6b06b5821ac1636091b199f553e6193a3fe5066582b2c2d961ecb04e598ea416860d430ba98234c15a616d304e982d4c146617b305f98202c1c160dcb0615830cc19660a7304b987fcc3ee60a0b0b9987c2c97a257b91cfd820042d920a9d06f185f8c18060c930f4982e0c167a093d16039b1e41c525c790518879a418d2098104ea9fee42f4a0d450b6285d04500d5c79a6dc82002d8f308010b64827241b520a5104c082e64bf72607904ea87b1444321794b03cc35549f727fb984a2893b2bf73080105908ed3a9f7327e70bd283512af7308010b6492ee41302080905548c86297730801050082304ab721fb0a1dcc20b415ea69b8aedcc23b4a9316db984768ff929b731fb12978821c2ab73080104c087cc4168208c106385a6e68fb26fd93e9c9a2e4ed725ab905228bad42c6e0de13dcc5dae6174a16e53c8898ca4afb20876ad5cddf6495716ab985b298ca295731fb70b1b82ab4bed27b991b748598419961ecb309c85d4c2da608773c5cc372c165639fab45cc27a41bd216d51c948f3943f6e1637175a85ecc10e61753056987a2c1c560cab0be59a364168634e90481821dc2dca6138be9cd64e413d216d51c94828dc10e60aad05698334cbde1593985569ee6497520a3710f48abbac2735af1271c82ba4a7926c39221c538e6b87209e906f48e4a4196e1ea70bd9821cc44221753056982adc1c5617cb128c570e6c8726c3985569ee646dd25439905e8b87ac8737839221cddf643d4d783985569ee646dd20ccb31d485d4c16a62aef055b88844196d6fd985db827a4efb30dad2becc87a455de7b98a3ecc7e24cf320ae906f485d542daa39291e7285ecc3f660873064185d4c11a60ad305e987a2c1a960e2b065582dcc18160a2b06698252c2f960b431a748946497a20803382c87b94120659a9175a9a364f9b26cd9057393fa41a5d7cd98f739b7a42e5d6cd9b86c82b3c105e1fcf0bd38884464de371d1f035a3662cc20aad19f05c36610020a9d05568cf84bde209032cd49d464707a1fa7342c83324191275591b8e8f07410b63cb5063582a8c10d63e1f06339b464114975598400825ec1af60b7b0fbd831ac2cd6096b0bb58216c1076081b046d82c1c1c0e0b6b1e0e8ac247c3e0cfd0633989642f1209210ff087d04be5162598f6482f8c14aa17690fb482cd42d0a1695066c87c4c114a0aa30f295a16618364af119cf5c16613ce1f2f05568cf84bde216450b308333c15ca09033a8c59e66d73216613dccc2ab4427636e8b5ccda2641a5e172f35d482ab4bed20ae50fe78dba419961ecb31d4884ec2ea616d3041782d4c1b960b2b170f82d0c1a862eb50bd38e7ec97a20c1913a88c9bcade21f2f05679aa666e3a215ca54cd4ea41685729985f1827e4100a0b3505bc87c0c5b296c998f6585b4c16562014aa4cc32747fca0ccb0ba98372c73f56899855692ea4bed236e9066587b2cc752213b0ba985b4c16a60dcb05958b87c16860d4304018320c97a239fb347482b945d6a75190fb35b4662e420b3d041c5d46618021ec90b4e830644ea24fe937f487ffc3e7e0dbf0fd7920242fa20dcd2b789ec44442209b10f75827ac1bd60c6b0b35825ac12760abb0ff5878ec11760e1b066482b24488e7019139894444157a08610fb4833d43e9970198f648316414b20975044485ea41b196fe9b6f496ba29fd3169d05f187ff41a7e16bf06d785f44442209b10f7590e0418d617f90fad83754de216de98b4e82f8c2d861ec30b9f85ebc137e20b50be8826c47c4e43810f75837ac18d6096b0fad85fec15c617d5051a85a142f720804ad74ce0f4b5e254e9061f82abc783a09b10bbe833f4497a211d0b1c8e3c2a9d32211132a85abc19623c3d1e0e5a3a6aed208cf05d38333c183216450f7293da2bed31f6d1ff2880529ed30a4f0be899da2aed34ba90ba759da61802169d25d482ab46dd20ccb056585b2c3d9663a90ba98234c15a616d30b278372c12e61ff306c582cac1b9a22112b789ec4416860d430f75827ac1bd60803064192f4418d6166b04b58263c3eb60c0705cd8356c1c3617fb04d88ac2419920ac91f0f8911c171e0d8f0bd29fea413c666a9070a8201418420c3d0fac5fea62d3a7ba90402944441baa09890b4282af474e57ba986009d6a42d396ba98f4792ea6155a21e926f854ea697a20d42b1d4c332c3d9617530b698372c16562518bad4c20f418421f58b2d4c59849912094ebcd4c2ef44a9d59a98b6a8e4a42f6608730ba982b4c2ee60e2b066985f2cad514ea9859e82292ed5330e906f155aa6c152094eb354c2a743d1e17d10b228c49c1ae20d4305a182ab43dd60deb19f0831ac12d60c07070d85fec56120ac904f187bc41b861ec50b6e8df72c153322905a18a92cf6515f298b4e8378c2fc608ed064982e0c592225ecbd94c2a741b722aab16d452ca63dce0ae7122d8279ac653657117658fb62fa5320a911788c5bada530b2b19e48ea52ea530b5306e58c8a48251452984b2981245d9627e91fa48c8a2e2530dad3014544a6d092371cb094c253c825327e931d85f8a655de7c70af14c34842e616e2986f1998a42f6656298ba98a5eacc530de33a14832742d260b430715834ac2e56175305698274c16a609b30f99940a2e8530ccb0b6587b2c2ea60ad30b6982d4c136617332814ce7a4e4916029bc848ed747e922aeeafe4c5b241bc61eed1d2d5df26784e095b06ad831ac2cd6086b04bd8316c424e38aea9e4cd3bc415163c99e7887ee287930de305a985d4c19960e2b31c483272ab93) (ReplayFast.packedGroup 6 0xcb7325a996d42cc24d71215a9ee6472f6175306e5822ac846965b58b4e91ad4c65275f9250283194174a0937055b834dc10b242b50f539a1246c3e0b5d069c87ee28d6b08770b7296bc4e56a4ab5b694899aae56b0ab735ea87a9c856b6c3936fc5f2d6940a44b51cbd85d4c16a66129325adc114146d44b5be9a85e7c18be1737355c8597c2dca6e290b338d3bcee6a1661279ad5cd4757d7735ad788a452ae6b08010715834ac5ef217530569828043dc20dcb06c588444b3917d35854e9fb54193a089d0bb6823b4f6aa4bd51edd838ac1a561753056982d4c2f660cf306e5822ac5d9609b30f3c83174174a0d5504bf928d4d6aa1eb6a51add0d42cc24d713f14908d63f6e1ea70b5b9f424f2e20876ba1ad3f54d57275f90632832dc3d4e0ab7049b834dc6c3e08590fdc83364147220910f1b53f563ece7e290fdb832dc10ee0ab72dead6bc4d7ab53c9110852f562d3a0be306fe85ff42e260bb7069f85afcd6aa0ae70be8837343d1a1f3b045d831ac2cd6086b058d827ac424e3e7abf6ac2a741bc60ccb0b6587b2cc7521753056985b4c16a60dcb06c582cac18ba0b4306a18e7ec1a7a1e830b4999d541afe58d5346a836daf1ab5af10b385635691aa68d5957787fd291ab1fb7065b821dc3d4e0ab70f1b85b94a7923e272d78859843fe96755b7149b0e4a9f17b5586f19b4a445656b558b64967e41392332ea9aac7e24141e4355ae929b1c42cc275553822957e2eaab71a504169b6e416860d4304018320cbb726c39060085a7415ea70451b748332c159663a90ba98234c2f660dcb0619829cc97a243a5342a92e54196a0ab504af85f3c12ce0c4f05af837342fa20a45060c9b892d0ab0c010b4e85c6411320b870f7b85c3c2fee1e7706d3829dc3fee0d770be88291413624381159452e5618021ec930ca82e44124e1f2705638311c194e1ec70f838591c3f0e0dcd0522830641ae21eeb25788d2d2c32b52950697824bc1b9e172f0fe787a3c3e5e082f0bd382b3c1b9a2eb53d02944a44a0d529584a7830042d3a0be3048e82914a22a7a150b618270c1a260b13048987b9c2e7e09bf0bd795bc4183217d106e68884413621eeb04f5837ac18d6166b04b582aec3cf61feb04ed878ec11760e1b171382bbc922a5111070e83164e0321f4d0f20831842e9149158b64821a485c95115848e8597c1bfe1f3f04f3836fc1832221106f5825ac14f60c6cbd0ad0854c82a179f0f8f8599c113e741504575085611fe093f055f8339c135e7415ad78830647c4d6415a1f296bc4707a7a052ef28359c187e0aaf3d7892024462a371d0bb18238c14aa097b06bd82dec18d6166b04b5820ec160e0e0728b282cd287cb0ae7060c93fa2bbcb16c90f6496bc4707a7a052fd282d9c3f4e5665043391d9418d6086b0575825ec180e371d15848857418b60a5b0b35825ac15360d5b051d993941152086905d890b9614aa0e292a32833b4122a1ff104a095602c9cb0c01041882a547b920805059a85c14110a0a59062c8de547baa1e4106f6823d414c20b490fd451d963d920be3042d820ec1a0e3c1d1b8e85d8c3ec608e306bd82dec2cd6096b05838381ca2ca0b35052a8595411524cf10f89545963d920be306ea82a542d2a08a90f89828743ca556658f6487c5410b268650402820c43fa208a905d882954a8ca0c6b042d820ec2cf208e3059a551961802086b0fad879042c721684b432c256c1ab60c6b0b35825ec18b6371d0b3c57e963d9217d1132a888442d5e0cb1240485ac46e3a177d0454825ec49620a951b6750e9618021ec9067882bc418ae0d170b538595c2e2e0c190b228f89c49061748b8d2c5f1c145e0e0f066f82d5ce08a094f04bf87a7c2efe0a4536fc835fcfe4a40a50fd687dfae54b169d0f8a821643e1277c904028256c1ab60b5b0635859ac12d6086b050d8316c1bb61fb925b882af46c0140a59c3d859fafe4b63293afc83194940a163f0fb385fbc16de0cbf060c821644422361f0fdc834e4147209391a795749616ae17c72092534963e0e0c191d80554963dd60deb0bf5831ac12d6176b04bd8301c2ff6371d162d504963d3e097f066f92892dc4b0d7104f5859ac1176168d05468200c2eda3fe505a1528961c1e43b936fc9fe14b84a2e1732d4570961802169d242282b945d6a7c4529e2830bc1ade087f051f85d9c10b20c1913a88b7243f720abd108e8e6042cfe632906329281417de08bf142095bc43c8153c5a96282b9c2f4e0d670433964143e2a08590f848279cc6520c65063398be43f720a39049c9bb14159208c905529c842dd8b0c01060d8286c18d6166b04358796c1ab61e4105bc87f4413f152c5860c89d44898a1fcf0b6787c2415924a05070d91bc4105d44c5860090d141a7e1e6f2c8287c243e2a08590f9f82b243f72632906328306c14360def0635859ac50820a3904358796c1ab60b79124450d162fa271450f84823bcb20a16ef31948319410de4a0504b783734808a7e90b8a2c30043d920ac9060d8286c1c360c6b0b35825ac10d60b1b047582a6c1bd645010538822a411621e41062c95842f88b169d05f185b0c13861ee70b97829fc15de0c190f848afb45c4d484584a79c1161bc64df12b1482d4a808b1eb117815fe16ebf24a0535c297614174a1ee52afc859fc3e5e3f5b0f9f5ae16cb521f11153682b9c3dce17671eeb8279abb0b7585053289c2c649575858b4e82f8ce40a6285175a942141bfa17fd0697821fc1a7e0ae70b5f830642fa20dcd1108827ac1bd6166b04b5822ec1c36168d0f4682cb415916285860087b243d1e0a4f0f278593c174e0dcd060c8591479027b111ee0827acea0a0deaa842cbad4ce0a0c2f051f85d9c2cfe08bf060c96bc444216705860087b24b20a09e70f9787cfc1b7e0c192b78888441b9a09eb06f59ec44ea0b166b04b582a6c1c3645011c8f5641618021ec910ce9a164f40a245b179e833241592371d0b8482dec3c82096b04c48bc72f40b0c19192e8e0f42f4d4a05a4028378ae40b169d06f182f8c2d86))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x209ca6cec378c195616ab0f5585d4c15a616d3061585b2c1a561fd305c583274113a1fe13ef687fd4149a6388ab4ec258c19560aab0ba98234c10161ff30b928325c14722731054c82164118a1f16a64ec32ac2d5617530569830aca239789d8f3f96276d7da1753244ec2a741bc60dcb06159147412c60aab0b5587aac11a60ad30b698322c2d960d2b05c58327441aa0aed0b499d7b42c861e9d069e9b7d43fe9751d856e837d47a3e080ca28ec2a74a23a0ad30b558358ce5da58eca88ec5b2c1a560c9d106a9f7b2bc3b080115779a3541a9232ef040687b04c7e97a1d840082b9411ca1f6535f685d4c16a617b30405830ace03a2aef06a482524d03a1fef0bb785a2497d9681dbe0497424b391701d84db8e564126e5bed0b5582b4c2d960d2b064e8227441aa7ded3cf69d7b2b7db1fc306b15afb6e7da0de2a5f6c37c4130173ed8665832ac193a0a9306b15f7b6153a0de30b49999b4ebdb0de30bf185a4c17061642bcf6c5b24153a0de3130c85a4c2cd24ea90b21507b6100216c90bb887dc43c920de6bb76c7ee4addb085b062d831ac2cd6734d06ad82a54d42172edb6b682a72a5db1eeb04f5837ac18d6166b04b58336c13b60a5b0be287ee414721744ac76c2f0c18b968ed860087b24172217910fc88249c188e16470f838324414e21eeb04f5831ac2cd61f5b04bd8356c722234b505ea87f54190a0bb904fc5b5b6127a0de305498324c7fca1642a2b6c79fcb2d9796d84da837d2b2db5e6d0f6a82f1c2d3e0d573656585b61002174106a087de2bcdb169f06ab959b29cdb0ad306958590aacdb0bc72336599b6127a1642a336c5f0c11da5499064e82b54b959726d856a94fd2a4db65ad046a911b4113a0ccb0ba987e2c2c960c0d35289eeb288db0801040e8f67c55a608ed3dd6832742d060d75066587fd41bea17530bda87e2c2c9656f504c05eeb6153a08ed064e8332c1596175304698792c1b960b4b05d585f3418ba2dbb1e03596b66c524354a2d6c5cf41be979ad8f64829c4136216b11d2488652a35b08010fb6826d4193a0ccb056585b2c2ea608d3056982d4c3c960b4b06c585f341c5a0df5040682d043e420980ae56cdbcc2d956cad8b7487ba42daa6c2caa56cd0ec78322e1ea256c5a0c1aea094cac56d22b412fa094ea456c2004153a0de32e16958b41aaa1f5505b2831941aca1e650bc38285c146e682d21aa8a064193a397b0ba9833cc13e608ab1b14824ac1a5608d30569825cc3de616ab0bf182a4c2d2634fb0b31825e41b460cf913c887a7419821798ab16c378ca45a0c9d1c058378c1b960a931d148e7eaa45b0ccb0f6585d4c2da678b8ae16c7f8c1bc56c2d8b64895cc1c51742da2168e4a2a85b0b850bc287a3a885b17b30ba9838ac9699682d8b668f3ea905b1fc70bab8bd84199616cb04e585d4c15a609d305a98282c3e164df11a435ef367bd253b0ade6d5bc42fa2326f1108837343dd609eb06f582facf6220c6b0b35825ac1ad61e5b066d833ec180e0d5b04ed8386c2c762b091223830042d3a0be30f8a82cd4e5320d5905ac8790416ba08f53c6694334121217450fe285d2416461f6305b1821843e26165306de5e3363d9208a931a6829543e0627fca866c2f8c152a0b350fca8315416f21f130f818f722ae9b178305d1945928e9b1ecd26f889c2c459d6b4d86e68f622969b16cd100a5cd363d920b1b138458d363d920be3058d8301c40b608a8a6a6c7b3478324df0aaa6c7b242fa23e270f758c6c418d609291d485c53618320dcd0f2299bd2829b468d0666837341aae0bc7046f95936e09a09e90f6a90134e49a17df378685edae49b744d36269bc34123e1edf26268e4a2d89b27272626cafa476b9744dbc269bc34196e2dcd13935e136123e1edf04af8b7347251704dafc68337cde1a1eb6a026c27dcde1a0836afc6c36b419be0a0f3dc682dfc561e169f30145ee3616fe738d0f3f85a7cc1e9738d84c283614170a178504a785b94fa127e0d3e94830043d920be3051787abc46aa7af104d88f074115222e5042d8f2d414aa0d8106358efec18a65464a346c337cc61a6f0d3f86827a42daa1ed5054387cdc146e17b7041b826dc166e0de70f6689c9c2f6608730ba982b4c2ee60e2b066985f2cc1517f0d85e399c343d6d6f0d860c87b9448b6285d1c1359c361aae6b0ca386d57243d1631dd3e045ac3611be6e0d3d0685e14129d630d860087b243c8a3dd70b729f424fa527e0d04b8835c43d620ab10f2085b44104208a916e48de4416357e0d8f758d0c4f8196e0d8f66835f42f1e1f4f063b8353ce2517a0db40696034178e0b7f0f6699fd4c41b1ecd0bf093222f81b169d0f75837ac2fd60c6b04b585dac180e17fb1c3e560362dca76f4b406c2f1cbfea0b3f05fb85c7c3c7e1ecd367a57fd62d9a0b7f0f3f8283c2d3e6cf4b3fac353c18ee178f367a56fd63f5a2fc71afe52fd6155a22071dae54fd62f860d62b1fac2a743dba0874befaccabc18015df5a67a832fadbeb351f06fa537d6bc520800bafaca4d42d9155f5853287e94c58145f58600879147bba371d0bbe833f44ea2097b1da88847418d60d8106cd82362edeb1e452dc455bd6181a35ecb37acb72410b60a5b0b2d831ac12d60d6b058d837ac123621c0be7ac279c5f8e4b28b67ac36b4c1e94cf585a987b4c2ea609d3357c513d65c9a0b52bc7adb2644a5158f59a5a8c09ad1eb43550b1b523d6daea0d872eba983d6afb26f75157794be416a56f75b83a93cd29eeb169d0b3887bac1bd60c6b04b582aec12f60a5b1b8e829e468aa16bd04de85d32baeb43550b435b5d6c2ea0a450b229a5d4b2ea0c7705f094c02b2eb4fb5215a5a5d6174e09a7233a90d543d4d6175854e94d54141e7cb50f4e85d748f6a57d9255a929d28ceb75290ba98332c8a520c9ca53ac378ce0ea2aef05a987d4c3da643c90ba98234c13a60ccb0715828ac3f96089d05a192f444d6570759eaf9e404193a089d1edd9f1c44ad20d2aa7dadad54193a0ccb18ee9d0a28f6b173706db87edc176e) (ReplayFast.packedGroup 6 0xc010f648389c148e0847066385f4469de5af10538832c42d6208a9054a90d8edac60c5912b89080adac768652cb19a842eac70de30bf18224cde860bc72f315658e110a1f050fdc8296c77f6096b04a9828ec6b955e63af1192c8cd7461f89101387a7c129e1f67060c9518c11da0c9d0f6585b4c1656526d05b88321c3fce17973c015518e18021ec937d18310414820cf1057885ca42dae0bd70feb85d2470f66858b7d1c337c2f8e0e0f0bbf87dfc8f47387b04bf835fcebf96ba38b6487b24153a0de328519928c176e0db7045b821dc3f6e1e370b1b830dc196e0de70f5382f9c146e16870b728d3bcb5e26d29132a830c42d6208a906549f28c2ea60ccb064e822742d26081d0b219f88c1c517ca3854e87e2c2c960dcb0606912b418b964a3840085b241bc643230f709348cde466cc2a851c7a5c2e6e5123366187b84de472aef0ba987b4c703243c9044587a2c13a61fcb3f2e52c8e2cc2094f0fb387c4492454323840085b241bc651232691c5dc43ee241ed1f8388d74136616830b49939b292471eb706ab9448e153a681d2ce49f88e2d063c5aaf11dff0c2cc26a23391185a9c3e0e166705539408c8b056a23850b9408cc48572238f889208cb8460be70b439740ab84708010b649408c3ee217c920f689a8c183a1eb30ba985d2a90471e970b9b9408ed03a6cc336f88bdf2ff87094f06009810ceb860c41052085b5c17ae1fd7062b85a9c1a2e17170b2b85b941b9a17d104d8963d4600e1670bae1d070c3dee0b1f0bcf8317c2cbe16670f8f8373c115e65fd044f5070e3ece0c010b4e8337cf9861719044c85c3c3cee17f706bb87fdcb18617d104d8830d4870209f8be61d230c2dca1f7eb661c2d4c2f662aef340e5530e404e0c19066f9230cb1870c0129c185a7291870cbf0fbf825fc2efe0d7f0f579dbf42c7d6f43840085b24153a0aed1b728240c193a0ccb056585b2c2ea608d3056982d4c17e6080b06e5830cc12e61ff3062587cac17560d8b062e8ddb41b260d3d0b41824f4167a1ff506fa9e5b458520db5071187d441b923a0d04c083514164208a4a921d57f42d4d6243862787e1c1c2e0a770527828dc174e542d04c78593c704e17d1060c826c41b9a7f1104355810e18021ec90fc0821041722179104288249c3e4e0ca705638311c3e0e1ec70b729a7f2a70717190f8c822642e1e1e770bfb835dc3fee09b12aa65960e13624e02a2c1c7b242d3a0be32e818259c19ce09e706d382b9c3dce0aa706b385e9c3f4e34af0f5382d9c707a7a0505088a9b410d60a6b0f3582dac18d6166b04b585dac107608fb04cd8236c160e0e070fbd8ac243e26371d0b2a87e0c166a0a9528b295d3411520a530bd1892c416ba086905d8833a418ce32db064485d9c7e3e6258ae81c7c44156e0cb705db836dc116e08770fdb878dc2c6e0c37109385b9410d653c932c05f80e15da090318ec832729c071ec92d789ebc414e208a90f68829548406085b1dfd831ac3f065464a101c3004783a371d0bbe833f43ef663c90bb5858e4528d7803860087d5c15ae09d70beb82c5c122e48091c1e96bc46e3a177d067e825ec3ef60c6b0bb587dac1936085b0f5d82dacbbe22e5931e45f7f6aa4a0dc6aefec35fc12fe177f3afed6414177d55fd8f8882f9acbfb16e506e685f44136278d4b4fec37349ee949fd86fe93bf2e3fb16b7055b96034146d41fd84008260410ea0b7506fa53bf687ca0d2ebb7eda1246c3e56f1354c51bf613d2392905f3821cc3dca0ad30be592f444a3243a4be7edb3d481f95cfd86f185f8c1aae0de33c7e85ba4178e28cabc7ede3d4178e6cf51765903f452d20c9cb07ec7f84101940fda1aa9a3d4116e0c3705f3923d2eefb08010b64915b48e7a487d04c8836441c02617d04b1832ac155616ab0f5585d4c11a60ad30b698372c19160d2b05c582d0c1a86090306019f972c2fb4c7d0715824ac1a561753046982b4c1b960c8b06258362c2d560d63054e8378c19260a9305e187c3418ba087522d6531f6153a0de305a18350c127a0c9306018b3241ac5487da35e8258c1ac65c2d2b1685b241bc616e90f7483354ed7a08292dde8324c16855bbd86f1838ac12560d2b059585d4c11a60ad30b6985d2c1b960c8b06c587b2c2fc60a9d06f182a4c19260bc30b8e831742e7a0c1d0ffa837d47dba351ebb5ec5a7c612a76a905a151af62d920de3065582aac2d561eab0ba98234c15a616d30bd982a2c1b960c8b0b65834ac17160b4306a1958b4c17a166d0f3685c72c17b169f040082a7412063929128c82404fcba1e9d3a8e51cf6130a0d8505c285e143f0a1ed505aa8235415aa0af536ae98d74c47a6c3d05b88221c132e08d7070b9afb4caba175304b182d4c2f6616ab04d582b4c13a616cb05d983274113a7ef1106a9e87415da0be70f8890e92c47b1e9106438251c184e589cb61ed5774bfba1fc70bab82c3c3dbe0e2f06a78bd84f2ba0ccb0f8885d4c136e0b5337ee57f762d3e4bdcb7eec2b2c2d9608d305698322c13660d8b0b55978741ac54bdda9ee82f1ccab953dd8ff385e5c142e09173cae87c44b4ba2c2720f6557761802169d04b1832ac2d561eab04d585d4c15a616d304e982d4c2f660c2b0b65834ac17160bb317b083274113a0cdf286e85c643e32089904c387f9c2dee170f0f3b835dc41aa0aed3f7887fdc2fee0c3704d883064aa9950dd8b4f9cd74178e0a9d06f185a4c2c864b5d0b3087c4471061ff5106a834f4ebd94b5dbcae828bae6bb1787050b92272c6bb08e70b838299c154e589cb6aec27943c8e1e9706cf96272cabb5a5d264e8358af2bb169f05e399174176609d304d58258cb4ba0d62bf2ec2a7418ba0875069e837d2ecbb169d04218f75416ba25890f7e56976153a0de32a2e8332c3d9617530b698372c16560c9305e190bc42c85545da5ce8378ac8bb08010b649e2742ee21f71047887d5c12021701058b907b43c920ae5060c95a749b3a0d6306f19ce742ea60ccb25cec2a4c1939739d840587f0c3e2e08591398833641472)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x674b057282394ee96654b27a59a52c10020a9d33f9879f41c320b1905bb87f0c573d4f4b84d695fcaee971fdf04d69752ace9736732ea59cd2c173e1f9f28a59552ae697594b05ff87ffca296694abea5c7c3ccfe55d4b870f87f7cc5e2624b2ae45552ef296654b867b99fcc14bd794bb4a59652e141e67f2b4a5c2a3c10ee712925195452e3f12169f232582a3c3fbe09e70f9787ebc94660c1938c55192e10020a9d222587cd4116a62f106fa9892e3d160d8b05c585d4c15a616d3061587aaca23a0962a225c2004153a169d264583064b916518b33f9879f41c320b19068087c0417ee080f0b3b825dc2fa2480936c58ae7c16ee0859395289cc417ba1e393b2e5b62e1bc64b9d056585b2c11a60ad3064585f4c1b1663f5307e5c62e177a4808a8c5c2004153a67f30f3e8386416320bf70b3b825dc6d1217d105bb821644e621e3912389d9745a1216751cb88dfb2b9170d0d34859d22a991709a733f95d22e3cfa0d6306e19c9b41002473d068087c04134e167704bb894a419960acb0b6585d4c11a60ad30fc5830cc19660a730be987f8415da450b065487f0c16ee0c09042c87c54a5da0da906289e6b28a171f513f01990246dc9690b8b5582b4c2d962528a885c2bd48c15610b97708df244a517e0b8bd9821cc2ea60ad30715832ac2f966bb2a305c2dfca016480b3c0585a7c6ce64c0b3e0582a3c88157c0b8f668283c5b1667f2a605d8bc4c8161e7d05475902ecfe6440b8f669dfcaf017090f056f99fcc13fd480b840085a04bfe5500b840083204150267f3045357fce10021e8133f985f5aefe71fdf31b955fce1b5a0876b3f9c7b34bd6547f3aef987b34b9e66373065682ab43efe1eb7153688674177d5df3a179837a4139a79f2baf9cc9745f8e1f1b14d88dc72f3e75cf331b9832b4155a1f7f06ab987cec5e654ad0f5b97bce18021ec9051782914707a6859192e82b2419920bbf0b8483424433a25e8b179c27d47ecd42f3b67987b34b9e70dad31b95b3ce3ece4cf38f22923cc3efe1ecd29b998dcc155a75fd0f5b523ce2ef27973068685b343efe537331b982ab4aee60bbd3a3955dce52d21eb7060c8355ce85a2caf05df917d4ac995373865698dce94660bbd1dae8372c2f96175305698342c1996087327595e5cea8e60acd233982ef43efe371d05bd825ac3e3620a92519832b4155a1eb722fa82efa8ce71f7f3539931cc94656a739dae8372c2f96175305698342c199608732759931ce155a7473ab1987adaa8e750732439858fc3efe371d3424832fa90e71ecd3dd9928caa0e70bbd0f668ed741b9617cb0ba982b4c1a160ccb043993accf7670cad0556984cad7676b8917708358c153a0de305e18324c18ba093d0f21536ce10b60a5b0635825ac10d60b1b06f5906cad3671eb705d687dfae3671e6904ea546ce1ade28270b3f506ce41527df4bf59df3d42ecd5eb384d6879f494654eb38b6491acc2dd21ee92d1951ace193a089d110382bb4178e1eed0b649e8cc2f92081d04b49c4a4bf92399905d29d8cc3d3e0c010f648337cfe660c410b9485b5c17ae5d32bf99c5dfc1802169d299985c64170e170f06d3829dc186e1ff70bfb8f85ce299533386bf825fcaa6661332e99c385ca4862e871d9d8d6d2aa671f87065387c1c2d0e0dc7060c879143e2255251d80584ce3efe663337198f85cac656e3385d39bc343c9d76339c3d87dfaac675bf505df598ce196e71fd0f535e8ced46616c8ad19c2f1cd4670d570714528cedf260ad50b6a835543eaa0bc73619570ce18324c32b619c355ce8654c338b2296f32e8670de3306987f8cc3a6169f06f19fb4c42523c1914b48b87c193a089d3afa88acc2d920a9d0715824ac1a566db90ba98234c15a60a330679827cc1b960aed0f798322c1b160c5d1a8f907f41bea08bd30b6834f412f20b0504b4937d2c3a74ed31ea99fb4ef9fa6c993829832729da70de304098f06452d20c9d1edd82004153a0de30715824ac1a566db90ba98234c15a60dcb057687bcc19160d8b062e907f4101a09c1056085a4c15f160d38b6482a741bc61e9d2aa98f57c5ec20c9d24298380caf260b430bf2824ac1a56243b046982b4c15da0c330f798362cb8a6080caaa9d514c1c060b430715824ac1a560b2b0ba98234c15a616d305a985ecc15160c330f798362c3d962e1f17b0832742d3e16c9054e9d7d415da3d1f06fa9714e1bba1fb5057c826a411a15453a82982cac2da61ecb17b08327490a7169f3829c2bb4f9f95053980a9fe4ac0a71fa50532920b2ff271e7f0b4f9f3f2df27777d0f3f85a7ce7255793854e8380c1686279106958377415a63d2eb9c9c2a74b9fa098506c282e142f0a1f850f6a82d5411aa75630f4e87a7c129e47130fc48809cfd267292b0c9c5a7493fa0be2bf49c30042d3a17190f8c82264170e0c170b87879dc1b4e0d770f889dbb2e5271f670f888306416ae0cdf378982f1ca12651ad0fbf87b2470f65dfd0f948249c3e4e7dfd26925424e3e220c1905ab8337c9e266f1386439e00a9e2717c72a619b4a4a4da6fa2a389dd44cba2663132cf1822dc3d4e0be7228958c4e110e1747228985c1aba270b710bcb9144c154d751384c387f9cb3c60c36a289d784c3d6e08010b6482f1cfc2617710fb882bb446b97e139e029b30abc2776130b7295f8c10ed7613a3f187adcafc65a1305e39678ab42708010b6482a743ee20c87056b8275c2e02091720f694f243d6609b306d99af8c2ea60ad30b698598415160d2b05c5820343fea26a3056e87dd4149a1642abf1c229c2fae59e2a3f1c209c3eae59e306db5af8e3d924de305db87edc3c6e1637065b8d3bcb5e258e2a6f1d978c164e09d72cf15978ebec659e3056b95b8ab3c76cc33d7185d4c19960e2b064e8378c2fc675ed2e11828ac487a2aeeab71c245c69de5af132715eb8e2d926d29366185d4c18061e8b06658590c193a089d052687bb4103a2101346a5938e3d920b17042b9638e4caa68e3b87185ac45b9570e3860087b24196216b121b1822a2bec7) (ReplayFast.packedGroup 6 0x6d6b3789986eaa9f716e50f72828da89f770fb05eb87edc119e0aad37d15c3ee3d920d7f37bd99dec3e525f7b8556954cadef71ec906bf85ca485b60e16b3bdc253c8ef70d7f3abd82ab412fe5ef2a5bdc7e24a6f5737b8bd89fd6aa6f71e9f3abd58dee1afe1f4705cb87e5c2dbe0bdf22555d5ee15ea517aaabdc27a43daa0a87045b820dc166e09b7061b9e86aa2f7427b3eed9c9ecf4f6627b051b8213c18ee0a170bc385e3ca8d57a7b850c8261c2dee0df736dd5c9ee11be0a0f2a55589ee11724c7aa13dc243c15be28e7386d826da98f759bb0f229f76c2d3e080106bf9f6ec19020a810f488221c2e8e082705939402ce0d640ab0b7282ef41b0a0b8505238211c69de53c931dd85984fa7563bb86bf8f81cdc557dbb85078237cdb77706b205587ef414fa0ad536b58fc1c1bcd59bb8b4f946ec1b5a16872d5d546ee11be61bb84009daec1902170733f987e14c6e576bb850799fccc6e61f8505539b5aab5770d7f04d6836b49e960a870fdb822dc106e1f37059b82f9c1b6e1ea70b7287e148fe578bb8f6699cecfa760a1904c387f9c2dee0df705878323c14ee6d6b0f88836b4186d673b84f28791c3d2e0af7068f8367c10be1f8f36b587c4469a97d3b84a787c448c76653b0bef85bfcf875653ba09d85cd42e8e179704fb8247c3dbe08b706d6991aa82777c3b05368209c3eae0d0f04cf85b7cd0760db6a31dc7a44190e0d8704a387d1c184e17270b43836b4dad57c3ba41d9df6c16e20887040b8265c3f2e08d706eb82f9cd0770dad3c35520ee2e860b2704eb8223c3f3e0bdf057f87edc1b5a586abbeddf76cd7b6090f056f833fc51ce706ab5edc5a7c178e0b7f06bf8283c1aae5f2abeedc36b43d6d5ddbb106973cadbb70cdf05f0837842d9271db05b8820a43eae1ed727ad8379ae3b71ec9170f82d4c3da6175304e9838ac3f967cdb0b948375c1c2e3b5d383585b949532362906568d56485b768591ada5f36e16fe3b5d3835832b4155a097f04a785a7c2dca61f2ac6dc5d5ca8722f60a46dc79fca1b570db86d69c1aaa1b70bc705bf9036e141e7f5b8b4f8355cf6b56f5b8556952aa9eb70a17057282bd49d36086324055ed6eef3608df21ad9ba6c2dca0ae534d99f5aa86b717c70bbf87a7c12fe0e0f0b648337cb4b60863332d92e24c0560dcb05e585f2c2ea608d30569824cc19961f4b04398819c18e1665b85ab9196e1afe4e9b04a75696efad66fcb3a2d9a66cd8b60bff3ea585d3c175a6d9ab62dc26b49d360cceba2dc5b2411724b8929d8980ac1b960bcb0be5825f472b61753046982b4c19961f4b04398819aef3708df0be385dfc1c1e0cdf0f4f9ce6c174a769ab9cdd266cfad6699b26cd9d66c135a0bfeb6cdc2a44176d4d9b84d6837faeb37459b04d69d7c4199d459b845c82bd4135a47f2b4cdc26b43fad499b843182d5c12fe0d7f057a9ba6c117247f2b74ddd7c4129d4e9b857a91fcaed37449b05bf8283c11be16c906f195c6c2d261e6906b48a53c2e661f330b698274c3d96172b044e98bcc1685449b989e9d46c13aa0b7f05078237c1bc61e933b8d87ccc13a6172b1fb382d0aee373f67398d55c6e1bc617e304c99d86c13aa175306159e46ae63716c906f1821c412d21f1d0f6585b4c165637fcba8dc5b243cd20d691a8e8a53af237170b0f8585b4c13a6173305958272cd602087111e78250c1a623fd6bb0dc5b2412660d0b38d9821c2f4370ae904f4837a411be721ba10d822e41aae59a8a10dd406c16e20c870f4b87d5c15ae09d7050b8379c154e0ae50f8882bd4cfe64cf2a80dce4a42f6608730ba982b4c1c5617cb34f58351c1b2e179f062f87e3c2e6e16670572879143e226deb0b2f826b4fd956deb9dae9d0b44a3221290f8f8227c1b9e5af13ae55a7aeb5d60a27066b87bfc1b6e0ce705a7879143e220ae537e5902ac155a3b5d109491e8ab5d70af5205599fcc155a3b5d06569d0b41a860b43254c8946442520c830401943ac2d0e0be70fdb82edccc660876a875c809c9ed60ca70fff87f5c17fe536aa7b5dadacb3522eb5170b9810cc3267cd92ef95adae1c2e16a70f8891bf2a6d747f32cd458dae1afa44f526f85f5aeb15608b920555b5ae1802169d04c283614170a17850fc28235484d617190f8c82264170e0c170f7b85c3c1b4e0d77053b879dcadda6a6b0f88951ac186d6a6b863c87ee4177a16e53a1585a3a84d75fab066f85f1c3d3e58ab2835951aee252706ab235c22dcf212706abc35d62acb0d7506b2ce48290ce0d70af52519541ae3f6e0be705db836dce1555fab8fc482bd494661fbd33f982ef41486202711f292aac19be63ab170b962aac7577dab0b2f9bf2afb570c010f6482f8c2efe5aab0ff2828541b2e179f069487e3c2cce0dcf04578d4d43e3e36351d2a89fec7a2a0cb1042d89ad418d60c591c8e56aaeb1560b573a9552aae18020841049387c9c3f0e1f070b238311c3e2234b52692552ae15ea0d7d2519512aee15608df2c55c2bd494660d7d04a75c2ae11725f2b046f902ae15ea67f331b957cae130a0d8505c287e1411aa0ad5291585b94ac560af538959be4c3f7a0bbd05219c4a447ca1f672a959d4ae97ea47a2aa95c58dc3c6e0cb72d788e954a792762b132a5c4ae3cce0bcf06578d3bca7925e2bad789b8aecb06642b3b15da38c3d91562b8b309a8ac622e59c9052191c32d4570af537c99e4247c2d522ba7e59dd2c985609e70f8883244d2954c2b8f3e9d0ae859651cb38e5590ae1086091d04b8829c44caa1ed105e68cad48405602b9a1a933d4f7997fcb93ad8c9746bf96fcb84bf93f2ed3961e7f0b4f87dfc16fe08df050782f1c1aae45cb04d690f2ac7970af533f950f2e3d9a58ad046a90b2c3cfa473cbae5c5914d69955cb8bc287e14174d45cb8f6a9fb2c163a59a8b4e5c22e416ae4ecab8e5d1cf4f9f951cb8b669842c8e7a3cfabf65c5b543daa7e0b1c9453b2ea216098506c282e143f0a1ed5046a82b543d9a0b7f066f82bd4b99542cbaf3685ef4f7595ccba8059202cf016))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1f9d0ba187d0c11860ac3069387b5c744217b3043985d4c15a617f306558334c3cc617ff160e87b34bde21f4f12d387914d092371d2b78936cc2cf24ef1054c8331419dd50a784009689c19020a810f669f5aade4f0b7f26938218cba4e6b27261382ef415ea4626b593c35fc164e1787057a87914d092371d35135749e178e0d7d26135349e2d926fcb0b309f89c11221f1128059202c1c5217b30ba985dcc989273c6bf13d55ec106e0a87043b8379c3e6e0b1d3f655189e1afa6a272d13c283ce78d6a278400835fc19020a81059382a1cde1a1ecd3efd98dca984f0801321385a04e78d64278b64838a42f661753041985dcc2de647c72a7d9cf1c1afe088f1243831dc564e16770f2296f528f8f0801054e9cf1c1c3209190b5c5cf1e3d9a7a1aa9e3c5984c30d63c784f39bf2c139a166139bd5b71e130a0d8505c285e143f0a51c7053b82bd43d9a517b05729fa4aa38f0b570b4f8283c11be0c010f64835fce68e08410f4882e442f221f29064387c9c3f0e1647062387c1cf68e5f4734768324418321687286399444dad60ccd0b3887bac5a2234b4a863c35fc96f616fd066696122be8f0d7f0f6699fcca2f66d6b0fc4832b4bef57b478b1a85b94d1da67f306535cd1ec28e1747041382c9c2f0e170705238211c15ea500b0b72835fca0161ecd313d8d3bca7921f112f155851ebc8e16613c5d87d9abc8f6fcb04319991c3dca1ecd29bd5991e2d3a624706ae8275c3d9a6d6b25bd832b489f56247866f9511c3eae0b4f3903832b43d9a6d6aaa23c35fc15ea6f8730238285c122e53c93c0187b34c4f5604784a79c81c195a1ecd357d5be1eab961ecd3903832b4c3756787866f87a7cf70f1ecd33f99abec195a17c70bbf9881c129d43878bc29361c195a1ecd393d5361e178e0cdf06ab988343d3e41872f4387b34ebe2727b04fa93532c30f690737e55061eebe20be10fb357a1e2f621ecd33f998dac2f8e6fcb0b1f85dfc950e1ecd37ad52a1ed90e44870f669d7c4e4f609f52efa8a92ad90f55f50f669d7c4e4f609f523a65121e810e0bbd2c83835fc3d9a517b05b7970cc145d408786bf905341afe16b728d987b34ebe2727b04fa9641af60f1ec905b885ca4110e081704cb87e5c1c2e17850f669d7c4bbb6727b04fa93534deb654612c83c29948e99690786bf9281a920f1ec906bf822e4e40e0b2904438205c3f2e08d737e587b3496f66f7b04c2879142d4e4a07b6ed9cdeae40f1e9f31035481edad67d6ab103dbf2c10c60af53ffd82ef43d9a1e7f3abd85a7c141e0bc706bf8237ce0d60aad04bf93a6c170a5ef2bffdc35fcebf617b10fc28273491b65dfb0b4f8283c97f608df36ed52fee1afe08273abd946ecff967dfb85568271abbf71fc7048782b7cb1b575fb86bf87b34eaf641fb05368243c15be28e73fe59c1ac155a17bea0fdc5a7c141e08df06bf96bec130a1e4531b98339c155a7eb2ad7dc25fc95f56afbb6b598dca95f70d7f3af982f1c1afe4e9b06c282e148ef6) (ReplayFast.packedGroup 4 0x5117b9bd85984d20d41178bd88306412fe4e16b70bc7b54db8d4e17857a9d05c3d9a5a170f6a879fcdb8d5a1785078237cf82e17870bc78353cf43659e6be0bc79fc178e6c1786bf85a7c9d357417854e85e14a7ce16d506be9805c10ba0b47070f82b7ce78d6017840082a743cfe5be7070c824643d0e17e7067b85ae46cd63928adf3c2f1c3d9a169f390d5cf9e1b9a7ae6a9f3d579c3f8e090f056f97e9c3d9a0d550faa9814aabcf0a0f046f82f1c2d3e6266acf3c20042d921ecd3b738320415020c29051485e1c874e40aaa773c32b4920d76e78f3f8283c2d3e08df232d5eb9e1afe636705d285b541aaa1f5527b387f1c2eae090f056f833fc15fe63cb04ff87b345ec22b0f06659b0cc2ea60cad055682d4c2f7e4df12c068353a9ecf169f046f82f1c16fe0a0f31e594d9c82ce0af52a339919aa6cf0af5313358d9ebb4e716737e58598415ea08df32b387c44c2cd656785bf9202ca0160a0f3af899fcc199d716784319f99cc2cf0b7f20b3c7b34eaf57e678f7282dfc178e5fa7057a9719c11720a0f293385a5c1c3e0d7d0f669f3c2a4cf08df3133d0e1c2cc20d573af85719e141e169f32338237ca8cf1ecd29b95919e90ce1f1104278285c3d9a65a8a433d019c920e09d705ef99e1a80cf084f050b9ee1abf4f16c906f1859b43cda1757048782b7c15fe1ecd0f8e8a39c4e16706b06a790e9e195a1f1124835769e2dd21ee904f4833543cfe169f054e8378c1afe6f2706569429c2f3a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6fcb0b309fe5c2f0a1ed53c5d9325aff2f0a0f2b4b9765c168e0e1f056f85b7c3fbe4397056685b34139a0d5f0f2f9cf9c3ccd4397bd0d826b4c6f55d97b1e5827fc14be0dff0beb8229c832e7a1b3eb598f1c195a1f113cd4936c4199d4197856685b34139a0dbf0f9f9cf9c13cd569785ef87ffccfe608910f73837a4139a48dab94bc218c3dca177f208b9325c141e65172a4b5325e3f0a08e7370b5525e11be48970473837a4139a5dfb246d5225e6a9e16c9238b830a42e0e0de9246d8598415ea43870bc399c5e9dce40aaa38bdcc5c14ce4b17360b82e9a962f08b9298b5cc5e1bd25116a98bde86c15ea4387393d85984195a48db3cd482a9c9b61651785368209c2dbe0ce7370b837a4139a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17c7066f82dfcd2ae7d570f6a9059afaaf5957056685b34139a1f6705ab825fc2c7e73e7065f5655eaaf6537ab4abc7e24b0ae0b7104438205c132e1f97046b82f5cdc2e5a570b53837a4139a53c7206d5695e3d9a7a1b3c2b87f5c3dca5457057a9d15c1172727b06569ec1ae8af6717070b5515e2cc21f1126448385af0af09ad29035615ee52e) (ReplayFast.packedGroup 0 0x7a7c1c1e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 107)) (b32 : f 32 = true) (b36 : f 36 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 73, 86, 97, 106, 113, 125, 128, 193, 214] := by
    by_contra hno
    have : (neg 32 ||| neg 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 73 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h73, h86, h97, h106, h113, h125, h128, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b36 b43 b48 b53 b56 b62 b64 b96 b107
