import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866141827) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25840603766799) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))) (.fork (.fork (leaf 97316511015053) (leaf 114908697059469)) (.fork (leaf 97316511015049) (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 118209782210711))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076303)) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 21442960056323) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 99517145063557) (leaf 99517413499013)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 100617059360903)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57727112241161)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59927477723149)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743847) (.fork (leaf 34637770743823) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (leaf 33538661720085))) (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573461) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 1548349))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 1630279) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 118211393151111))) (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 1679437) (leaf 59929625469003))) (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 131405666967751)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (leaf 64327403610181)) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417)))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 122609976598687)))) (.fork (.fork (leaf 53332690051161) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835670185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 130307497500845) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946257))) (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 136905775308983)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (leaf 4243741))) (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4211027)) (.fork (leaf 4276563) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4292957) (leaf 4325725)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))) (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4309357)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4358513))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4276599) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4424081) (leaf 4456849)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4440565) (leaf 4424185)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 745483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (leaf 1925259))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1335315)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (leaf 483347))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (leaf 1794211))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 15771959336))) (.fork (.fork (leaf 11275231272) (leaf 136350717116456)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (leaf 15771992108)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 13087653934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 15772008494)) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 1990715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (.fork (leaf 136352864600136) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 37716295688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37850546188) (leaf 37984780302)) (.fork (leaf 38387613732) (leaf 38521847846))) (.fork (.fork (leaf 38656098346) (leaf 39193231434)) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 4964915))))) (.fork (.fork (.fork (leaf 5046879) (leaf 41478251061)) (.fork (leaf 5128809) (.fork (leaf 42149421623) (leaf 5145195)))) (.fork (.fork (leaf 5210739) (leaf 5227125)) (.fork (leaf 5292669) (.fork (leaf 5309055) (leaf 5374599)))))) (.fork (.fork (.fork (.fork (leaf 5390985) (leaf 44297167421)) (.fork (leaf 44834103871) (.fork (leaf 44968337983) (leaf 5489301)))) (.fork (.fork (leaf 45639508545) (leaf 5571231)) (.fork (leaf 5653161) (.fork (leaf 5735091) (leaf 5817021))))) (.fork (.fork (.fork (leaf 48458424905) (leaf 5997267)) (.fork (leaf 6079197) (.fork (leaf 6161127) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (leaf 6406917)) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x56645f3219711ffe85fd02ff02ff80c4406230312018940ccc0cce03a101d0c1d7c0ebf03c201ef80f9407d803ee817e417ee4bfa42da816d816dc14e443eb21f450a2c051813fb12e8825021599159c8fff65e1a1458145c0a2f028c02b78931c87a143cea1e4d0b984bc7248da2a58979607d1461f8619c97b48e1e470fa1c410dea0dee037c01c580e280700979b04014250248f013dc84ea0bdf8207d0de886f6437a837b80e260e2e25c384362417c2b390ba00ede426548448221811141dbc85d00fa34a222549b19b00fbc846825dc03b79976e842e02218c3283c9ce8f63314100509408ace47ffa2a5c09944ac622b0217303330c67a0380a1c090e0687044382a1bd41bdc06f8037d037d80e0c0e2f071b81c900df80714072781c000e220e5e2566aed4493d645c51a9401e4d0a3c4b2865c3231580f3acb870258a2f5c08cc05b45a8e08df822c2fed8200224fd1ffe863a46dfa1b810dc28ce6033a019d80cf4069506b701af40da206ed06f3033f80d800d7602d092d99165c30d005a7a10390bca05ec041f8108012aeb9fb12ff040042f932d600b548b4f4c5392c01112e058402072237d0bf088ce027307a1820021005127e84a042f9232dd1ffe85e002f2017940bd8066444aba12e873f604b1424212cc80bf0862e0338a32580c9c061107b3a16650924058202c281721081c8649041f01480103e8539422b013d020f410010be48be720daa1610112e0599446fa2c7d084d2486127e84a04567217c91ffe89ef44f721348137e4ad4031d236fd0dc08ce6033a019e80d2a06bd036881bb41bcc0cfe036001b580b424ade2580217800bca4af204aba17e1097441b542c20182909628897032004750c1cc1001127e8bdf42d522d3d314e08971d08a1654081c88df5c76211700978213e127e8ace465ba3ffd0bc805e502f60199112ae862e2516019c5192c064e032d219651ece8ae70324814815a4c1001127e8b2e186802d3d081c85e502f6020fc084128ba1ffe8c5603148313c0f3ac82c115887a183eb32b200f26b0cc4b0f4189856721479d0242b391ffe8c2e030f06461186c0793649221b450da486d3428f017300b2c0ce6033a019d822600d7f06df81a900d4006be06ef027b9333089bf0381a1be00e004387465ba3ffd0b424a9b4319031580c52079d427c01991905832b30f430fff431c22d3d0b5285e4044b8489c2416237e0fa2ca8c248da1f79936485d102220ede83291295571928c2e0234024fd1ffeba2f6536a1114321287935a5a21bd97488c920030c819d81bdc0b9e02dd01a400dbc0dde03928c89012ae85902513816c168d8616e93d0093f47ffa1e4d93acb4b46490018640b980b9e033b0c8900d2006de06ef016404e46895742dd01c75944e06f51a3601c91dacc2b391dbc8a9702ed011a0745e84ca02220e981185c45c6056723ffd0f26c9d648f7a30dc442a06d14369a1e7519cc0676062b0aa710d680d7f06df81bc40d7c0638451b816840f4292276304a1790169e98a73101095744bfa15990abc0abf07b3aef583d0c15990ac239fb455f818c0bcac1599098c07ca250b213b81d7c121a4348219d80da611ef1d3834d1875f048691a3c86904348a33980cec067806df81b4c0de00f7e03ec927f01dbca3d4250201d0e48dc3afc0e862ae75d38230b80fa285da22e3079387ffb19b032303a70031ca18e98cc61216076f21f7993da34d1491a0110c0e8710161d2e844383410fff430f0ed4586641f45159c8be6432e2174c0c4606240333014780b742723438ea38f9548a86f5037c013247240e5d61ffec9c843c9b26cc23de8619061b81b450da68ce6033b01b340d203a7255cf45601c6481e4d0940acb76496926f5095c073e439921769cc9d26ed92603b5e094087d164daa12b40e9085da7323493003b73a60a4988fffa4d5213b8924849ac439f326a64d35246d93521f46763c1f7a088c0ede649487de8200a12819236881e0224822581d1cc9291d8f213b892568c2e23cb843711cfc86d151d3033980b1406cd02f8a178047ca85b86953040142b322f991ffe85160517028bc0a30496f44cf0267c09a0073403a503bdc0f060775477321dd192e049764c42a110c90021d96159c84f6427aa30b8152c49230f113c94159d495824af81d0c1efc491b43c9a3b79900207d1461f82f990cb88623031201e850baca212085c079347ffa3b7964d6863522b037a987ffa12509288c560430c119b00c6a42f80c0381d0c1f2c494b42218793a4a481f0a48dc3df80f268ace426503afe1ec48f500e86493a249f1246d92461f0a1efc07d143ec8a9b249bc30b81efc07d905673246d152e0f96075f8883c3e8c187a2b04b2dd925a23367699491e0b68b7ea82de08e623e9c15990a8638c942de121ae2e8d19b2330c16f090df21c208b825fe0d9ac91c6a51490d648b11ef889a11ef83ec921c80fb007be248587de8368a1b4d0daa8ce6033b019e00d0206900677a1fe9835aed44b0041f740f94078403a103af80accc8812465217440a8648e8049fa15991ffec66c078fa74f00a3048cb5d3111d748ec0476a246e819d81b2e06e106ef123482c520499424d28a5091c83a5d494f0fff42ca1223074beec7a9196867606cb81b841bbc48d464691629868b21a310d1c8ce6033b019e00da206ed0370c8cc849fa12852d8c19c919de8ce6033c01ba40dab19420dd919420ceac242916048c742de486fa4622174c8cd88d660acc8fff645b0ec790a2c05181d37a3a5c0f2085bc2013230b80c3826f21e3f0fff45b701e4d0acc8fff428c3a2f8200a1281159c85cc05cf9227111de0478074ba1d210eb4c89e075b21628432084ca071fa5b1449bc3ffd0b6d225a1ffe8f962444a16d8912c488f1e3f056647ffa14600c3a306c5da885801da8411a091183b2373d7056647ffa14603c9c15991ffeba2f428c0e9bd1e3e876657fa079082b322b782434c869468f21a410d2285ed0673019d80cf00dbf036981bc08fbcd34609dc0ebf90cb402683150fff42db11e5c804ce61a730cc75d8bb5056642b702b788ed4486a0acc8fff63fb21458145c0a2f056f015b490a285b502db02db81f2c07d145f3219710c440623031204ba03eb41f741f2c48106411a1730904807a143cea2b3990888ae602bb015e1df8c1281159c8ede42a5119e833308701438121c0d0dea0dee037c01c180e2c071403800e2b9905e846502368bfb4258c1281159c98845ddd04014567215282260467a04f7a27b9136e5e260ba21f7a0fbc87ca240d21e0021aa86cd467301b4421b9200a0e840ebe03df01e100b784026486e230b847a485e962b346e62405a1f79173e07c39013480703ef21f450f0919b21edc07cd43e1ac2789000c9ce0b79009a687715820d728d7646bba33980cec0cee036e01bb41bae3dfc0cad475342ca01f740fbc87d803a103af81ffe87be23eea48691a3c86904348a33980cec067806df81b4c0de0476c23b5a1f280f0810dc8b79476d02dd016f00f0847c503e503e5817cc865c431136a48200215990be48cb760c42da987566963d11b4a15a015ac053e02f8aeb602f851e540f94479942e603e588f728c2e076f22b390a94059022e98b3f9da88ed418cf68ede4200a2b3917cc865c42a50188c0c480590233d1174c0b3a858c23d12207d119e042903d0aef488cd4589208028be6432e218900b20467a02d92207d0922ef4a730c87ca086e2478a2ed415990ba2054323c728e050bc807ca2f43478a461701f288ebad20a127e856642f92e98974ee05f402fb11dcc0be285f04ec72750819cc178d468b01b900dd2097e025e032b915be849842920c8f87ffa367d65c40cee236c01b8831cc3ffd0b6c07ca745f0d1e434821a4519cc0676033c036fc0dd206d303784650835821ac98eb4359a0d9a8d9e46cfa33980cec0cee036881bb41bac06e28ca107dd02de11b808dc446e603df11b788de047490787c6e982b3232dd1ffec73142b7048691a3c86904348a33980cec067806df81ba40da606f00657219598e668b6e031d256a031cc1df80f8719420fa28566465ba3ffd16dc4713233631a5c3b0cb273435ca1ae91aec8d774673019d00cec0cee037681a880dca0d9e03708375c3b1a85f142f8218e915ac05408d31040042b322b390be4840d04cb81330099a04ce03be02fb88db88a7605478151474ee07764777b19fc8dfc85568de9056647ffb1bd48cf8ba0162ea01574307a46d80c7346db1fff0fff51c0919f10c5444721ffeb09e2375a1df90c383c3e8dd2c66c0fa30fff43ea22dba34441e001f1c0f9f63360fb782002205e360c100108151b120fbc8b9f0fa307848d8f46d7236c08e5831cd1a1065bc24fd0acc8cb747ffacba465c405f142f8217943a8435a704aba19910c728abf0c07bb97820031b048d7a8816039eb19b03a341001081807596336076287ffb1ae916dc1f468d10c697235a0eacd0f86c68664e7056642b402b580a8046ae22ac07d1865ba3ffd0f869d865939a1ae50d748d7646bba33980ce80676067701bb40d4406e506cf01b841bae05f142f8218e90cd2eaf6196e8fff51c088e610f86b273435ca35d919cc06760376836780dc206645aa685f083e6919843ea41ae54dfc35da8d008cde0336047842f84604865bc1599157c064c2327384d1dcf46731fff06f446f7a1bd40df00701070786338ccc4d4a044643b5122e288e618c7a86298c110fff45b745bb8340a1a1519cc0678036881bb40dc635291fff05d007ffb1581185c0618061b064610da286d24369a33980ce806760358036380d9a0d96034845b882f9232dd1ffeb175486e032b98c880664464b819b00bf0860518df05f2465ba3ffd0c820ccf02fc23078637c1001127e8cb747ffb18900c70863a486e218680da286d3436ab184919cc0676033c033780d0206cd0348033bc17bea59a4c66017948f243ffd189e461f23092437230bc1b450da68ce6033b01a040d2008d645a7229d865ba3ffd6a5022a9110c8639865ba3ffd0cc89cd24376a30bc19cc45c50340bb5482f23b2087ffa18e91b7e86e04370a1b8d19cc0674033b019e00d2a06bd06e701bb40d6a06c00379037580d0a05a11d9081001127e856642f9288c9081c84200210820fc08d2889f04abae7ec12fe85ec0b02a17a8169e858845f38190419ae8ad602ab0e954c1fc3ffd21b8861a061781b4d200ce9ca74bc159a0e3aa1b369af0fff486e21868185e17a14369a8f496158067619d421a4196cce328567434790d2086914673019d80cf00dbf036981bc071423ffe1ffe8b9f030e4560849fa15998b6684c40262c56282f8a17c18b5485e302f1073490bd4074222b0893fa2b381d08127e84a042b322b39196ec58d4251025b80bcc343b0e69315a40ce00adf453b116090960073a03ab03bdc0f72078d47bba1da948cc051e02653a04865ba2f390cba093f45eb21298687632b7453b115a41efc0f96075f81005159c8be662baa26780e680783077321d951dfea46674930ace432e219980e860ebf03ef21f590f268ede5233013280a3d06260ba805d50ee3093f42f28179039a485ea03a103af84abc159988468a7602b6815b80ad00ad603a103af888f607d82270a10b80f7c040042b3217c9196e8fff5c64913a174a616d00ac88aa380be285f042f0017a48a06063a431ca89108360122f0313019a419bc2238460f81840830c06644597a1bb50ddc8dde42c10105019cc0674033b010391aae06b406ab01a98107c0420154aaef2d776c04ba1af2a29dc8a34451c07cb451ba121076587bf45118200a1281159c847a03b1a1d21175e075242653a0083a181f648a148ace476f248d00995068e159c879043b321e29237604ca051baa99849fa17c91b7e86e04370a89d419cc0674033b033fc1a7e06a303688c9480d4406b506bb017e1552a41cd4597a184c77aa8c1f027ca1441097ce7aa8314a2445a94036fd301c85f046734427a2651136c8314b52802f8b11502f8424fd0be48cb747ffa1290129e0cbe0330913080c748639625bb12bd4de68ce6035c81b34cacc24fd196ec4a842520253c197c0661225e236fd0dc48ce6067701b281b3e45be0be48fff431ca40e0895e05f04366a367919cc06760368835d8457217e232a88ce6035c836380d9a05f155db8bce865ba3ffd2da0226d0ac8817c50be0c49c031d2ae890cd22b5960ef040042f9232dd1b7e86e04370a89d419cc0674033b033fc1a7e06a303688c9480d4406b506bb017e1839a859a459b2307c0c260b1e020c820b80a0885004334813e566e208bf0a21093f42f9232dd1ffe8be722288ab6421aa05f142f8311810c504420431d22a7c1b7e86e04370a897c19cc0674033b0c94819fc06a206bb110d459b424fd0be48cb747ffb1151129e066112ec018e90c0c0b364caa86b99a961109d19ccb26a1ffec4314314018e91b7e86e04370a1b8919cc0674033b033b80ce40d6e067f01a881aec0d9f1547043540be285f043df024fd0be4b252154b82cbd0c120b0e0282212d822a510991b7e86e24673033b81b3e10d502f8a17c10f7c32528315181b03ec01efa0c5503e80fb007be883105f247ffa18a00c74911c4370a18240cec97a20acc85f247ffb06950a2c0a2e0517814600a320ade02b482b5c87ba8be707bf01e4d87dec2f82201c3f785f3308f832e41005159c8be644cf0267c09a0073403a501e0c0ee887754221bc9585672110c09940ebf07cb01f790ba8074386170ede43a103af8871e8ce60366836fc0be2c3e30c0c8c9ad654aa9f6196e865d1e7c30efd0dba995654fb0cb761a221974870c0742878d05d403ec81e7508028be6432e218940fac87a1422d066616e0e87014242012180dea06f40bc4ba57a1d9210b887820e9621dac35b8221891990800893f61daa11d8094c3ccc4e6822f591a2c8ce60d953dce61c7ac334cc6c1d0c1d7e0f7e0200a2b3917cc8f9621cfa267809a0078303ba23bfd0eeac389422d023380aec2d5b0a0b04a0456730e41131e04c903ec812c50e0c86f506ff01f590b72079d422d0482c238c1f661c6419c81a3c2a7d7b9d079d45f32f4b832e4100586982f9a83121f5a0800893f42f923ffd0bc817ea4314817c50d9a86ce46cf233980ce80676033901a940d5406d1067f034bc0d5006c0037281bc81aec05f84c520335d183e0c1e030801669165ebbd708f5a1614191c8453425106265081c8a3f42100535856723c780e6c0e97077301e410eccba6f43c528fa908b404ca0467016e45e001bd2133c099f026801e0c0ee88eff43baa2339d2850ab51d7e433c03a103af81dbc8cb7615d0fff8200a2f99092842f8219322678133e0734077b81e0c0f108ee64cd40110c09ea85d4070f21c450dea06fa038301c11da943df8159c84ca07cb01d0809408ace6187a110c85ee8e96039b01e4874de84ac025902adc76da42ea4b02a65a119cc05e03a15074303ef217500f26840145f3219710c460625033301e750f429998446701c050e0686f5037c01bd00e2c07000e8585e24289c8f8456741005159c8443043b021f80e6c079203c52bb9d103eb8ed046701595c7ec1001127e85f2465ba3ffd0be0a3d20366a1b391b3c8d9f42fc233980ce806760677033fc1a3c0695035281bb41bcc0d0e0349834bc0d5006e5033e035d80dc406645858819180c5c06714637219380c223b7742d3028fc0b3485850293010e16f20048002103b70a159aa9f50ceab2a5433b088e11bbc480a0be4b26b5ee7288e1183e22551a3d05f2465ba3ffd8392427e46dfa1b810dc286e24673019d00cec0cee033901a201a3c0699035281aa80da20dae0376834bc0d5006b5037281a301aec0d9f02fc21991616205f142f8218b80bd40742210390a0508e80e97611eac2f408861d2217cc865c431142098200217c9196e8fff611b073490cc8a1da0376a1bb91bbc86f04637233980ce80676033c018b4183e0cf6068b034b81a9e06b4035c81b341aac0675035301a440e840b2f42cd2c2c40be285f042170aa5508280b7e02df014a4847a0f7e21278f330617a3b7a08008ace424a0db800994043860c98203c08400a3e0299909080e87090677863b9a17cc865c43ec8188a0d242b3908e80763474bac2f4152c378c0e914231467301b340db23ce30be10ace42f923ffd0ce40688068f01a640d4a06aa0368836b81bcc05f84317019c518dcbce342f5018980db48db6433a019d81a2e06ba036701a600d5206b60373017c56162074221039082508e80763474bac2f4152d00026f40074383ef093f456721d500f84878d44abac2f4152c05e3025a01da90c8c05d402650110c0a52ddc61f2c07d90567307c11d7c30bd02650ede875f01001127e8be6432e2255d617a04b202f1812d00c8c0529051f1073508040410048b814cc139c061442c70188c0c480ede43eb21e750f42bb5745672110c10ec0f1743c52158c7310e3d60800840e42c482c78597c32dd1ffec1b220df031b918aea1da436d219b40ce806ce0be10cb746dfa1b8919cc0cee03768367c0cc8866d0be10fff462781611105417c9810632de0be48fff431d218e544880c1e20c5256440c50062a1c9305f082de417a9bc7079d83ec81d0c55341f5a0acc8ace4263048690e9086904348a2a5c0cec0678036981bc05ff2de3208028ace45f322bfc0b0007c643cca3cfd0a34ed5e719303fe175ee83a7192386870d305f2465ba3ffd0d728d764673019d80da206ed0370817e15f3a1992196ec14a432e83af80acc8cb747ffb05c1098807423d43416e5a94121ea0b48e324452c40ff4ac885f18200224fd1ffe840304a71054c0be086cd4367236791b3e8ce6033a019d819dc06d1035a835d80dc4063a431ca3139f96d054532aa1b360acc8cb747ffa17c50cd20cd61d98863aa09f236fd0dc48ce60677034781b3e0742075f04868301ca2c60be1056647ffa18e90c728742209221314826a8ebe74e105f2465ba3af824348d1e468fa485865d20ce6033a0eca51b1c06cd036e82f9c179c1e860c612244208da1b450da68ce6033b01ac00d9a0dde42c105f2465ba3ffd8214066449050337c19bc062e1bd2a86050be08606033b0af210d700d766513093f4376a1bb919cc067406c701b341b2c05f042f8aeca85e74de8470d28ed703b281d21c26c1001127e85f247ffa16f0804c40a044478112009540956020182038094640d0032b21ba50dd48dd646eba33980ce80676067701b440db806ed035a8363c1b3c06e106bb818e90c72aff91a978fcb517ce0c4e031822f383a8417ba0be48cb76059a36fd0dc086e14673019d00cec0d6e036881bb40d6a06c00372835d81bac0cae5ef6902ec80da19920be48cb74667819a00c8205aa02fc21625dbc417c9196e8fff431d218e50cd80c1e20542333c189c11b0195d0cb747ffa199139a486ed4c0d818a019cc75ba0be48cb747ffb01280cac8cae602d9024875668cbe0c5621ac10d62c0501acd0400449fa15990be48cb747ffa131080ce84a80407902040c7486394667818140cd80c1e39a505f2465ba36fd0dc086e14371233980ce806760677035b80d9406d1037681b941aec0d9f1ef6901a90cba0c970647a303dde2432dd0cc886683d2f07be065ba3ffd2434ba700beba3479242c066c0673060f4698a18ea127e85f2465ba3ffd176e05dc032f017b90d9a86ce46cfa33980ce80cee036881b940dc4e9f6127e8cb747ffa1ba50dd48dd646eba33980ce806760677034781adc06d1037681ad40d640d9e0370835dc0c7486396014300c1176e05dc0bdd07be0200217c96a5e121a42020fcb517cef832315810d57567056647ffa1458145c0a2f028c0146415bc0569056b815b47b2c3f591fff0ffe108e80e5f03aa81d740eb48e975f28afef419cc06564339034781bac86ec433b019e01b3c068e02f8a17c1617a3de2192901d210886de32196e888e039801ce40e803f530e7d3fbb5ff4239fc1d6e078203e403cdd0f2290d547cfafcf10d9a8443067301db50ce4ff9e0f7cff7a0d9c8d9e433a019d80d6a068c06bb037587bd232ba7f980f1f439e83bf80f88075903cd2fca17e7886ed4378210b82f348ce6033c034580d9a0691617d093f5fe40fef50946fca6127e87490757012881d2c874c5f9e2fc3408863f2611f6bccc9f9426819f28c1005159c8be6432b21ba50dd48dd646eba1bb119cc0674033b033b80cf00672068f01aa81adc06dc037681b681b3c06e1033e835dc0d1c10d502f8a17c11f2c3f8c44cf0267c09a00e6603a483bd80f060efe43ba21dd564a430bd077fa1d95119c04ca74a107be1faeafe040e7a07d003ac81e810f34bea142170c62cbcd41d080800893f465ba3ffd7ede0664466f0f84d18dcb25242d2011d408ec0404040782cd9093010e20be48cb747ffa17900cd20c6e5fb2a10b80b348c1f79f10ace5f9e01d300f380f365ef10c2f47d543b3a196e8735074b0f97c78fc32dd0a98073803aa01ef41eecbe514673019c81a3c06aa06b701b700dda3f28032b21ba91bac8dd74376219d00cec0cee033c01b681b3c06e106bb81a39f30c1ef80e843eef468b21a310d1c8ce6033b019e00dda0d9e0376043540cacbf26195d05f242fc21624183e2cbe7e1a3f261f530cae82f9232dd1ffebf0e4366a1b391b3e8ce6033a033b80da206e503710f7b47e288ccf03208c250637417c9196e8fff43322323d0cd8441e7d9232de0be48cb74376a1bb91bbc8ce6033a019d81b1c06cd06df81b900dd206dd0369817c50be08cae4334019b4179cbef545f3818c0bf7417c91ffe90fb02fc231b90c2264920800893f4567217c97d508475023b023b80952075c02020203c0eb2874e5e66212600a9404ca1f5c2faf8195cbecd4376a377919cc0676067b01ae40da6043802cd22cd90c220c0f0bf10cb75f63233980d9a05f142f8219a1f53c1aa80da23ded074fa26d822a889bf027498c68374a375919cc0676036e01bb5efe419590dd286ea4673019d00d5406a8029981d4509d211544269026d80a4a3a7e099405d53e773e790fa3066d0cc906e946eb233980cec06dc7bf905f2465ba19590dd286ea46eb233980ce80676035281aa80db806ed069781aa01b1e06da06cf01b840be285f0592903e79551a3e825edba19740cd03cf845f38f37de7242b39147c0f4f4547826d809ea89bf0274814c83d8432dd0fb03e514673019c81a3c06a50355035b80da206dc03768f9680cac86ea46eb2375d0ce80676067701b681b3c06e106bb817c50be0b252185e8f84c7c68bdb80cc93dfc433b01ad81aec0dd606572f7a47bda0a3e7c1305f2465ba3ffd0d9a0dbf037201ba40be285f0432b232b90cda06680332237790cec06d31f1ca19140bf090fb0308831b93248876a0be48fff5e428323d0c0aef820be48cb747ffa1a941adc06d1036e01bb4147e3e09032b21ba91bac8dd7433a019d819dc06b5036d036780dc20d7702f8a17c164a43e130332219a479f08c6e45f38307c7404166a0be48cb747ffaf38d19bc0be7063721818165eaa97166d040042f92f7e07bf8867606bb03758195cbc8502fc2303c165eaa96166d0d9e0370817c57a1617c2127ebded065721ba91bac8674033b01aa033748d9e184f8a4e82f9232dd0c86064563470400553e8dea90934aa7c059b21061d0341001159c854a0547815147b5a8ce60339034780d5406dc03768f73154fa049a424caf7390f6487a9448b3d97986e0c3d9935c32dd0eda17984767af6c50dd48dd6433a019d80d500d8f036d036780dc205f142f82c9487a163db7432e8f37de7c417c9196e86645e71a2f9c0c8af3ce196e8656465721931850432dd0d9a06e9086a817c50be086564657219b40cd0066446ef21bc10cec0678033a81a44617a17984767a19340c8a734a08fa103a196e85941ec221b450da68ce6033b01b340dd20dde086a817c50be086564657219b40cd007be0cc907d81e54a1ba50dd48dd64376233980ce80676033c019c80d3206a5035501b280db806ed069781aa01b1e06da06cf01b840d1c05f142f8217800bd23d5c1eaaa39980e68074903a503bd81dee078303ba2c9487a943bfe085c25ac4222070ac088a078c039ab18b9ea401e300e6a0e96039b01e481d2e078d03c4ac9480f20859002c53d379e8383df80f7c040145f32f4e115fc0aff073b01cf01d5c075803e481e6564a43d370f8d3d360f3b05d354b30ebe1e9381d0c799a0be6432e2f4507a5a06226a2304a0432e22efc0faa85ba02c5398f856722b980aec07420200a128164a43d141e8b21128112c0e7e42e9816e80b20058a12f6a18f832e21999df8c100509408478023d03ad90ba6059002c508a790c7c17c9196e8fff4336bcac856721528151e05451e660f2d0798e05f25e6b0f3ad17ce074219290f3e079e63d5a196e8fff432e819a40c6031ba127e85f247ffa2f39303204b4063723038294c17c90bf0bce543a10c94879c6f37e0f488a3f61350cb747ffa197419bc4416127e85f2465ba3ffd0cc897634334812f0698c31ba0be48cb747ffa19a00cc88cde06372181418ae874264a50400449fa11d408ec04981d1f0400449fa17c9196e8a9e073781d4c0f4a87ae43b4a14c90a66891602072273d08fa0be70292a654424d424fd196e866d1e57a253c5eb417c9196e8fff4332219a4225e31ba0cac8cae464b019001efc0401456722f99790e899e04cf813400e68074a03c181dd11dcc877542228f23409ea8e1e470fa1bd41bdc3a57438a02add73242b390be48a8f02a283bb9695a1de21d7e3c800f2705f245f38325c183c3bdf783707d9056722f990cb8bc5a463f81d140f3c87a242228f1a80f588a8f04db0156814ae871a471b21bd41bdc070606ffb1c88567217c90c8a05f8432681ed50a8a05630274829bd1c6e871c437a837b81bfc0e0e639104014567217c917cc8cb75e0f22bf80b02073c07b781e651e7e97a21e1c03d390c86064502fc2325c0c9a066447afa1bb50a8a056302748174c19cc18db436681bd40be28e4e02f005c5856722a3c136c055a1e150463125d487064707a1bd40df00e1e038d01c61e10c37f91bfe8700437a837b80df00e2f071b01c4014ae84f5427485219dfb01d0c77f8f05e196e8c8f43322681837241005159c8be6432e218880c4a079d43d0a1114780689b602ad0a3d40a0c8713438a21bd41bdc06f4070f91068567217c91eac864502fc2193477b43d9e159c85f24547815141eacb4ad1ecf0ace4573015d80af0074305f3219710c46062503cea1e85088a12ea43832383930ce86f506f701c4c1c5c1013427a05128c0c8c6e865ba3ffd0cd00ccf0c070c6e82b1813a474b0636e0b062cbe6cfc626e0800841302088500839221c950dea0dee038083838319c127a1ffe8dbf031ca89e10ddc867406cb25b8858f8b2f8200a2b3917cc899e04cf813440ef087754249028d80ac60a6e4c3484f582b3217c91ffebb6d1dd1a15b40c72863a58430d46946b0b4ff4673018a00d7206e9111c23078183eee4a772005f051e901b350d9c8d9e4673019d00cec06ed036d03759dbfc1a901b2c06dd11870143831842cbd0b7c194e771805f146cf2e9e98c4c17c9196e85e202f18581519cc06b90374832b90cac864402df019b5dbcc32dd62ea8cae432101910655a199239a48611165f05f242f828f481b3c85f8433b01844c82425fc12ae85e512df040042f08160c0be286cd43672367919cc0674033b019c80d8206c406bb02ddc0b808b2f459b210480844103a17be85e90b6108ce02dc8e8f9d2e4235945528a7621a2128271543ffe769c849476953b38475f38c982502ed245674ed21da243af9da0412810e6004ae1c93b993875f01281159cb9271cc9a12b412bc095f02640e4740f0a39f40fa3076c439903a3c0e900765076b8e49dcfa436fd0dc48ce6067701b281acc1ea615bf04a14b710fff462bab55543b486da4317397687ffa18743c9cc340c664159969643ffe0acc8fff42de0ebb5185c061d0c3da1868185e061c03c903a5c0f1a0f1e077301cd80e6a0791074b01b450da6a3d2478fa33980cec06b0036681a401bbc05f15d390d2c10f208a7602a1814f80a80076651d383c5d1e2c849211fda24381c7eaca1037d063380e0812720800856642f9232dd75243ab342b402b580a86053e02a1015000e6a0e9603b32e9886f42963d02f8a17c146d28ce6069f81a8c0da20dce0376848290dc086e1433a019d81a5e06a2037283758757a865d0334019a446f80653427c819410a06911c45f38105826cc24fd0be48cb747ffa1991675a866d025b0194d7410323e0be48cb747ffaea6c0be285f04ea10ea8519cc0dbf0374818e90c72865646572333c183c060555870cb7436881bb40cc8866808fa23a5865ba1b351b3ea73d0673033b80da206ed037126f482b3217c9196e8fff432f043550f2286cd4367236791b3e85420673019d00cec0cee036881b941bac06e20657218e90c72860521f7067603210375865741ac11ace8ce6033c01b40ec7417c5613217c274d6486a0acc8fff4517814603c4c34790d2086914673019d80cf00dbf036981bc1d2dc3ffd0b6ce61a466ce7ae0b6ce8be0abce8060978e8ea0b7246361ffe85b61d2297d788b2918c825021c188b4c1a940d54c32e1ffe8b6e0b6830cc82502116847f28dfe48afa1bd40958444e099405b9056721479c6a4d4bc31d4159923de854118d0a1b55235c58a6731216ca1ffe8b6e0437b128849fae8c512ee095743482c2ed0cec0495033aaaa99d0b2c24dd0fc2f990cb885fe05ff018880c460624031281d080e860ebf03c201ef80bf20bf70a7225ec9d0e01b201b3cc2f20acc8cb743590367815be8cd617bd0566465ba1ac01b1c06cd495504a0444b84874229c12810b7210f35cab212b008b2e7460c5006080a0905f246078589832e23338f9dcaa54597c63242b3419440924049e42e5261dc380c24fd0acc8cb744bf0158417be85e40cc904a042ca0e7b873d6895f1cc9076e82502257873241daa73d23b7a66e4100209408ace42650e645095804b21ceb8e770159c879d42dd0147408b0e746159c8aef02a502a5c5dc01e76127e921604abae22c0f0a39b6739508e7438021be00e06093e424f21245a74c1f450908093e4380a1c110dea06fa071f8e6e817cc865c4311818900b74397542c61cff8200a2f9915fc0aff5d0b05664567229d815de057402a502a5c0a9005461cd3ae6a0734607b05cd20f4f82e7353982b321eb50f6c85543183399c45bb0116411ce8dff424202f3d1dece6611ece87935cca0f5683c821ec50f50b935730b38ff60d9078503a183afc0fb2e5ca159c851d08c7211681bfe986d0b5911650e490490048f2ee79c94239882b323ffd6dc0879543db2155009a638e05c9a013800c74911c46dfa13e519cc34fe223018e6080286f40392140e87bf0100509408ace45f32132872b08afe057f816040f8885ba02cea1c751c7cb94f437a81be015de0706039401c0011cc84b142608247c2e4ce4e572901f4609408dfe438021bd40df0070603819725825021c751c7e86f5037d01c180e085c9617cc865c4311817e417ee059002dd0a2d10dea0701039506661159c8fff4318b91f85f3219710c4628dd0fa321d542b3217c91ffeb8e04315018a009c81cd242fc2e498157c22470da705ce6a7738ef6b0d05f2465ba3ffd0bf09cd2555a86d1822b113682a502a5c31041005159c8be6457f02bfc0b00058103ac01f3017ec07c442dd016750e3a871e471fa1bd41bdc06fa152d2393c0e580704024201719127c8b8f42f402a5c0a90192a71c084e471c704a0437b237bd1bdc06f8070b0383c283412c60802881f5773a1bd908cc0bd730ff042e183623d48248b4b8849fa3ffd242c1038462b0255d1b7e85e502292a6897048134c3238e37a5c1204d309e3040042b323ffd20708c56026981550235a86e0420891dd88e9a38790e208711437a81be00df40706038001c1081fc1479a58ce2250b9805d002e882e78715684ee02340ab9d6a500be6432e2188c0c4807de43e8a16400b740445061f8c5692b4085e9046702f7d0f4285e4694504a04473aa99cbe7ce27c3c9c19c90cea8cef4673019d80cf00dbf06ef01b540c74b52f0c73056647ffad2b10a8234b459fba33980cec0cef435801b341b7e069006cb837780cf0063a431ca1b546a5e858e0d60958f1acd0cb747ffae1d16a50238102f8a17c1681605e502f48d69c0c72a244066f019911bbc8676033a8cfe109dc325362b5386a4ac8817c50be096d01573aa9f447f42ba25bf8b7df9c1eaae79bd08ece8200a2f99709a8afe057f816000e78077c03dc81f240f8cb85b1bd08ed785672d4dc707a07ce43e22147408b40b761c2725e88187e059e5376b75e9c0f0f1e8200a1281159cb8204224811281cce0e7e5c10ad4dc1d1c851d1c1e81cf9704e381e0e6d0fff5a988e0b154fa8672433aaca9519cc06760366836fc6fc68dde02f8a97040c748c4e675b37f11bf1adf7c19cc06d15797044505bb011c50e0086f8071f15489bd08732856721475c0e4cfdd2cbee0520be4b7a803c20dfa117ce0ede42de0e019573c15991ffeb4ac42a08d2d119cc0676035801b341b7e0dde02f8a18e569508582196e8fff5bf8aa9f50ce48ce7433aa33bd654a8ce6033a019d80cf006cd06df81b741bbc06d502f8218e95ff2744e55b22c9802f8a17c15744b08a4acd06e187ffaddedbbf4df846fc68ce603390cfe076f41b341b7edf821efcdf526fa217c608008dbf4370a5f3919cc06760201010d80da20d760881b26b9bdd817c50bc0df32196e8fff431d218e50cd2de9a17cc865c4311018900ccc07d6422d016e40b5c8721439121bd41bdc06f40383037fc47f88d2e0be48fff4366a36791b3e8ce6033b033b80ce406d106bb01b880bf08639460f83b7955ceaa7d0b3504450fa3049403c237a190ed232dd0cba0cde0f9b85f082eab7808200a2b3917cc899e026801cd01dee0783077fa1dd11dcc8775422d01470119c2d5b2a7f0400441f8460856721329a88c100509408ace4477811e01d6c874d474f213280a3a23f94e218936875f81d0dbbecdde049fc3df80fb2ddb644ea06395a9ab5d59b37ada69094204b602f30d9dc6d10da720f4c890e049f262fda08c1005159c8be65ba7a2bf80b0007c643ccadd510a38044305672132808b405b907ffa239d1bfe8dee0391016b50b58862602f00603831d43c79596eb75017f987c49a8036ef8200a2b3917ccb71744cf0267c09a00eff43ba2dc686e828a76054b8d2dc3c441281159c84ca028e811686e5484f5470f2387d0e208711437a837b80df006fa038301c500e0007040c3421415093c84c03e91056647732b2dd6e4036ef1114a3bf914fc1c4744870eee87ffa89d46a00063a477f218990d9410b860d804431dcd05bc1b6e8db50159cb6f342a5048d0159c84ca1b8583cd93bdc1e5a0fac845a1b83a24387ab410050940893e4380a1c090e0686f506f701be00de80706037e01c240e002ca2046fa12c508c4081f44dbae899b788da85b5c4b2dd55ce8cb747ffac3310ce486755952a33980cec06cd06df837780be2a5c1031d219a59d6c2b39152e05480f5b0ace5b530db506da68a76054b8da851e7ca2291f5f044369ab05665b67229f855ce9d703b770ace45f3219716d7092340311018900f3a87d64265011680b7210f346ffa1c011bdc06f8039101c0c0b5a85ae42e2093e8200a1281159c878943c8216e40994051d08122bb94208c0dff4380237b80df0070903818b289549c15990a80d2de17cc865c4311aff68567229d8152e054a1a5b87958b002cfd9b12424fd196e8fff59d6a19740cd2063a437021b890dc6983d433a033b80cf00cfe06cf81a145536d7da1ffe8681434221a1519cc0cee033c01bb41b3e06e356130e1e4388a1bd40df406f4038301c115e343ffd19fe86804673019d00d9a0dbf03772b0982f9232dd1ffe85f14c0701b350d9c8d9e46cfa1b410c7486394673019d00cec0cee033c019c819fe0d1e034c81a940d540d5e036881b700dda0cfe068701a4c1a5e06a8035701a740d580dd603420359c5ff235df1b20a8e943e6886644302819b0329c1001127e856642f9232dd6c221f34433222f9c181c0605066f019b019be23ac1b10212846c4884b5022602b7d081cb5e202a22d790147c05364212010842354100108d288d6441f8461849fa159912aeb5f651db01174139e3615056fa14d4615a15660acc8ad61af2ad78029441001127e856642f9232dd1ffe865d06270333c0cd40630430803078476235f504abad7d908ba04bd04bb0103915beb5e5453b828fc0a508413475b358808010400449fa15990942096f42260103909b035e41af402b7d0a5217090ac5056642b40d788147c62c6080084204b6d05665232a29dc51fc1001127eb5d90207223fd12cc5d1208008402020a8d610234cd6a9127e8cb742f10178c6b762278433221b351b3eb2e2066f0337c19cc0cee13f4019c819fe0d1e034a81a106ad0895751db025fd08bad6120800893f4376a1bc119cc0678033f01a040d9a069102f828a496b2a09575ab4212f8082447c26b5035976ad135976b470dbf43712339819dc89ba1ffe85f14c0701b350d9c863a4673019d00dda06c41abf88c08f9a4d6284fd00fff42f8a17c10bc6160545bba33980d848dbf033b08ed431cc17884fd017c608d2b0ae08d5042e183625ab82002103908c08412020a88d68200232dd1ffe85e202f8a60380d9a86ce46cf218e90c728ce6033a019d8189c0ccf036881ad40d880d76119122dfd08242c3e196e8fff5aa6233980dda355b42f1017c5301c06ce431d219d0199e64666aae86e24c07233b9137c17c91ffe863a431ca89e10d9c9f37433a018180c0aaeda19bc18e6196e8fff4361836fc6a88863a42f10333c2e0c17c91ffe86c3036c836fc0c748c574302818182e1417846a5017c66a3485e1696f056642a1b4b782e68d4b169fe996a551d15fa153eb52c82f9232dd441c3ffe0b9a3502114134ff9a6c063a82f9232dd1ffe86cd46cfa339819dc06d1037681b880c74a20e0c7308ae02c9881f87ffa17c5301c06cd431d218e519cc06d10376b085856722f990cb8862503eb21e8508b410f34467037f95ab606f50507a1c580ae0bbba0bc2180e448904ee69c305f247ffa17c10be285e202f18c1dd2c0a8ce6035c81b641b7e063a431ca315d44f08be7030301bb9165e867406b7aa978200a128111ce904606ff2207d0dea048231bf306b42e68c3310ce486755952a33980cec06cd476b2ff90c730e3f4b62b4b98217011100f26a59e60d7056642b7048691a3c86904673019d81a6e0dbf033a81b4da624184029acd30c65bcd3043c9c75b9199e32ba1ffe91ef031d2d2f13ba0ab9e0be489e75015152591e0093e848faee798392c23d452c5e7e0cea06d369550aaf477d054a61370cb7595b8caf8332419148aac19c80da211ef67ef15fd0b59056642a08c685452c962948d791ef856722f990cb8b3ef1a050d0e96876344a03e8ad20869140622031281998199c0743075f81f790f3a8793428e811140bb005ba684b0fff48f7a30dc68f086d149138179419cc61da1ffe85d1086e230bc0c3405f04369a73490cec06906585056647ffa47bd186e06190368a489c39a48ce60c3b215800bc2093f42b323ffd0a8211ef461b818640da286d24369a1b5519cc0674033b019e00d0c0d16069b81a840d5a06b006c7036fc0d000696034d0373c1bce069006ef033bc15be89574b14a5aa82f9232dd1ffe86cd46cfa339819dc06d1037688abd0dc4066443070317c4b5a17e20ba0cb6a0accb2e219748cfd8680207d1456722f990cb8b41d42e6018880c4a0666066701d0c1d7e079d42dd0147468402723438f2a9151bdc04585d75042e02228c1ac3c9c32dd1ffe85f05961019910dda8ce606df818e50c7492274627aae78250219710aa005520797a8aa83d34d0142b341599185c32e219fb0d00d0ba20543458b056659fd2174054fa05f051a28ae8945d4853d618f07d158e481e4d2c52c1ae196e8672433aa33980cec0dbf06ef32db849fa1599196e8fff59eb8cf25185c122f46dfa8d2819cc06ed03322317c0ac033d842e8817b067b630b2308d0fff42f2831599a14ca21935c174065b432e2090b048bd0be08dbf4370a8d2819cc0676033901a3054fac22a0acc8fff59aa8ce9c65ea32241573a17846770854311cc218740c3432ed491382b3c6732c9ae1ffeb3ae42f48581519cc0dbf031c248bd244e8c3762b532fb668533a805e7217c11b1e86740d9d1d122c0b093f42b3232dd1ffe862809138c9ad67328abf02b0019910de086780348b1ec82f92cdc4671e05f051e901b352b2285f8467309fd59bec3ffd67141216031cacb08c1ec10010be4b37d59612347d0d208674033b01a000d4806d302fc218399b9c10010be48cb74332273490ddc860e033a01a000d480510441f88bf849fa17c9196e84a119afa33980d9a0dbf02f8248bd097c05ea0332273490ddc860e033a01a90288417c9196e86d10376837982c0a05f84332217c1479856460be48cb747ffa1744173c05ec19120cbec66848628062b061215ff68ce6036881bb41bcc05f851e606648200224fd0acc8cb747ffacc5519cc0672068f01a540d4606bd06e701bb41bcc095743322317c0c708671437021b85308c8674033b01a880d80068c02d08cc6912ec08be02072114461a005a9420c810600a088ad6125d05f244bfa144109140612193f040042f9232dd1ffe8d7f06df861210c70863a4bd80317c244e978d43322180c0ddc8dde42d4a19d00cec0451034b019d4081c8489045f097f82b322afc0ac0178d0bb1a3398c24432dd1ffe86b046b32339819dc06ed037117a6849fa15996168b2d3242d0cb7468f21a4519cc067806df81bc196dc32dd0d9a8d9f4673033b80dda06e219588664996030f58bd0a43710da2a3d2467301ac195bc15991ffe8d1e4348233980cec06a1035801b341b7e06d3056fa96f40c70a5dc050b88f28c45424fd0bd4c7b2323091af54fb093f47ffa4371185e061a18560c2551e9424fd0acc8cb742f321e882b32158050f415991ffe8a2e062f863982b3232dd1ffe865d0336018e518dc8a2f18af093f42f9232dd1ffe86724673a19d519cc0674033b01ae40d9a06d906df835bc0d200dde02f8a17c118dc86690332217a812ae85e5062ba2f9c0c0c2a97165f056647ffa18e51b7e86e143712603919cc06760677019c81aec0d9f02f82c9b50a8205431937ac94d64e6078454fb040042f9215f00afa2cbe0ee4078e64d92296458d16290f27056647ffac7ad14ec056d056b015040a860a7f029e8c8540be285f05924a30b80c728dbf4370a33980cec0d6e06bb0c9400f26b2510fbd05e42fd70c3f0fa3040042f92166962323234420402fb858fc2f990bfc0bfe03a183afc0f0807ca03c9a1f791ece8f56591a01f450ca205d6091a047790e5aa6b9437a81bd0c6c4c888646230f545ff0fff51a505aa131b81524031ca33980cfc06a1035c861f5623223c661eb093f4250aa9e8200217c964302292129808bfd081005f505f70948129dc3ffd0c300c36624b05f247ffa1b351b3c8d9f4673019d819dc06d10376835d80db006e2031ca18e1185c06021900a17d8623230fa0f0805f2587a817e10c1c07d145f3219711ffe86230312819980f2695b107b3a97b1088a0c56031485e08455e1e86553c255e618e315818c581f450f9407840200a2b3917ccb1a118e98c751133c099f0773262140f108a96061f817580a3c27234c5e84f587bf31d082f9232dd635c3ffe639c9230159d0f9603ec83afc0f26b1c7461f87de8975118c822281d0c0acc8be6432e23ffd0c440623031201f790b7405d602c804ba02b40a7be43eb21170119c05e903d0a17c1145c17e5462b063898cfa1b3519cc06d103768437062ea8c6e465721814199e05f8464b866498ba2c6011e9424fd0be285f042f48c6650942c5be196eb1911836a345919cc06d10bb1a19b58bac32dd0d20998d433b019b40da6c5d60dd2991b61ad0cb74366a367919cc06760376837580cc8866d0cad056647ffa146062e8959e0368a1b4d19cc0676068b01a41836c437032b415991ffe84ee028c047bd835c24fd0acc8cb747ffaaa00554284bc0673012652c0a868c433b01ac81b3c05f1466b019a415be8c6e428c030b80fa285d34f7d04005895a34791a3e86904673019d00cec0d16035a01ae40d9a2aa10344835581ade0675024d21265623205f142f82c4f061ea0b3642cd21060084c103a080085f2465ba1330099c04050204017d417dc0b1f02cc22df80b12978d4338019b40a64123661b8311903c2312282b323ffd0a30c3220acc8fff428ca57182f923ffd622a30f502f822cd90b348c6e430331048200217c90af8057d0b31056642f9232dd1ffeb0f5059b216690c728c6e451781818620805f15836a16900cd21f2f1a2f04004366a1b391b3caa870673019d00cec0672035a81a300934aa7c020c0589987923ffd186c0618492f05f2465ba2cd90b348c1f1873233780c6086dc4673034580d9ac1b6080085f242f828f4839a086cd42fc2109819cc0b0e23730d7646bba19d819dc0d9e0346b0be86eb21bb10cec067806cf01a3985f41001082204140b530ce655431dd061950a3e0a630fff45b701879836436fd0dc286e24673019d819dc0d1e03460367c60da17c254fac1b6179c2f7a1a3c86904673019d81a2c06750b14849a84aba2afc56fc1285556c100109b099513aa5041108ab0a3f149f05f2465ba17e10da286d34673019d80d9a0dde02f8a17984e9019920c861992096817c61ffe87cd430e07c382652a9c8ca28400849fa17900bca1cd242f50957860f05f88673019d80ce4162955530cb7583921974474a9ef8301d05665836a14f414fe8bfe60fc3ffe196e8fff51d288d610cc88c4f03172ac38366a367d19cc0cee0371018e546b018ea0be48fff5141017c146145816196ea2c54b1e875b94e7a7dee47ec24fe09dc2cb742e601ef80f0807d8173081f640acc878517f4a29d80a840541053f014f01dbcb00203ef23d9d0e86302e075f83d59159cb03e457b02b98319c8706470721bd41bdc072a039681c7017cc8fff4318812480ca2053a55af219690c2c06480c430492032882f991ffe863102fc82fdc121c0649024e21c110e0a86fa06fb0395c1cbc74021d7e0f56580c83e5817cc865c4311818900b2004014222016e831aa23d84380a1c110dea06fa0392038fc5d1016ca159c8af60573063390e0c8e0e437a837b80e5a071c03948100517ccb007457f8160409240651172d049203288ad255942852a0cb104a0432e215400aa2055203d32bfd47af46118245461220be48cb74b050fff83122f1995a787c282c521ac8200a2f9915fc0aff03ccabe0c3e342f990cb88622031291dc8200224fd159c85f2465ba56785d602e6d04aba12e80f3aaf9c17da0be005f70865d179082f7d12fc1a33433b019d41a1e069d06bb01b080d8a06c6036981ba01bac09e744f3269350c2604e5027101390081c8419026b040d41e9e876c439f01d681eec07b042a42d51933ba17a817be85bc5ed7056642f9232dd5f5c19e2432eaec18200217c91ffe8be71018233980ce406bd02d08bd790acc8fff42f60bc844cee856117a3818b831cc1005159c8be642ca0bc6115fc0aff039e01d600f722f8651140bd4c5d46051d02dd03b5d1e7e84ca022202338442c16760f8caf80076ba2b390a3a044454b30400449fa17c9173c2f6b05efa17a80978097e133baba405d081a3344f3a2799125c86760417819d41a1e06d33927056642f923ffd0bd82f21133ba61180ac20639431d2ba403f068c0e13cf0bdf4b02ab3010c520676110621a7413ce89e6420b01394207415990be48fff579da17b05e42267742b086c105e8e063943172ebe82f923ffd1b7e86e14d87233980cec062e06f301a740ce2861213cd0400449fa3ffd17be85ea025e025f84cee99e25742018a43466a0304497218e90cec0ce6037021a740d7a067404f3a168419fc082f0229a20c82b3232dd1ffe865d0334833585566116c0c7517840fad0ace428e897b11efc074302dd02f990cb8aea3177f016400c460624075f81e85119c05b2439221c950dea0dee06ff01bd83212239a0dea0dfe08e50ace45730132409408590177503afc0962aa450707216751bdc058c07170bb9d08c80be6432e2188c0c4a5d9208780440075f81005203812820e0caec9437a822b81bfc239e0b740590175c8bb5c0b3a8e3e5522a1be008b044da09408be647ffa18c4162e058c1764812c508b008e7438021be01c7c2ebb167f040143832383d0dea06f806ff037bc5d0c239a0ac205ea0d82017e1365812000da30bf70c41071423b904a04395239590dea06f8038301c000962845811cf0cb747ffab8242a0689e74673013541b7e2030031ca18e92070062a5d17056647ffa2afc5d2e26774d820317c0c728dbf4d872339809c48abe196e865d0d19a67890cec04e2034e89e6869ba1a7519cc0676166021ad8e692337cd07c163420f4119031c2167608c8207e0b7416760acc8fff468b2345d0d18868d4673019d00cec0cee033901b441a5e06ae035901b843466069e056fa18e513ce98cb0c4890a987ffa34790d228ce6033c036fc0de006395669063a85672147408b01416127e85664250812c85a888a7602b4015080a820a7e029e01281159c865c57012b8245c8285dd05df01d040ebc078303e481f710edc87aa43248243809940b8e47272b898727cb8fd0e94b73e1d7e2e36171cab8850f84ae370f4d07714767a192571a41ee45c423b5e09408ace432e2b8890aa00552039d01da90f4c890e0265014b10e348e36437a837b80de8070257b70ede425022b3917cc865c43ef2acd517fe063d031f031fc0e8a05fa02fe01eb10f6aab5e04870b6590dea0706071b812c50ac8091e0a710d37434ea33980cec06d1037681b8490541f645bee2dcf16f3074d50ed08f5e03da839b80f4886495af30401425022b3911de0478023c81d8d0ea0874843a6a15680c92052c471b237b80e0404ca093904a0432e2b73c5bba855002a8815480f84ab500ed50401425022f995b9c8afe039e01f391e9c8ed74324824385ac08e4e557d0e4f96a28765876f2b7290fbc86491ead074316e3a19443ef43d59080284a0456722f990cb886230312817e417ee07de43ceaad78121c055a16cb21bd40de8070616c8212c50e04870542b2024781bdc0df612f1a38d81cbc09bf02972196109a404dd02bd013c9103ead7e069ba1a75085407a14673019d84bce97b846cf017a4bb4c3ffd0c620701039501cb45b087402080284a0456721bd00e0c0e371547a12c50ac8091e029d273f16bfc12810938893e448f0406ca9f410a040fc10050de80716040fa275c28941281159c8f2e43d221568121c2d68437a81c040e34052c4290a1c610df00e0f0258a6338e7cc12810e0c0e2f0258a63380a42091f0c8f052c8200a2f990b020f4e44870b8f8389a1c510dea0dee0383037fd45e417c918ae85f8489a06d9856723e790f349d1603d021f100b7208ce02650743537fea3f81bfd2b080f11159e0e88016f00acc8cb747ffab3710cec0675034501a300d300d36034e81aa40d6c0d76036301b4c0dcc0dd604f3a279938ce2cff031d236fd0dc086e24673019d019dc0d1e06af01bb42a06069306b30b41017bead19432e81560fecc15990be48cb74332219b40ce00adf42aa8b4390ca88608191f2d0b502f0a9e02e9417c90bf099580309813900b32277b0ba5093f42f6025b80bcc05e54f0f0400449fa17c9196e8fff4607017e10c24203043080138809ca04e40673018e5081c8d1e069f81af42a0606e0420b01064105e0674034981b000db42ce04334825b8e194159912de855812e70c5787ffa1ac81b2e06e106ef018e50c74acbd166923399662c17c9196e8d3710180279d181c2cc7432e8337c19bc1b2c3f070cb74ff906649661896e05efc24fd0acca5ba196f093f4b02a25f8d19c1599196e8fff431502ab82b7c1992080085f256572265c0998077903c0013c95622aff20acc8cb756468b248594a8cbe033081f050a84af160accac8e42a107de845ba1dd83832383d0dea06f80380837bc2a7c12760d9a0dbf57950d1e4348233980cec0dbf0369abcb82b3243551f6e85422b3d2abd574f0ace55ca8b21914ec0a9715cc8b2115d3c3afc0ba8b1fa0acc8cb7465f019840ed28541578b2c4a563ba2ed80f0407bd03e401f6961041ef80accaba7453f014f00fb20785025022b390cb8ac5e1610a15440aa407a647af2ad250ca20492071ba1bd40e02072d0a9da2bd8c4f42f990cb88bff031e818f80cca074502fe01eb10f6aac3815af012482a7687044382a1be81bec0e57072f1d0782b32ae6458782c3f16210b0851efe2c390ee10566477b0b0e43b2c15990a982c390ed5056643de01db90a82ae9e0fb2056645f32197158468600031e818f818fc0c7f033281d141efe07da15af0ae9d14fc053c03d621ed50924ad960f0a0f7e58410f9615daa1f600acc87be15d3a29f80a782bf155fe02b3917cc874302fc82fdc1ece8f564324824380ca2049215962ad78156c049c4ca021c050e0a84d2037a837d809e48e37072f026fc0cb08ae70a750cb747ffa34dd0d3a8ce6033b036780dc205f142f8295c831d4af690dc2980e433b017801aec07d1459b216080e860f564324824380b908e4e4727a1bd41bdc06f4038301c08319c23ea127d0cb747ffa18e50c74abcd4368a1b4d47a48ce6033b033780d9a0dde2f0f05bc03e8aaf200be2aba20be106cd4d032ba48c672a8f82f923ffd315886b043592359919cc0676067701b443434069d0371080b02fc4a044870c1b102e14159957322baa43b4a1504315886b04359233980cec06725553056655d3a150476f456780be2ab9e0be105f2556cab3e865ba3ffd0c74866945b50cb747ffa8a584ceeaab52c0b056643b6a43550a82567a127e8566425081290094a04b2155ea29d80a820a7e029e03afc0ba82b11076f212810cb8ab7742ee81778177c0f6643d521944092405ca4324824380e509e65171d0be6432e2ad6117fe0600031e818f818fc0c7f033281d140f5887b555af0ad6456b4049203e9a24380938870148e521bd40b240728172d0ace457b063392fb21962568e17ca0bc68cd20940865c55840acd50aa0055102a903d790f4c86490487014b10e3486f5071b81944092414e2567a86cd46cfaab6419cc0cee036881bb40dc422540bf105f242f8a17c10bcc22da4c1eaabd917ceab7617cc85fe03a1817e417ee0f6747ab21924121c04a0456723ffd0c6206510249066dc09388701438221c150dea06fa06fb01c181c5e0e3712f1a395c1cbc04b144df8196554e884f24310a2bb8ca0c3ffd1a6e869d4673019d80dda0d9e03708970431cc100509408be644cf013440e680ef703bc23bb90c92090e0296a1c691c6c86f506f701c180e04aab21ffeaac34317018e50dc086e14c07219d00cec05e502f181ad40d3a0d761572019710ccc0cce4f6f040042f922cd90b3485894309810642794ab640be285f042f1aad182f923ffd1b3c8d9f433b033b81aec06e24597040042f928b691b7e86e14673019d81adc069d06bb02cd90b3486090c248b1f82f923ffd447005f8431ca4644368c32dd1ffe959e02f8a17c10bcc22c6533ba339819bc438a0acc8fff4567873300c729cec0c7504b254f118ce0258a247824e410010d18069d024d2126513ce89e644179920849fa34580d9a552a08d004b2548905ba2b2504be0be111bb0879a16e4f33c100108442c7e080084140b1304b1424f224f9091c467237ec1006448c10021c3c8710437a81be00e0c0700305b06cd46cf233980cec0672068f01a3114a424fd12fc097739a1116e08010400424ca2cd9084c646a54888c2e03ee8a9c83e8c2b39151ca9460f082a4702b32a9ad0a8207de461f879383ef230fc54c01e4e2f48883208028ace428e8239d11cc88ae0231081f9335099742c52159e07bf01f65527ca1d425042dd80b3a871d471f21bd40df007060380183182b20124ccd3c9edd0bca28ad05efa9dec17ac99e2545a86ca82b32150d46c4a32825042b3951f28a760577815e00ae229e142170a7bc0fbc8a9602a482a38500607934200215990be48cb7550da2fbc18ec0c77031e03d5d0f6888f702aa829391a9e86a84673019d00ce4068803550345c0d3806b10c6f0965856fc15990be48fff54c5056784cd4265d1502096780f60969c14568a0e40c72863a545d82f7d0bcc26774fc1a2af8181c1a114303040142b3210f0088029f0439d01d581dee07b903d32a551103e8555037a2a0bc0dea0f7742c8016e80e3a8fba5272a55e080085f247ffa19480ba229e3146c2265c099829a342782187538041f49088a9b9253be85d3536704a042b322b390fa40efe03e201f400e7c075a07bb01df851b007d4454b01524151c0f1f47a7a1ec14cd4265d047b815542c52159e141783e7921e68dfe437a81c1809628bd702330979d0910092e468b21a3519cc0cee036881a7823de616a080085f247ffaa6410ba229a944cb813300f0c2702534705f2465baa36118ec0c77065fa8ef820021599159c85f244cb81338080a040803b922a3c0eec88f702aa814950d508674067b8345c0d9c9c325228298b056721e4d152c1f7a52d6840042b322b390be4899702660133817dc0f0f42a482a380eec8eef42aa864391a9e86a84673019d00d540dce034e01ac40d9c04f0456fa2af82ec60c9e02f8a125829a499a84cba16290acf0a56108028566456722f9915fe07b903e481f390a920a8e07a723d7d0aaa282f51032951056721f79151c3d9e159c87c245470f5e8200a1599159ca930149ca1ce81dee07c25391a15240b742218038ea38f90f4c86f5037c015540de8070014178207d11ce88af1eef05664567219710ccc07de53dba1524505e85551ead0401425021599159c88ef023c011e80ec6854902dd09c8d0b200750438ea1c791c7c8555037a837b80df0282f03940393c0e000eb645cb2239d195e895e159c85f2465ba2fbc18ec0c77031e01d100ec00f0e03e003e5c1f6c0fbe454b01524151c079447aba1ed131ea0fae53912162816ec16364457906482b32a05d0a7a07dd51d7058c048781374115c041e48b0850982e881955324c99550dd328e75401aa3610ba61dfa17cc865c54610188c0ccc0cce03a183afc0fa2a7f602dd09c8d0b20071d437aa8b4865ba1744519a86cd539e833982ec6183d036881bb42f429bd2196e85d1140226ec838ea38f90dea06f8038301c00096292ea43ff07841335099742c52159e145707d189751d0d865ba96e119bc06ca533ba7fc919cc80c2094087060392012c517ae046616cf0f7e515705e514200bdf943801f6417cc865c544f817f817fc06220311818900e860ebf47b3056645f3232dd0cb885e505efaa10123de86d1436921b5119cc067406770a07d1aac0d9606a702b3c0aaa0bd6451f019b433200623031201e850b740590046715a08200a128117cc8afe02c001cf00eb007c6459f22dd80e3a86f5038301c900962846605eb85b183ec824fd0acc8cb747ffa9edd0bca0bdf5420247bd186e06d1436921b5119cc06740677019e41a2c0d2e069b8a07d0d120d5606a702b3c096a096702aa82ab80ab0092e451f099dd4bae866d12e9a160817cc85fe05ff01d0c1d7e190942dd016400de891cf0b390cb747ffaa0e40c74863943148337933bc10010dc28676034e82799311a84e4027186c39135e103a0acc85f2465ba179417bea81f467301b4432a891ef032e82af82d38118a4d82013902fc41599196e8fff435802b7d0ce026774314a8169407281087ffa36fc0c74863848f7a45992dc43df80fb2a00a0acc85cc1401a150c0ba60cb743e901df84e5e2721432ea74882e9983282b3232dd4e568cbf032e89d300f0827e542a0829fc0fa2a7f44222879386f323cc856722f990bfc0bfe03a183afc0fbc8f6743c9a3d590ca2051e4d7706cd45bba3398360c9f150d9a8d9f43682339819dc0678033901b440dda06e206b3861e00acc8be6432e21f450c46062503a183afc0fbc8f6743c9a56c4088a17821357a1e85137e05600cada2af8a9209ec84f6e85e505efa17a40fa28be6432e2188c0c4807934222816e8accc2f990bfc0bfe03a183afd1e3c24fd0acc8fff532e858a44ef60bdf425a025b80bca279446730353c0d600dbf03720857815be863948f7a30dc0da686d4433b033b81bbc0d4e12e681f794bfe8fa60d3206d108f785a704f0e0cb747ffa18e54f0c0c5f066f818b809d0462a399886260be48cb747ffa18e50c748cdf0fc1a8605181c0676034e991c8200224fd0acc8cb747ffa19c019bc27604673034581a5c0d370358036fc15be863944b381554155c11ef461b824b90da4a5d7433a010080d1212360800893f42b323ffd0d1006d108f7818e50dc286e2433b033b80d18069d06b30279915be8967049721094246c15990ba2054303c2024fd0acc8cb7539e817c10be2a2c54338025b821b891f115bf0cb747ffa1b351b3c8d9f4673019d819dc06d106eb01b8821b806564336063987ffa18744cd4265e47e726cf03c201f740fbc85d11390a60f409dc9bee0b748f9216ec5c2a0acc8cb742e88150c307a2715137621b3519cc06d103768437137a41001080a04081385817c52ec68ce6067b0345808745d9e0d9a8d9e4673019d80d10067c034601234087412660c3a04f1469ba1a7519cc067606cf1d8e865ba9bb10d9a8ce6036881bb430f623a50cc906ca4b710b7602c5011680b4090644afd871d82b3232dd0ba205430c1e817c54b7a85e62443056642f9232dd17de0c76063b83ef90f2885d102a1819550dd28dd64376233980cec06780339036780d1c16292ecf0652135381f740acc8be642ff02ff80e860ebf03c201f451ece86511354a2b39088a051e1357a27584d6e8649032ca1cb547781cba080284a04567298ac103e858c08f92990438ec128113dc8e1e437a81c181c6e64c24d3a85410f2704a0456722f990cb8863d031f031fc0e8a0761130307b5933481e140b7825ff075f8100509408793532e858a42b3c267742f302f7d0bd2074303e8a3d591ece86490328819650e5a872e437a81be80de80706071b838fc321204b148f92124c31ca858c12c2a10b040fc32dd1ffe86644376a377919cc067606df81b4c23de2030031d273cce69461e4a92415990a4408f702aa81e140fa285bc03c9a98650bcc264d4b14a19c919ce86754677a33980ce80676033c01ac00d9a0dbf06cb01a401bbc06d508f7a5c787cb03afc0e8604a0456722f990bf20f674328898ac3212263b437a81c181c5e0e370258a148130042b390e180713038e81cb40cb48aee02bd047c90b14058c03eb226f82026969c492411ef825022b390de886f646f7a1be50dea0dee037c01be80e5a071c070781c640cb484b1429002b9cbe941599196e86644376a377919cc0676069b8353c0d6006e4033a81a9815be9629051f89661149c89ae0c8d06594396a1bd40e0c0e370258a1590be94100509408be6457f816040e78075807a723d7d0c920651032ca1cb50dea07060394012c509262e5a2b2c16c617cc85fe05ff01d0d2eec35d859b412810e0c070a026104b1825022b390e0c0e370258a159029d43afd1efc17c91ffe86384306063a8caa8dbf82002103909b4042509e10400420101069091a89de0a6505a10b510566465ba19910c8c0abe051f8a4e87ffa18e90c72a16352dc017945efc32dd0be285f042f315b682e884370474a8b1612dc15be2ec70cb7466f0bd68200223594b34844c0211840e849fa1599196ea4a3093506020c7104440bcd07668200224fd0acc8cb74567833580cc88bce42f50960912ec2593125d0fff5215095cd0c3c1f461ffe8b6f08d504f04b0305258e210103909ac13c24b1e8523023e8662c278410011ffe848142aca1008105e0c560c45a11810a1818e20cb28b974c3b872d820021599196e8adf44bfa33580912048a033221039193e18cb0338a13c1244e13a2495c919e0cd258164a06253012a5a1b350d9c8d9e46cfa33980ce806760677019c81adc06d1068701a301aec06840235223594aa0255a43bc99188200224fd0acc8957523b025d839a0892f453f81054240c1001127e84a412902102118a41001127e85f042f8a950d094825204204245c849fa32dd4a76877904a781984323099530da5093f44aba12f808d48681434121a0d19cc0674033b01a21288c3ffd1a3c8d1f4673019d00d020d8e0366836fc1b2c046a446b217c10be2a29a11870638849fa12844a2005f042f8a12d811ac8681434121a0d19cc0674033b01a201a3c0d6e4965093f42b321b351b3c8d9f4673019d819dc0688034601a1011ac896632270400449fa15990be4a4b844cb81330099a0779020281020499486cd4367236791b3e8ce6033a019d819dc0688068f01aa81adc0dce03768379819fc06a20346035d80d08046a446b293790942047c3227093f42b3232dd1ffe89574c83012f8097a0976064f87341163e0ad602cc2160c08aaa3b80280a19910c6419c6127e8cb742f8254902d508ce60340811a9097c0957468fa66350ce80cde033801a000d480a1e08c3093f465ba9171129e066108ba9918868701ad40d180d76490907dd03a101e1049401f4617bc8adf466b0bce849fa1599196e907e425a0259c48bc2f7a1ffe8b6e061b018600ba02462075f01ef80f9419184368a1b490da6a3d24673019d00cec0686068b01ad00d7206cd0344835bc0d200dde02f8a91a80800893f42b3291d9094205e5025a05d9d125e853d0246a1008084c05890b310400449fa159912ae84bc024ca24bd14fe0481420101060163e1662127e8cb74a9215ee83c9a110c76f424fd12cc04b50a510f8e07cfa435523c4646215be867017ad0400449fa32dd1ffe977d4c8c21b450da486d3436aa547c19cc0674033b019e00d020d8e036681b641b7e0d96036e81a4019de08d6521aa1284097c045d022f017c117be840e42e688a6831980bce431c21974318424fd196e8fff44aba12d8113e0bdf518702f590c70865d18af0566426201314098c24041207890851dbe84430f29093f520d01e300f220735074b058992034905c482c84431d1f04430e63240d4369a19d80d20044303b481db490d41dc908861d920800a4064bcd26461080c040908668ed6878fa1e38c8c43ffd186e0619030f01f480e7a077e03aca1e58c88040182dc23ef82f1234584671d0d837a81bd11f5412652ece04bc12af056647ffa14602d388ae20b20058a0b39068e4657219e037646458200c1971199c074203a1a3e382dc0164059fc3af843e41f5a152e054a0f2b0be6432e218880c460624066705e143eb41279127c891f0248998f8bcd0111078fc1b450da68ce6033b01b340d2060720be4860c2f0705f2430101810280c86383eb410010be48fff44cb81334080a44ce090c04842db9062a19af1833097306f5037d01bd00e2255161ffe862a318523b4127f0dde44f1097604bb8653c235410012c0010a942792105846b410010acc98c04b0008b24e8c417643b341764399417c9196e8fff431d218e50cd20c4e0667817c50bf08d9e460f019d91a648e0447208dbf43712603919cc0cee02f2a26e865ba3ffd0c7486394627888e10c5c06644376a377919cc0676037201ba40da643ee196e8fff432e818a4304418ea127e85f2465ba3ffd0dc286e24c07260f50cec0cee0334037581b3e065342f821941097c0c5e03090510849fa32dd1ffe8d8e0366836fc0be285f0431d218e50cd20cde05e721991094219530ddd05d50ed905f2465ba1b440dda22784905019911b3c9f374336019d80c0a0dd60ca712ea11cf0dbf43712339819dc0d9f2d5105f2465ba3ffd450405f04b54233980d720dbf059b216690c728586060f83378e6942ebc0bac1db21ffe85f14c0701b350d9c8d9e431d218e519cc0674033b01b040da206ed035a81b101aec0b770200217c9196e8fff487088c080bf0862e0332218a4199e0b7f42e0a1060587c1001127e844c04b301039084624be127e8cb7466f012f85eb433980d720dbf02cd22cd90c728c1f02c3223882f9218180c0a2dfe0800893f465ba3ffd45d4865d0334817980c7486e04370a60f50ce80676025e034380d180d760497a2cd9083012060800893f516d236fd0dc28ce6033b01a202c0a868c06bb012840968059a4497a1098246c24fd196e8fff431ca891019bc06644376a1bb919cc067406c703658179c84a117ad0b364303063a8279214f0084813a20dda768a0be48fff4ec7233981b7e06e9031d218e5195c865643028307911c4307c2cd456780be09d8e5122a750819cc203033c522af491390e382b3232dd0dda17b842b0066484db0a5682f9232dd1ffea23202f2018e90c728c4f05a70235942ac1a0631c01726127e889f0cb90957849fa32dd096c0b4e44910cb7432e9ef8849fa5698ad5c24fd196e8fff42f8a17c10bc405e30b02a33980d020dbf0235218e5097c0cde0cc6895787ffa1b351b3c8d9f4673019d819dc06d106bb01b88872432dd0be295b70be10dbf43712603919cc0cee02f10178c1b3e5a8e0800893f4a8f8897c241486ed46ef21bc119cc0676033c01a040cea06912a290400449fa36fd0dc68ce6033c019c81a3c5482171e8b56171d10730b3505f2465ba3ffd0c74863943170307c0cc8859a4334835d923b017c60cd22f3a0cec860608685dba3b2a17c60be48cb747ffa18e90c72981b0314888e10c5c0c1f033226818c92417c9196e85f84e6921b4519bc5f420800893f46dfa1b8d19cc06780339034780d0a880609dc87de196e8fff4e8c0881d3a200ce610dd823594060063a431ca313c0c520b4e0e69233785efc164408c8413e209a239a159c87d143ef22a5c0a3a044402dd15958627818a4901c3ffd318618ea1ffe863a4c5d05a98200224fd0ce40d1e0b000744011aca1f908d5046611cd0400449fa61ac318088d64c660227c8f243ffd0b4405d510f0a187817cc865c45ff018880c460624075f81ef80f9407d82f0b0957466b025f856fc17c90f86107e4b1285f88f9d21f6042f2858a43790ace455b812110dec32dd0cc88c574376a339836cc1599196e8fff431d236fd0dc48ce6067701bb41acc21c5432e82af815bea18942aa960582b3232dd0cc88556032182b7d3172855e2ec70bcf09730ebf435f0dbf4370a33980cec0672034e8279d38ce279a2214633a231c8a0e4bc40dff83c2811110d6468cd0c0c2b3917cc8fff4318814740994045a05bb046391bfc8dff438021bd41bdc06f8037a01c180e280703071f039582b92859d42d0215d0152e06150f09062082c8016e02cec2f990cb88622031181890bc2c24fd0acc86e24c23233b81acc0d9f10ab8adf849fa15990d6406c806cf02b7d17be896e179d0fff5045083bd41f82153031d218e50fa2886e0e9c877410ce48ce7433aa33980ce806760358036580d200dde03df032dd243420d5065ba1991127e8566465ba337c19bc0adf4c24225b85efc33980da206ed240704004200a2b391b7e86e04370a33980ce80676033901a940da206ed035401b580d3a06c606eb077400f740efe03ad014740994045a10808849d09a404130207220f84252081f424301634083c8df7437e21bd41bdc070606ff9830837a2618c6f7c1001159c85f24278a6470081c8412020a0845541fe05f84272028fc0f60989d02a303d3d121c24fa159c85f2465ba19914218a10602fc2666109c8841e159c85d2432a266610c9805460f610ace42e921914333085481e9f07014c2f870387ffa31382ed4182a159c8eaf03be81f0d173e07cd454b81474099419984381a1be00e006096080085f2465ba3ffd410420d242be015f41edc05f403e1a40d50d7286ba46bb233980ce80676068f01b280db40d9e0370848680c748c57432e819a43f8868ce0be48cb747ffa56784160063a431ca82f517ce203043080339813cc8d1e036501a710ce806da062ba32f8243481c20be4a0250fa3a303813ce8d37434e233980ce80d1e06c78815d0f7c486a0acc8dbf4370a1b8919cc06760677019c81a3c069d06b30279d13cca09d42620131420fc9f6b102f1b0e820022b3931581fc3103506c391dfc09ae04d78147409940f4f42072152009c204e303d825f880b726ffe080085f2421708208408c8ef603be881f477f410010be48755075781d692b3c206a45f3880a840608ce6033901b2840e086e1433b01a741aec7d820be48cb747ffa18e90c72a0383f0705f247ffa80943e8e9dca102f018e940ae8c0e090d2279d39da347a1b7e86e14673019d80ce4069d06bb1f50849fa15990be48cb747ffa18e90c728c0e0e79a279d19bc0cdf034ea2f7d0cec0bce435919278200217c94072857c02be83db80bec07c3481aa1ae519cc0d1e090d1bdb8acf20208334818b80c200bdf44f321a750cec1ea6346705f247ffa34dc1b7e09e64308063982f9248692fae8d1e43081d0982b3232dd1ffe865d065f20108200a1599196e8fff443b021f8103e86f4437a81c300e26071a0fd9a1974197c1fd80ff9018e91b7e86e04370a33980ce806760339034780d3206a506af01b040da20dce0376834380d260d2f036201a741aec06c606eb0486813ce89e64d26a2b3ce46415990be48cb747ffa31380cd4066902fc21b450da486d3436aa33980ce80676033c01a481a6e06b006af81a4019de09e744f32486838e02b7e0acc85f2465ba3ffd3f86063a431ca19a80cd2061004f3234dd0d3a8ce6033b034780d9406b2090d02b7d3d4c2f7e080085f246dfa1b8519cc0676033901a741aec09e744f32184c09ca040e420c840d43e8c1001159c85f24fbd07e351b7e86e04370a33980ce80676033901b940d3a0d7606eb0279d13cc84d20fc787d1d0c26061202728103909ac04190647840d40ca80f4f43ea224380ab405480324852e82f922f9cdedc17c9196e8fff431d218e53f068be70e79a198419be6baa196e8fff4c9787d1d18ae98ac031701b65340c19920acc85f247ffa1310098a1f5b0fa3a7dac0c748639462ba18400db489e6433a069c8200217c91b7e86e14673019d80ce40d1e034e835d820fc989644f32184c09ca1ddd206b06010fa7236fd0dc28ce6033b019c81a3c069d06bb041f9312c9f4013cd0be6432e23ffd0c748626031294ea855b84b182f923ffd0bf09b0e0368a18e919cc743a080085f244d78182423f8103a3bd866620fb01e1003e51f2d87ffa1b393258367e1ffe85f14c0701b390c748674036d0c57820021599159c85f2465ba3ffd3d2c865d065f07a943df005f14c0701b351b3c86d04acf218e90c728ce6033b019e0085c066a0667831380c5a0672036881a741bac0d6702fc232b815be8c170308031780ab819360207220f83df20efe03ad074580fa897e20265016e4152e1bff3a65058a3dd7093f42b3232dd1ffe8669066b018e90dc4983d4677035981b3e19a315bf040042b322b390be48cb747ffa17c5301c06cd46cf21b412b3c863a431ca33980cec06780217019a8199e0c4e0316819c80da2069d06eb0359c15be8cae02fc21570182e0610062f064d8081c883e0f5922a5c080284a0456722f990a3a04ca022d02dd8231c9c4746ff223bc0dea1d1e438b0267c09a005120eeb0ace43c401d8c0f46851d0265046393cc888ce06ff215180dea73da240224fe0acc8cb747ffa13102434983d068f2347d0c748ce6033a019a40d9a0d9605eb05ee82b3232dd0f7c1e85426285f5d24348d1e4348a33980cf00d8e036681bc0179c0664466f05ee849fa15990be48cb747ffa797919cc0d370358036380d9a06d906df817c50be0863a431ca2f3918ae8cde04b702f9c181c0664456fa13c50ddc850d033a01b7431842d7930da37fe0dea393a159c851d026502dd83a3c85923a41093f42b3232dd1ffe8cff0344034780d2a0699035281aa80da206ed0332279053b4405f043672367d0da086740677019e01b1e06e206b382f390c72896e2b7d0400449fa15990be48cb747ffa17c5301c06ce46cf21b412b3c9d18031d218e50ce80676033c033780cd80cdf062f818b80d5006ae033e01a741ace05f8456fa30380c0a191c0278a10e508c004e842090785d09420555051f1933849fa255d0ab2897f452f8a4f831603058284c24fd0acc8ace42f9232dd1ffe9d860eb8076ed0986056c0eb422a780eaa0ef6065f014743bd68ce6069b8353c0db20dbf0eb7018e90f828c57454b830380c0a09e74293010b80f4a890e049f2710c879c10010ce406d10ee8077710dc28676034e835d8312c89e6459b21669109c0419081d05f247ffa18e90c729dcf433b036d818ae8c0e03030625923fc2cda32b410020be4869d035b035d83ab0625a0be48fff46c72363d0d928ce6033a033b80ce4069c0370036dc312c863a46070c57849fa32dd0be285f04ed821290197c18ac45e721ac50ce8363e127e8566465ba3ffd3b308ce60376876890cba0669066b05d8d0c74897e22d9093f42b3232dd1ffe86644b02a33780ce0096e08b6063982f9232dd3aa23ffe196e8fff4ec7233981b7e1d6e4334863a8376824fd196e85f142f8275080cc89d462ec7040042f9232dd1ffe857c02be83db80be80b2f435ca1ae91aec8ce6033a019d81a3c06da06cf01b842434063a4c3605f18acf221b8e9cc17c91ffe86d906df81ba4307c18ea0be48fff490d25f5d1a3c86904673019d81a6e06b4035c836fc0cea06d30c4b218e9181c05f843080307c326c0589165f0419166d0d37036c836fc0c74863943348315d19bc0c0e033225aa4c4b425f80cd01a3348ef8cae865ba3ffd19bc066d031ca47cc32b43ffd0c3c061d0fa904004366a567919cc74660acc853c02a107b6856721e853a480a370200a73e139ec8dee037a81bd80e02081f4243021f849f42b390af218ce4c639cf88ccc25b182cec100508b404440e23a41188ce410c88dcc1b3539fc567a159c87a0428d079a866f063085e7233986c741a05226854ca0db2315e0b72045a08e5087e227d06cd0be30ce6069b89e685f3219711ffe8631031e818f80bf406210cb305900b3b0ce6033916008200a1279106c1272123e12720e1c0e2e39e9070d038b013b428ac17c91ffe8c0e06270279d34348ce61a6f040042f9232dd0cd21ce244cb81e1813ce86644d030d37865ba736c13cc8d37467301bb40fba19920be4861002868735413ce9cce1a6f05f2460701f740be49222196f04994c8a05f0867301b70318410010be48dbf437021b850dc48ce6033a019d819dc06720344034780d320d3f0352835780da20dce0376834380d260d2f035401ad40dca068c034e835d80d8c0dd606cf8279d13cc90d504cb81348388007420e48070ac38e087dd0200224fd0be48cb7433225d8d0bcc05e204bf025dc0be09c8b4497220bc0902840e44d714f5824a0718d0fba0ebe0e38210010acc85f2465ba19912a06176342f3019a00bc40669055f81578147e19ba0e3b22f9c0c1204e8442701664dd5c17c90bf099580309818480b326af60800893f45efa25f812ae98c50207220bc082c25be080088d6423521058cc5c24fd0be085f144bf062800fba0ace42f925d8d08e8073003a483ab8361c84d50304826b80c10074c459b03a7d195c075942ad015200ec485d90265194085bb01110127c88e74c5f07038497214c0246c1599196e8cbf032e819b80ce0056102b002af817be85f04e09070ac0e8405f2427c870880bf08613027286fc0e1341001127e8475023b024b8747c24fd12ae9be2425a191f8200224fd0be48be703048182009d08654040782138084a0957481a8178c0968092e0ba50400449fa17c909281c0402fc213a10c12060804070203c109c1035032a1bad82f922f9c0c2604e503a11bf38200a411811cc8dfe438021bd40df0070603818127923360490103f04f90df803af8df141001127e85cd05cf816650c8c041902072162508ea08ee02d2845f0149c136a0800893f42072255d09ac05e306479abd8200224fd0acc85f2465ba6e210a9c0acf0dce06e991b7e86e1437126c3919cc06760677017d40ce40d1e06af037380d3a0d760363037581b3e09e744f324354181c09af030481820081c84e1027182138206a1bab4337019c00ac2065405efa17c112ae85e30ba51a1a4c5ca15890bc41a343355093f465ba3ffd0c748639466f86608331419be486a9b8d8200224fd0be48cb747ffa15f00afa0f8e0d3c818e90c728cdf0cc106628337c86740377019910cd2120117bf040042b3217c9196e8fff4d33219800cc2065d0d7526da520708c5606dfa1b810dc286e24673019d00cec0cee036001a741acc09e7456fa265c09fc150342be015f82d4c10010be49b4e457b815f00afa0e7703dc03e3c0f309a79065ba3ffd0c728cde0d34024fd0acc8ace434801ac81b3c0adf45efa154c0bc005e5365f093f42b322b390be48cb747ffa6c10361c0639466f06cb013ce8d37434ea33980cec0d1e036881ac81b3c05f8456fa2f7d1cce077a03be01e041dce855304b70178012ae84ba026519688200224fd0acc85f244cb856780bf08bdf4368a1b490da686d542f2833980ce80676033c034dc0d5a06b0034b01a4019de09e6456fa255d3196040e4212010944bfc10010be48dbf4370a33980cec06d1034e817e1132e279e127e856642f923ffd189e063a46dfa1b810dc286e24673019d00cec0cee035e81ab80d80069d06b30168413ce8adf4304826b80b5284b50ab30400449fa15990be48cb74d3f86aa10bea159e0d5e236fd0dc086e14371233980ce806760677019c80d821503035701b100d3a0d760363037581acc09e744f322b7d135e060904d701820081c85594427025b812ce103502f8a2f7d3176066d032a05d2849fa15990be48cb747ffa18e90c728c0e066f0279d17be869c434ea19d00cec0d8f035902b7d12dc05bc179d0400449fa15990be48cb747ffa683d3344899702660133808100ce604f3a33fc0d100d1e034a81aa80d38869d433a019d80db40683035901b8415be863a431ca315d0cd80cde062f827fc155c0532046b0255d08c0048c12ff040042f9215f00afa05f40d3c269a0370c3ffd0c749a7104f3a34f90cf006bc33ef05664d3482b7d13fc0c57436d219d00d7467de0d64867606bb19f78200217c9196e9a050d1621978197c1a33433b019d41a1e069d06bb01b080d8a06c6036981ba01bac09e744f322658349a857c02be99f78200215990be48cb747ffa17e1189c09af0304826b80c10063a420721b8909c6084e0677040d41acc0adf466b01560301c88fe0c5d860fc2e941599196e8fff435901b8415be866a0c7505f2465ba6834344a877903c0017d4d04417c91ffe959e086a8683d34348ce6069b836fc13ce8c0e0c7505f2465ba1b440dda06644c56263e10d648c0e033b01a744f3c17c9226a668a0be48cb747b703e380be806644cd123398376c10010be48cb74cf8067890af8057d07b703e3833ea06644376a33980d721035022207c387ffa18a40bc8063a4c5d18b08200217c9196e8fff44cb81de40f0009e7469ba1a7519cc0676037681b84cdfc17c9196e8fff4acf04354339205f84627818e931f00dbf437021b8519cc0674033b01af40dda06c0034e816840cc889e742f2018245a7c32dd1ffe86d14369a33980cec06b006df837783158176c0c7506dd07ffa1a700dc065e208008d0e03541975856722bd815cc18ce4383238391c1e86f506f701be00e5a071c038c19a7849fa6608cd1c1328567419440a7086584324852084bf05f082b323ffd1a6e06b0036c836fc13ce8adf431d227f862bc10050940893e424f212180908091f0248901c827005328200a467c2504347922e6347e0848103a1ffe86ca43662339819dc0d3706df836f8cbc43ffd0d9a8d9e46cfa33980cec0cee036e01a740dc409e6431ca143431841499149c882f11ff0400449fa633008d484be022e82f7d081c86cd46730672843b010050940887e040fa1bd11bde86f5037c01c201c1e04b14242194285570adf821918928c908b3682002106426d419d0673c33980d942f5a0ce80d9617ad0400420984d8820021b351b3e8ce6067701a540d08097f4234a1080b0fc1499149c882f09b10458097304d20487019240a5c871a471b21bd41bdc06f40381054f849f4100113cc841309e305324299a138c48bc6394258c3ffd0d628d66433a033b80db406e2062b863a84b70adf82e88612832ac1ae40d9a0b2f42d205f18212840e8246892e871b256a424e4475c2004339868f4161420741b102e0c17c930de3ffe10fc0876103f11d80d19092f424d214f4246c21fc10ee207e159c8a7602a481dd911ee149608028440021e081f82b3214f4c81c35d8597c1001127e856642f921330099c077903c00255d0abc048a0a630fff4c56247bc8bc410010acc85e502aa823dc149c8d4f4354a33980cec0672035501a5031bc096f4228040e8567219440ac804930a75058c103f18770e3b0706096304e3048b053482f094eb8717838dc0a4029be08028442021f081f837a237bd0dea06f803808383c232084a04ae20ace822708d6826a013582acc29dc0aa82b7e1bdc383a0a621d4609c604e10ac518ba0b55176b0acd055e15bf160008d515a91c6d06f80e01072046fb071285bb85c388f606e0865ba36fd0dc08ce6033a01bb40de40cd70cc905360a89040042f9215f00afc2d3e127e8566465ba15340a9c2b7e08008b4f441705aa8200224fd111e04480b5504e4027105628324865882b321558292c2b39146c6232127e845204b3116782002279d09e284210437040e8b148279d2d3809ae0ab3162913cf04e913dd04510a0505f242fc230f90da28ce61b5f04451dfd05650258a4ba808b0237e0b7a16221bdc0e16098506cd0c3b05f1886e047bc3cac597c2c52567a0dea1ca20be48cb747ffa1b641b7e06384301186c861b018602fc437b8391419a462bc47bd235e58023074387a08b45e6e0e0c982c437a813a888f41bd40df00dfe07079830837a81be00e0c0700306105e917bf0ace42f9229d8152e0a960547015240ed88f1f43d823d3d2c5209e644f3a1390135c17e223b217c2109c13ca1b1c06cd308106e04371219d019dc0d8f06cf82f385efc194032a4445c62bc36fd301c8ce62ec706f51c6f0ace454b81210127c84b94381237b8384c17503ea44ba88c743e790fa00f76097510f38200a1c191c1e86f5037c038781bde5e760f700f8f087987c5865ba36fd301c8ce602f201bb4332448682f843ffd189e5f620acc8cb747ffa28b815bc05f0466f018c10cc886dd433a06ee86dfa1b8919cc0cee068f0367c243417c6300405f042f8a17940bc85fea0be486cd46cfa339819dc06d1037105fb82fc424fd0be48cb74b02a33981b7e17ee02fc21b4d0cec069006ef160187ffa30d8189e31ba0bca58161ffe85e40314817c523b631ba0acc8fff451717e1846707a082b321b352f2a8ce602b0034fc0d4604f8143f179c0e0d0c360c75056647ffa2b78243497d10c7304930a7111911a3d11790be104580963040042f923ffd1b7e86e14673019d80ce406d106bb010390bf08431030c02c782cd410051bfc8700437a81be00de807102f3b0cb747ffa34fc0d4606ed027c0199118be287a196e8fff42d0a168c0d7a8d7e4673033b81b7e0ddf031c2317c3324168519cc1af6088a1f1221b885d10368a45e42f8c48d440fc1bd4396c4ba846fc111408861db2159c854a02a28768865ba3ffd0d9a8d9f4673033b80dda06e22edb093f465ba17900bca58b609d4207e1bdc1c520be286690cc907d145bb175e830686718567213a40ac609ee4bb405128200217c91ffe8618061b017e10da286d54673019e00d020cef0234a11a90822085f081d06384314866485578501832085d282f30bdf888e8716849fa17c50968126a0a281e86127e8cb7468f01bb42744255e159c95100b142225c2eb08aef25d116c4076f25d0d24348d1e434821a4508b40ce6033b019e00f3a8dbf036981bc0241495b10617043702b2a1f7a2d8e235a080284a0456722eb82e48079d445b022dc2e62898e0258a1c191c1e86f5037c01c741bde172f103f16dc0b9721648b6ec10050940881f437a237bd0dea06f803808383c232c127a080284a0456721328115e04590b6e05c44208c081f4825a1bd40e0c04b14831212380e00849e437c0703856721478146e079343d0a5c21185c058a0b410a3e0a6905664917a36fd0dc086e14371233980ce80676067701a940d5406a2034e835982dbc86f50380824f9093c84880b762134c0aa80a7e0278a14010a142b7e0acc8a3e0b72847390aba04e0029e053182b3220f809200f6742ae813800a7846e22da4058a0b3b0401425021c751c7e86f5037d01bd00e0c07040884881f8b1f84018b00219c90cea8cef4673019d80cf00dbf06ef01b54905420fc234c38fd0df41c120acc84c60b5325a852d6e94f40b1e81e4d0fbc92ea438321bd40e3a55220b140ace49752263c0e0c91bb437a81c740e420b5742f0017c50b9805920b3b121f0ceb0b9e0a9216a58b2f16a282f8a17882c0a17c22d40045a0f3b08af0b4305a702c9e1e4e0acc85f2465ba3ffd0a8215034673034dc0d600dbf04f3a27990c7486394607018400c5409fe02fc22b7d0da68cdf2b73093f425021599159c8fff4617011642c9e079342a0847bd0c3a06d14369a1f7919cc06760aa3a17601a9e0690038ea38fd2c6c86f5037d015e80e0c072e065b212c50c800649025d03d5912ae84d302aa823dc294c2e78afd41168115e079d4b2781e4d2c528672433aa33bd19cc0676033c036fc1bbc06d529db04014567214780b1416360aa401f790ba2163d02f8a178016ae872142e981bd40b3a86f402c9081f8366a367d19cc0cee036881bb40dc456ea0802871d471f21bd40df006f4038301c0020c4207e12ae86644348a19e0378445fc200456b12b7a57b612ae90060da70400441f010390822154008d30411081d0ace42f9232dd1ffe8672433aa33bd19cc0676033c036fc1bbc06d508f7848280c74863943cea14680f428c5e062f817e1189c199214bc28fe127e8cb7468f01bb42a42255e0800885e0219840e8391237b838f44428975424fd196e8672433aa33980cec06cd0348037782a4805f142f8254884abc16280b5a8721439121bd41bdc06f40383037fc0e04071e0ae483b7925d408e7420022b392bac07de4aa3a5520185c15d00f270400456723ffd24680793430e810d40860040e428e828dc0ce492330f3b04a04567217640b3a95c244c701320258c1005093c893e442b919c866f8adf856722bbc0af056d621b8482a0cec0dde0cc905e2066f06648473a37fd1bdc072226430ace428e814780f3a94ed0f27158a26430957423e049a86f707028667819b033241001173c049a424ca11f80912103a167e95960b6506cd467301b4423de54ea0cec1a320b2005b0459fa473c39242b390bb404ca082e924b8366a367d19cc0cee036881bb40dc4482a09408566456721c850e4486f506f701c181bfe0702038f04ba811ce8aef051b814740a3c07a143cea1e4d2ac484ba0258a55b119cc06d108f78540d0a8415690fbd0fff46df85580917c15990a820a7e076f23d590bb40483127d0fff4aaf230b80c3a552e127e84a042b3248bd1b7e8ce6068f0540d12ae8541029e0150809640ede47b3a1f79096285da048f049e8aa387de824ca12f02f8430fc0b1405d80b41040144f7a27b909b809d6103f045c2819123e159d04014220810f440fc243824e417c91ffe8d9e46cfa19d819dc069d0371152a82f923ffd0d068685433b019e00d3a06e304f32279d0c7486394308030382fc42e780bc617c60bc405ea0cc906852a290400449fa1b450da686d54673019d80cf006810348033bc08d488d64226822788f24100508780440040fa1bd10dec8def437a837b80df0072103928383ca76410010be48672036881bb4241486e1433b01a7413ce89e6426a01354081c84e50bf106cd46cfa339819dc06d1037681b8823de482a298e1282173c17c6159c845a028e82839141e855a137d0401425022b391ffe85b502db02db816de07d643e8a506425d414c903cea11680a3a12e8421e011002590081f423921bd108cc06f50258a1c4c8ee413e82670530a26768466046b812c5179e16ba080085664567217c91ffe92e842b902bbc146e051e03d0a1e4d2944856c02b7048691a3c86904673019d81a6e06a10369847bc281684d40278a279d09c4041102fc218a028241005288e12c809be8524027e48410040fa1bd10dec86f506f701c840e4a133a023822d9917ae46ee0802893f4250215991ffe8634031b04c8123de8fce43f32104009a806d1436921b4d1ffc081f4673019d00cec07fe037a21a840d6006a4034801af80ffa06f502d081ff00e1807e547fb813781fec07e243fd01fe40ff00fef07f701fd80fea0fe703f883f780fda0fd70a27011c108b804660979a12c513be04b207dfa255d1f9e8abf03f482b7d143e84fc0fc1093f42b32225c23768504425d02ab84abc1281107c046402c8816c90e488726437a81be81bfc071d070b811c108b204b1425d04df428668c2e02c5059e849fa1599274284d40a0d83b79086a09e7469ba1a750d3c8ce6033b033b80d100d1e035901a3412ae8aae047b02b7d125c855d091b048e05eb84c28200a1c191c1c8e0f437a837b80df007210392837bc2580081f4232016442d9410010acc85f247ffa1310098a056a02b70486920308d1e468fa1a4109c20ce6033a019d81a6e06a403698279909e2883f026a843d02884100109408566465ba3ffd26fa136949d084b202756845c023601198096284b209e781039203086724673a19d5157e0ce6033a019d80d600dbf03520377815be8aaf03322317c18de84fd143f093f42b3232dd1ffe84e1021803b79277404f148fd834dd19cc0d1e035181bb412ae92f3455f8317c15be8aaf0cc9040142690134c1eac848309d6a1bd40de8081f458b016b5083c91600e47070102ec893e8200a11c1115e11bb440fa1bd91bdc072505eb8b6682f306648200224fd09408566465ba3ffd107c046402c8810390b648672433aa1c9119cc0676037a81a840d600dbf0348037781bfc0470444b81164096284ba04aba2ab815be85600332218a818de8a170a07056642a0829f80a780542076f23d9d0fbc85da09b6a11900b22049002d921279221a1c92080291d14380a4b1438141001080284a042b3217c9196e8fff499c81039107c04e10964027991a6e869c4673019d01a3c06a3036881bb419fc06a209a10207d115e0470423304bcd0962863309068317c096405f843322115009aa0aaf0a0906f4437b21bd41bdc0721039284ce80b2016ca08d84c86265c17ca0802843c02200207d0de886f6437a837b80e420725264906724677a33980cf00d37036a8279d13cc84d5027105f882c8016c911ae058a0b5b04004200a3ffd185c0634031b03f390fcc8ffe03ff01ff40ff80ff707fb01fe80ff212be0974211140878044003c9a207d23de86f646f7a1b490da686d546f701be00ce80676033c01c941c1e06a40348033bc081c859002d9223380f4284e1049fa12810acc845c02330144109628abf02590957825024b6c56741281159c92d94232016440b6487244392a1bd41bdc0dfe070704091131e04c909630401425022b392590102444c781324237604b143832383d0dea06f80390837bc0b5a8b16103f040146ff237fd0dea0dee037a01c88103e8b16045785ad820021005159c8fff42bc82bbc146e051e03d0a1e4d0c3a11ef43ef21b450da486d3436aa33980ce80676033c034dc0d6006a4034801af819de121a02d0810390fca883e027081fe01fde0fee03fb01fd4251c081f422002c58115e05ad4391237b80e3c05d60b4106f4437b237bd0dea0dee037c01c040e42070e03928383c09d807e347f301fc01fbc07ed07eb849dd11bc046e02d6a2cdc2d94159924de125f42a0829f80a780ede42ed11d18200224fd09408566441f810c00a208ede42ae82afc0bb4049e47b3a255d123c04b20963056647dfa13c11f9e87e843f481fa91fac07ec43f723f7d0fe487f403f2227d813ee0adf43f02285808d81f86080290460839081f849fa1b450da68ce6033b01a480d20121a04aba11484b7c14210aea283a0acc8fff428b028bc0a30079d43c9a26dc4f7c1478567433980f428dbf245f051e0f270fff431d218e50c50062a244f0ce6036881bb4905417c9196e8fff462f0317c0bf086644369a19d86ef417902f8c12c80962846611bf093f42b321310098a255e1a3c86904348a33980cec067806df81b4c0de0482a1ffe8c5e046707a182f9232dd1ffe863a431ca18a00c5405f84317066484bf0bd68673034dc4f3c34f90cf01af2109c40d60d6086b24673019d80da2069d08f784f186572477c370c164059f444d035841154234c17c91ffe8619233b06740d8106cd4367233980ce806bd0360016842d54255d08ba103a22f21b461b3c8656433b0dd68324865988b1850488ea8ace8371233b86cfc37590cec367a09e2842113cf0ab7141f0aee196d0ace428f09ef824f2473849f41bd438ec100509408f5648d00f678200a2b390e0287024382a1bd41bdc0df6037a038d81cbc081f432c2121415dc14b20802901e09410672081d04004298a1aa91aac8ce6033a034dc19ce4656226a1ba60daa867819df040042f9210390ce48cef4673019e019ec0d37036a810e40bf084d513cf091e02418121480e430dc2fc4121840fc1281093c893e448f01208258c247c258c279922fa13c60a6491160cad0ce61b7f049205d7049e85bb01168473c16e8119c239a08008566426302b7d0d6086b24673019d80ce4069d04f3210c0086a103a0826103a1ffe8c5608b21038867306cd86b3218e919dc1b8a0da286d24673019d00d9a0d9605eb05f08218810d820741b8915be8cee1acd04b142329113826c052588b10d96837a8dfe888c8503833a06a2833a06d2838aa1be037ec1281159c8dfe46ffa1bd41bdc0706038a012c5156e14160c9a17e2080284a0427aa38790e2086f5037c01bd00dfc0706038b01c00227c081f42318237d11cc913c422c012c5091c0b5f085b08ae046708df825022b3911be8515422c01594258c1c00473c17e119cc1b460a008501462b04548886112e860f06308200a12811c3c87104388a1bd40df006fa037a01c180e000704040fa1279127c883722290e1e13dd06f51c3d0fff4280a18e90d4486740dc10605195d06aa467306e9824110d7825022b390e0c07160258a1594288c1bd4380c3879206486f50e0d049e424704b183028c6e8882081f862b8c6e827504f58200217c9166c859a48790307c081c8b0e0bf1056642f9217e1183c06564329a1500647c31782fc416e4812417c91ffe86724677a33980cf006b906df81b540b348639431d2307c0c0c17e221c218e619cc0dbf0c7305f2459b216690b0c0c1f0bf105f247ffa30bc0c3417e208ca12c6096284c011bf093f465ba2edc0bb82f7e093c893e448f81210258c10010acc85f247ffa110c0888100e428c041ec2144040e43392339d0cea8cef4673019d00cec06780697034dc0d720dbf06b781a400daa107e484102db80c3c0639431d242a517ce0606058f903582b3217c90bf0861002792279914fc136a080085f247ffa110c0888100e483d810390ce486754677a33980cec0678035a01ae41b7e0690036a841f916dc061e031ca18e9207006280841017e1183e103542cd217342c4c24fd196e866203318957849fa3e7c0f74255e080085f242be015f41edc07c34802a40d519cc1ae608029067049f21c0d0e0886f8037d01c001c7e08e7420e05a08200a20dc083a08e7482685a082502239d11cc8459023104b18200a4148093c8703438221be00df40700071f8239910ac2cfe08028429042b82399167e8700437c0e3e8200a37f80e0208e64214849e837a237bd0dea06f806ff01c041c1e049e449f2128111ce88e6425c01300258c3ffd0b6c0c560c750fff45b7018782ccc1005094087104388a1be00df40700038201279127c842902470237d097012c6080284a044732239d08c80466045781164103e84b146f7a1be0707c1001127e87be03e501f60804c2f990cb886220312814183cec1001127e878c03c701e44081c8957433aa19d834841001127e8672068f010391f1c255e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15389 19484 == pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| neg 72 ||| neg 103 ||| neg 106 ||| neg 107 ||| neg 117 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| neg 72 ||| neg 103 ||| neg 106 ||| neg 107 ||| neg 117) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15389 19484 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩, ⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩, ⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| neg 72 ||| neg 103 ||| neg 106 ||| neg 107 ||| neg 117)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 128, 145, 207, 213, 215, 235] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| neg 72 ||| neg 103 ||| neg 106 ||| neg 107 ||| neg 117).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 235/2=117 by decide, show 235%2=1 by decide] at ek; simp [b117] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (52, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 52 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b64 b72 b103 b106 b107 b117
