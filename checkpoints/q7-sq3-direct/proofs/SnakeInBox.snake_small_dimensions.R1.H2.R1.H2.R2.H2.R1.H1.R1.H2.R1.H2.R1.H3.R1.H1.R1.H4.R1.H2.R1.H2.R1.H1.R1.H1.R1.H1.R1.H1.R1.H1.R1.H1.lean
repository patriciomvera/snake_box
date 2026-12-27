import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 110511187370119) (leaf 110511187370117)))) (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 44531361898505)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 46730922074117) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84122774184073)) (.fork (leaf 119307817394325) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603)))) (.fork (.fork (leaf 1812094987) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129237069845)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 52228882915351)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628003266567))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 31338833174565) (.fork (leaf 57727112241189) (leaf 31338833174537)))) (.fork (.fork (leaf 57728185999399) (leaf 57728185999397)) (.fork (leaf 57728185999369) (.fork (leaf 89464347790445215167578120) (leaf 32438747504683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 25841409253391) (leaf 34637770743823)) (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 131404458745999)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 132504104607919)))) (.fork (.fork (leaf 132504104607917) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 103915996995733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 105015642841239)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56629748359175)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 128106595147913) (leaf 137826103698209809360273604)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491847) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 1712209)))) (.fork (.fork (leaf 44535523155985) (leaf 44535388905489)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 132506252353743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 140243660158007591654981776)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 51133264076883)) (.fork (leaf 48933972369477) (.fork (leaf 51133264076821) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726246480931749908)) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 122609976533143)))))) (.fork (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 103972048137830297584173080) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 57731139264549)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 132507057856721) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 66528306045013))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 2023543))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 151729562424653919393988822)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 66528440164409) (leaf 66528305946681)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8389615707) (leaf 8523833451)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 68727732019293)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4358445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4325683) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4211067) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4473317)))) (.fork (.fork (leaf 4407783) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4424181) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14362001443) (leaf 14362632278))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 131953475846196))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38521847846)))))) (.fork (.fork (.fork (.fork (leaf 38790381618) (leaf 39193231434)) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 5046837)))) (.fork (.fork (leaf 42149421623) (leaf 5227125)) (.fork (leaf 5309055) (.fork (leaf 5390985) (leaf 44968337983))))) (.fork (.fork (.fork (leaf 5571231) (leaf 46444913219)) (.fork (leaf 5751477) (.fork (leaf 5833407) (leaf 48592659017)))) (.fork (.fork (leaf 6013653) (.fork (leaf 6095583) (leaf 6021709))) (.fork (leaf 6103631) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe4aa104ef92af194c80710038881cd41d8e07ac03eaca77828623ff81ffe4aa104ef83f580e2a0716039d039d81d9e076803ce81ec40f6407da07db01f940fcc07e2474f21284144c4a9c2550813c055c927261ffc0fff0797a1e7113bf29920a188ffe02a292981136c0432051b818f40c7c43b543dea1bb50ddc8dde46efa1bc115fe0cff0340834180d080686243a2349c0d7c06ce06d301b100dc20682036c036180d340ab702ae0151087de1f160a188fff252ba26dc94c804dc026c014700a3a051a03f003f180fac074c4773b1751156e4874643b369182863295d0c8004d8948b0ffe03f283a79136c043203dea2bfc8ad88ab790e94a4904ef814311ffe074d074b01d000e880e3706f781d310e8c064004db48cd846f826d85e3a488f423b21431185c8ffe250c9275d0b040b060583816100e1a0e1e03990399c0ec00762079701ea41f5c07dc023c823dc0c300e964250926150ae8453142c00d62d0a4c0fbe42ae914bd085c085f0803219080cd2066e033c02a590a94c9cb500f050c428e0146809b804f00200327808d248ab7055f8158017dc43922503210180e240e2e07072e10c37e411d98682439e64fe127a493e687a907db823dc8564d83a09ec0702072701d600f2c0f3e03a221e850b01261693d249e1438281ca81d6c0f1e03d503d9c0e8cc98b875f0e27039c01d981e6c07d807e701d35885b0e8e8b0921d2094406f906fb038f81d5e076103b481d01885f26160a18c9c8427b01c000e040e4e03ac01e581e7c074442508a22a4c2c14a017fe15a24ced109a1ffc49ba43890389c0e700766079b01f600fca8fce04ef81d352e204520930b0ffe24d5a2fdc1c5c0718039e81da81e7e07dd03f52143113be0e9f425091c9e4c2c1001167e8ffe24c1228f8147e052005a38381c0e0a0728039503ad81e3c07aa07af01ec51ece498a24c632641156e055c02ae81e911e8cc7015063498d07a3215823bfc10c6215d153e4c4416024c4415d013be050c43a3212848e52b7be055bc3b187ff125a5094406f906fb038f81d5e076103b283b3d0ed2496c455b82afc0ac004f002862277c0e80c42f04eb01286185c277c0e80c5358e530400423b23ff891c684360437021bc087206f6037d01c040e08070e071301c551c5e08060477811e8926e494e07072d62450623391428621285df2c157409e0071a64a3215d00b0048f642188def8286210c85448864c4643819a8927407086472837bd094204f57643200c0fff8d371267c1431156e35a7455f815801c1cc8e506f7a1284925685741510c54d950a823b90a18871a427a810c8861806fc44eb813b892008dfe46fda2e7c69b885f604ff036b91b5e86d8436ca1b6919fe0681068301a100d0c0d0f069381ad41b4c06f1034901af00d9806d1034c837780d900685028f309c4141e122a0a1889d70277037f91bf6a53c44ff01420141e42477f972a2461860325d0c98864d43210321c0c8a0ce7032c032d80ccc24e4029e229dd149c04ee4aa7049d0218abb887ff1233908aa0dee038f01c981ccc073a439e1234091a48ab7055f8277c0a188e374250c3b184ef91ca471bcd60909e2aeca13be0997244bb23250ae91a96080288ee4286321d1156e055c02ae922ed10ec043c037c2383d0e1284a18ca348b1245781c700ea0074e074703a5c0e8a0e8f54188748871f91ca43a0c100511dc850c42a28113409424729441301218121c0739039f01038120c072c4397261191b8c8cff034601b041b0e089602a21fad87ff01c581cec0e9e6448121d1156f1dba1ffd0fc61ffc0fff03f001f840fc48fc607e381c400e220735039b03b1c0ec80f2f03cc01eb00f5a07d503eb121711ffe4877446f83ffe407410c03a6410c85cf03dda0a188ffe07ff91f10905e485403f081f891f8c0fc7039b01d900f3007ad03eb01d311f0caf1d027801f9109ea485b62b2a10c8144cba261ffe4692228c210c81eecb6cc02ea2731828623ff890980e76074f21f1509422f1d87b708ee42862190090808486048701ce40e7c072e5ad50adf18d251aae0a18c832241da1284881120da0e9c074503a422afc8d251c660a1884a12394b10162b2c1d411f1c8abf8e53050c47ff03ffc153c482045fb81cf81fac8fc743a8219007624472942b010c9c7bf4bc741ffc0fff051311f44902e07e261e3013c221343ffc900607e1039b01e600f5a07d603a6310a108640f7647ff8275809e009d7027701f910f128efe42ea2e518286230bd8ff68c4e062781ce40e9c84a18f8b050c63fb23cfc0e8a84a18f99050c63f5228d80a3804a1038e03a5c8fa68a6f02b009a9009e01d468fb84588234911f9109e047861cff4729074703a5c8fa689d6027801d450ba910a60ac047d363eba1cf40fbb0ec68fa843b15d5007ba9d50072c874f8ea80747c3ffc1c7e076443a0af162394c23b91ffe0489072781e610e8abaa087eb43b18ae304014477214311ffc0fff020881048087408770487812200e228714038b21c600e3206f8432001284144c47aa0384a2afc8d244501421945178286213c01c6c84f523d1a15808d251e8a7540383e0a18856002ea0c6208f34440053c9227f981dc10b0085a20b8423a21905190c88ce03210321c192e0cae04478a7b98568266246fd21418503c0494458f859e828621c718d2404a1027a90ff975411aae1ffc476c03f501ec48eeca67661f801ef58dcf0fca1ffc476e424e813c0884c843103deb0f190de43ff88e523a7a8e4809df234911c998eca874662a7c729859fa30b98d4a472903a801d380e820e8e074b81d141d3e088f027801d457624473b217e8d95486180a2615fcab311179c0bcf064ba19310b488642064381940196e0cf6065f033b80980061d5074017780a1c2cb915e2aa5616c0414315596a0b8421681750190c864454f7310a5190e06451331227980cc2065c028303a1d12ceda820a1884a18ae30af61f4d075e228ec466854f11c4d0ac809df234911c580e8c075003a701d1457744518421907fdc747c143109420afb8ae3471144efc692820021431167ec700429001ea80f4cc70603a3212848a9f15c68e0684311b54a7ab87a327f7d0af23d3e8df489df028623a7d094246a58ae308ee428631ba50942093e02500277c0ea0074e03a083a381d2e07450245315801d1ec6a58d5746bc44efc6e39bc3810c4496636a987c746e043a822bda2b8d155c8db845712356c40e859fb146d6b0c857a057b0de1c0a4c07516295292cc085c29e04320a32190c888642064381914192e06650334819840cc80652032e0333c0a728a87053331aa10b82050e6d410ebf07d39155c8d5246aa5bc391ac41e4e45184218915c43a4c14988d5a84311b54b51ba2b881d14086514626f6ada7a13bf1a9608eca4c91bb308fea35111a7d8d43154a6b10855d021945509ac291a691eee855d0219453482780868d0aba043213182160055ae8e7e8a5f050c47ff813600a380519028d026dc09b84682233821c381c3e073403eb21f608b983a5e08008b3f47ff828fc0a400e07038281ca00e54078d03d481eb10e8cc57162a9215d00aba043288570401447723ffc8ba88410020881048086c043a043b010f0121e0dee0381038780e228e27038a01c600e32040a020681204120e06f846fd221fc0fdc8fe762ea813c2326c1c31333a8b2611620d87859fa1681185c8e366200210b0086420b84707a1905190c864443232323d0ba80642064381914191c064818c4019a40cc20ccf067b819880cec0474423ab17590ab8089f0384a2a1c1fbc87f143fa21fd50fec8fee6304038598bd2c607467f81fe91b0e0d8e06d703fd9333a26cd056383fdd16bc87fc45af83fe91ff605a443ff01fc9096a33e307f3218750aca056605df854d8232303b859fa1681185cc5e9467f81a441aac0d8706d711781333a26cd07f7a237916bc87f8427202d7c0ff204dd02d221fc1096a33e3026f218754a5a862a06eb2341a2aa415141a3c06ce06d301ba408cc8b3e430b2301858f42cfd0b4086a206c3836b84d9a0b5e425c02d7c25ec3f7e8556869e0b005f521ffe45cb22e1a38bc0e7c0fce07e3a1d418b8b15c61ffe06fa03b221d980e82a559457f813c22c343ffc09e0457722d921bd80e0207040388238981c5c0def438d21bf10b00127f2186210c870743ffc8b2807e107e301cd40e6c0f2f03cc01eb40faa07e443a623b9d10fe430c4219082e143460f764320a19110ba82dcb0321019141f0c8c97032901570111ea7a28b0c8a6f10d19163d87fc1c728ae2456903a703a580e880e8e03a2c570839e915c474fd16014346c57a4219016000fd8e4168af4c571439e81cb10e42843286190e9f03a12ab2e18643ffc0e24073803f021d35885a37be7893283122072157041c485860a1884a1057fc4018286238dd8a3e04a188030ffe07ff886644a3aabc60fc50d2f434ca1a6919fe0d060343037180db006f03ee5050c47ff1154c3f341515abf41901315c1d1915fe3d1a8a9a8746457b0f4f8200211d96b0cc5374202821b810de07120717037bd54488580057d8325d0c9a871a4385219080c8a0ce70333092cdb0c514d10e808af61d7d35822290914be28dc3a5915f61f260a4c452b474b21601b4dcd60c8a4a0e9f04db0daa453cad46e0b0009b61b548df8429e41d3515ec1f421cae8aff1c6f0748457b07c095dd22bec15ec1f22144c040144773135989a8c4f642088104808740877024401c600e1289df028621be1094209b61b548a7948a00c50144eb4484a24bb1718286310011c6cb4dc46d72715519fe050205e301a982654143189e289df03a0a1286204513ad1cac07a544ef8143188543a3a89c8a4e046d3233fc1b5c34dc02780fbf84eb0144813be44d75acd01431401834dc0278110c90fd807514250b60c83974466a2269134c136d10a211dc85a04617b12d50b0a0b0e070f83b181eae07c25270236991b4e86d5467f81a040d080dae036501b940bf48bf642f50177409b22cc445af2b30d16dc27a556f109b6059fadaa453ca449e4383039580f4aa2bc4fff89f110bf485dd02f20b31159868c9745270293c0c8405a45b2b21982235c100511dcc4804208810e810ee44940e13050c437c21286246c143113ac09df037c212848918324244cb999b82862128489084400471b29cc54f24939c36fd24b30276827786c30d68688fa89d604efb59a859fb11a10ebc9fff13e2217e90bba05e416622b30d192e86420330110c1149c0a4f02d22d95912de0444028704d2a2310277c0a18874842508eae2200c30bd3ffe200c02fd277403f588bd7169b018a52f6e06f0434301a684ab6059e45930275870b4390542788dc8c3a543ffc0e30073d03b501ed00fba0fc643e329f113ffe200c02ee817e93ba004d916622d9540bd40bd7169b0325d46c28eee43210162010fe0cce2c27319642ea356d9009075c876ba16003a041fa10b001d366d5214ea0942defa6720e16a1ffe0fc65d130ffe03f501c581cec07e521f0226183c20850c47ff0237c094237be03e2a15700a24050e15bbaa50585fa0445064ba1908196e90ba0ea0074503a703a381d2e074164430df7071f8def83af4def8757087c2079343b19bdf3c37838c10c306fd423b9090c090e039c81cb11cfeb2b742b0017518c44f101876285600f230e9e457b07d287ff43b68200a168120b443d9023aa73a5879c0414429a8aab00ab485c20be143dd029e2293db2b43ff86eb684da0eed0b3f5bac8a7787ff0def874f410050b40a187082d073a508eac3ce020a2b6f10a6a43c7401508ee42a281180118e048a458f0165859bc16d82a0482e10c828c86432221908190e0645064b819840ca4065c13170143812ee36a0044788a682bc87d28286230bd0c7a063e0c53056004eb43aea15c87b6828630ccd09b00bee026e10d048724439521cf30e8d08650e4e08ecc38943d4823dc85650e6243328f4603dc81e400f7c0f777641439321c4a1ea5c7dc3ab80ec10e260f1ae3e20800880e0407839b81cee0e574390210c809e10c3208008b3f61c0a251c0948075d475ba10ca17fd0df4868e8f77421938f1859fa2d180f6807be43e323bb9111e0432043f8a891192e864c43210321c192c064a027801fb186b03656420a8293c09540418445b10d7c09dc09d703c0294b478bc10050dd286ec467f81a1819fc0d2e856f04014210014c0096804ee021221e01119c09d7078ba94b50dd286ec467f81a1819fc0d2e54b743455c2e87a4827810d087f643dbe7540ec820bac0e6f03b281e681ebc0faf07e781f110f7887755bc3810c849c83a406c1b430b42eb039bc0eca079a07af03ebc1f9e07c443de226d8762424e402190e900548242fd1b54828980a1c04ee16dea325d0c988642064381904196e0cce067b019280c9c06580335019e48618397c02600aeddaf8c2619b06c1001167ec2f744a3812900e3a0eae03b001d751d6e843204db10bf40a1d0bce0cc0866143210321c192e0651857142f2439281e410864d63a111e267a167e8c2e615d21688175c0baf02ec030dc1cdc061907c3a3ddd086409b6020030b0485a086420320819404c5c2dbd43262321c0cd442d402aa214c00810843e8589040042228a7cc85881022192e066914a0a24dc0938262e4328a321c19cc42c354f989955149e2a5e1ffe05920aab0cd7433621908190e0c970328898b94a0c13c21514173a155498b93f9c11d511ce8426082904da043f88a684db010c8085a20b850cca1ee44cc4088f53dd0400459fa28fc0a4007a904038101072a63d1a080088ee4286308d1101e0729073b8395d1cfcc25c42fa017d869b88b9f06d7236bd0db086d9436d233fc0d020d06034201a1808640d0f069381ad40d9206ce06d301bc40d1a0692034f01af00d9806d1037a01a641bbc06c80342909155566427102453042082881672080288ee4286230bd11fe0501028f2fde50b34063a0314a16650c648612030102b187e22846c020a2118008805c1e11dc850c4617b090d11fe424e1ffaaffd10c3c0c6e030aa9efd0a020432848b050c428a810c80a18c2456123a142211fcfee50b34faaa0e4084da748d050c60ea308f9141e09d71c8f050c611a901900a3c89b602190e91913fc04ee0e4505940e610400447722cfd83528a3e051f814800a4207a907b30201c08080f4643d221ed9839e41d220ea22498841e8b1f049702cb809323c8e023a210b0136c088f0553a335d0cd8864206438325c0ca2262e114f08ee4286230bd80c809b60219107e50a2a0509024b02858111e3d565e9f016710b10062e20eaa185953a68dd64683412c8286230bd0a3cc1eb1e91234181bac0616462f018a50dda8cff1535a11aa0d5411d9185e861e1feca3418111e06d40372016710b1041d5443f023f9200c865143210321c0cd2066c02a5215510bbacf922e34114a81544064827b08ee447f8245a0e74172150341431185ec1af42cd107087fe8861e0637018554f7e89ff02770ef6823b21431185e8515031d0faed7d540d06076f221fc53a2888e047f240190ca286420643819a40cd8a7620a18bff55f308f7f50a1009d70f090401447721431185e844d206823d581f6e07b947df3043482c688ff20bc8ffd57cc205151efea142818de0615426c81ba50dd48dd646eba1bb119fe0681068301a100d0c06a406a701b500d120d2e0219013080b38b60e42480247c131e84754473a20d8084c10d60a18b4dc45cf836b91b5e86d8436ca33fc0d020d060342026d808640d27035a836980d2406bc036601b206c1cbf79398908ee4286305010be834dc46d7236bd0db086d9436d233fc0d020d06034201a18136c0432069381b240d9c0da6034681a780de80699036401a146c1c859c5559812297b06851502848285a09650190827a8432826508ee4286230bd0914c050034ca1a690a3c8d0603430a8ee04d41431136c360e60922283c13ae3c3e185e8d1703528353c1bbc04c20314a2f193d1410050a18844d028f214088226c0021feca34180d1c0d3e2087012690898842515562ad5de84430bd0c5286ed467f8a9ad11ac3e7a0b3440f72084102a90b283e7a11dcb4dc42e9036b90db086d9467f834180d080d1e069381ad40d7206c9034c837780d91004211dc850c4617a23fc81c085f61a6e236b90db08cff0683026d8086406b50378837786c1c8501028f218e80c528632460330de8286230bd81ae3ff4430f031b80c2aa7bf4280c0d28286230bd0a2a063a1f5503b99136ce10e080288ee428621514089a400343da01fb1808440a842cd102b111fe40b21ffa2faed0a2a3eaa06830345c0d3806d206ef016657d8040b3023aa12490832110a08c300120a188c2f430f031b80c2ac00c4f7f40aa42ca0fa684772ffb8245423b90a188c2f60249014880c8051e604c0122954760699434d234180d0c3fd9037806298617b02307a448d0606eb0185918bc06294376a33fc54d688d61f4d040142d0230bd0a8a061e1feca34180d1c0d3e06cf81b500dea059c458f3019917cc05e9031b018550dd286ea4376233fc0d020686067f036b81b6c0d2e05af2aacc180e049a4234810516ec88837041b0b77863b218247d3430bd0a8a06b5435b235b90d708cff0340834180d0c06ed06cf037580dac0615430b2167155d0f1660a18c0140477230bd7f96848a430f01a651a0cff6611dc850c447f8ffd57cc23dfd4284169e8477214310be805f61a6e21748173e0dae46d7a1b610db286da467f81a041a0c06840343034781a4e06b5035c81b240d9c0da6037881a340d24069e035e01b300de8069906ef01b200d0a2ab3200981671803088ff02488fde428f423b90a18848a5ec1a283cb4f423b90b34400f1eb9848a82863002c0a3c89ff8009050c4617a14540c74062943192301809dc1e02136cffee185e861e02f60ff651a0c2b7d55c9aaa99fb103dbd0f4a0f8f5fd88ff41ff04f909fdccf2387dba0615430b2fb9c7de0f72a1a5e8698434ca1a6919fe0681068301a180dd206d1036c01bc00c2aa9887b95043202770275c0ef88f0e529e0d8343b8c1681185e86d806eb018550c2c863603040a9dc5af414310a2a3fb81fde0fdb811dc8c2f4245234bd0d32869a467f834180d0c0da603748faec0de0059c54af86168477223fc7f6c3e617bfb050c42843f6c8617a16680c743eaa1c218771847721431185e85f402fb0d3710ba40b9f06d7236bd0db086d9436d233fc0d020d06034201a181a1e0d1e069381ad40d7206c90367036980de2068d034901a780d600d67035e01b300da206f4034c837780d5806c803428aacc7ed685151fb7012297ef2859a031d018a50b32863243090301809bc3f0b7d5708ee4286230bd0b38be67448f8163418de0508056309ea551fc1431141e09d71e1d08ee4286214797ec8048a5eb98f60c2ce4143113feab0211dc850c5ed90f7a17e1285f402fb0f6d11b5c8daf436c21b650db48cff0340834180d08068606878349c1a6c06a6035a836980de2068d06a301aa40d600d67036601b440d4a0dde035601b200d0a3d1d1f9c01479123c05017df3050c428a823b90a18aab31f94816717cce891f02480142808ea84c2021601329ea041005185e859a031d018a50b3286325e61a1808180c0b9f030902b1809bc3f0b15e5afc4508d80414425c8118009ac8492422004c18200a113408e8aa780573a213c21ac11b4557e13a67cd0859a1e61a23b90a188c2f5f7c2187818dc0615437629efd0d0c091e0280834b87a8211d67da83c8e1f6e818550c2cbef002ccaf475f73c1431185e86d04368a33fc0d0206b503770f12c28f423b90a1885700473a24780a3c86b5467f836b80ddaa6220a188c2f4374a375919fe0d060376835b8544418a60802850c428a8f4747d543ebb468301b480da80dde02ccaf50108583ec0023a211d55302846c02300a4f4374c349d1a5c8cff0343036b95bf41681185e86d806eb018550c2cbeb34316be8b8617a18a50ddc868106b381b440b32860c04cbabcb82d0230bd7d26062953df81bb50ddc8dde430aa185919fe0681068301a981b8c0d6703688166552bc860c02f1016e852e6af2e0b408bc61f42a34180db00dd6030aa18590c02295e05af21665170e2bae0da106b4036901b880dc80de602cca17e10c648c0603008f9c00c2a86e9548f033fc5796bc6706ab0357c08da04de09d308ee460b015c00be289a715c60a4a5091c239e7a3af992185e86d406ef297d9e61af9847c9ef7f60b408c2f42c7016711b4c86d4436aa33fc1a0c068406d7037580dca0615430b218b40c0226a50bf108ee4617af90918de3e1c030aa37590dd88d06034301b501a5c2a2a0b3908ee42862f8b40b388da6436a21b5919fe0d06034301a441b5c06ed034a837580d70061554c4014790c14091e547f08ee42862247c0922051e435aa35b919fe0d060348836b80dda069506eb018555310060a547f0401447721431185e85150637814280c2a86e94375237590dd88cff0340834180d0c0cfe0352035380da80d2e026101671123e04754216010986d5229e5020a27595e4cc23b90a188c2f4314a1bb50ddc8cff03408349c0d6a0da603748359c0b388615448f8124411ce851e42730265c50bc23b9185e85450245234bd0d308699434d233fc0d020d060343034781a4e06ce06d301ba40d2406d1036c01bc07b683dc81e61a18550c2caae814c40f72878b21672185e8c6e0b3304014617a1030103e0f6e430aa18597b728c6e02cca18a50ae00602060301198473c30bd0b38862e0314a57ed535cf47469b8f30e11dc8926047f8f58d0be805f61e61a23b90a1885a042e902e7c7a3a0b5e46d7236bd0db086d9436d233fc0d020d06034201a180d140d1e069381a980d6a06b9036481b381b4c068d034f01bd00d4a0dde036401a1455663d7302ce2f60d0a2a04960284bd448200a30bd0a8a3d22424d2187818ec8469046b02c790c24041445638231c08ea883715bd08ee4286230bd0b340594059701264125c0ac70314a147911ceaa78062f014004f66119a11dcbcc35e8e8f5750932092e798d08ee42862f4b90a2a049602848f5504f968cff54d70c2f5e9f016710c5c0c5f030b21ba50dd486ec467f81a040d0c06a4068b035381a5c04c213d1011d1085836a914f2bc9986d32369d0da88cff0340834180dda0d1f034a8375811ceaa78030aa185955d00c0608cd050c4617af4810c3c3d224683037580c2c862e062f016712c78147a0da811900b393cee42160f471e7c4ea807a3c10050a8a3ce042348f4210dd286ea46eb21bb119fe0681068301a1819fc0d9e036a034b80828859c4bb6847582d0230bd0a8a0615430b218200c6c2a7705af236b919fe0d2703670369808eaaa630b390c2f42a2818a5791c06ed423aa33fc0d9c0da60374aa659b548a794793289861e620f38108d43aa003c32223c12ce050515e2af19531741681185e85451e630a9ad19fe0cfe034601a741b5c06ed024d218a555668694434aa34b90d020d060343036780da806ec02ce218557904185a0b340b2e79853c4a1e8f3aa01eff050c4617a1134791c04744473aa9e0085808b61b548a794793289861e4e84dc50c5284fc04ff01bb50ddc8dde467f81a041a0c0d0f03580355c557e0435426f01080139c26621d5001e19111e09677901050c5e4b81408178c9ede6c1a3c4a0ee1050c4617a31780c040c06028f211990d6c86811a3f050c4617a349d0d2a8d2e467f834180d0c06ed06b701bb0545c18a6163c86084a7b047646172a891192e864c43210321c0ca00cb70330019544c5c08fe4260013410918abc5431a011d9185cbb79151221875192e8b162d4505a042e285f1832821945194c8642064383238192e0661032e811490980161b576f062e163d0ffe025101c780eb00eb603b101d981d9c076843b501d790ac03aa00eb90c5e0c5324e471c304015d5c0f101104e0ece076b01d790eb8855c416b0ffe1e1ba3abc0eb4076103b283b3d0ed23be51d6f05a04617a3ff8782285ad02fe02fe80c4a0626061f03f591efc89d61e122416919fc8cff0374818508aa423b97824059e459f213c00fda86144374a375d0dd88cff034201a1819fc06c00697011d125cc11d6261cee021ffc3c0842ae0aeb10f8807a503e103c9877ca1f1611dc8c2f47ff0efbd09ec04f9027d01c981e3c0f1f079703cd81e6e079d43c8a26d813ac050c4b74234181adc051e426e026dc41c4858e77883bc85dac0ef3477aa3b131df283d180f200f777659050c5d8caef4d0a34105a48e501a090d0a859e459f234180d0c186306ef0eae90db441a60bac079a76cb050c5d8ca14680a2c09e702793bcb83c703d7ddde447280b3cbbc5167d0ffe03ce01f95dde4ec38617c1431185e8ffe0394839981cde073a5dae8e5787ff0ed940f640fb603f301ef513ac04f007ebaee9120b48cfe434121a1519fe0d060343036980dd20dde036d01679167c9ce35dd13ba002cf22cf976deee721b4cbb80467f836b8e71c23b9185ebb8e430f02cb834163b73467f834bc1b5c048a4e718247c631011d611dc8c2f4314a163877089ce3436c2496d1a0c092e322908ee57742c62076ccd5e6080286d44852a34181afe10a9442b0542867b219f10c840648064b8329d4f44349c0d7c0474489504758376a37790de08cff068301a181a4e0682034d20eb849704748286230bd76b03b3b451f01ea81ebc0f465d8ca14680a2c09e702793af58286230bd0f6807dd07e781ef97632851a028b0279c09e411ca02cf22cf930c6186f468301a640d4a0d4f035501b481b7e06e206ef0eae92d4085d005d33ae38200a168176588522052303d581eae07b003d2a26d8765a850c426e0ec7476fc9f848c9c2758136c3b28498207bc9d898ec64648487b91d90013c01efeb97870b5050c426e01dc110fe088f14f7082e1b48c14312dd08d061d8a213719174a625834cdba83dd419d953ca86480647a0b88c31861bd1a0c069903528353c0d5406d206df81b881bbc3aba42e802e9820d28dae46d7a33fc0d020d1e0693834fc0d7c0692035e3ad588e501679167c98630c37a34180d3206a506a781aa80da40dbf037103778757485d005d3041a51b5c8daf436d233fc0d020686068f0349c1a7e06be034901af00d0a105a1d6981308c474100511dc8c2f54e18eb1c09148599448f818e011cc88de421511d88200a23b9185e88ff0597024b80c5288e642c6011990812041e053705408617a9f4883ac29bc0aba3aaa1d4ba16081ccc076103cb01ea80fb007d903ee81f7875401f0a09ec0726075783c781e5c0f36079b83cfc0f400f265d4d026d86f0e24e402190daa5c70c1738136c0432748105a04617ae99517ee05fc05fd01cf00ed20f3e07b381f701f9c0c3e031083e3911dc850c44db010c86b4c24e41d2001fb509ea061442770275c0dd286ea46eb21bb10f02878c467f81a041a0c0686069781b401b3c06d4069701679167cba67024521665123ee41211dc88ff55750400459fae24472d4395e5d2ba2518128e071d075701d800eba89b602193945820023ff8748a880f038f01ca41cdc073a473b82758136c04320278014311cfcb978426e0d83439041001167eb9d9451f81481cabc1001167e8c2e5bc38daa455c0b6181cf6219080c820c96064f019400cac0cd70339033d819f6262e12270b6f50c988c870325019380caa066a0677033e80a1c051004ef013b40c2006111d0521008088a0530045f829d9149c05a45d07aa7e173da05460547018b030ec11d911fca995443f015182464100108ec8b3f46172102108d0043e0527829d914be293702d2223f973ee041842da2245c0bbc39f0152d0400459fa30b9082c05b216dd02a5d0c3a8a9f02a8063582f2a99c820023ffc192e066903380a505126e049c13172949c0ca28c87033603398559c040853310293c53e2114a0a188ffe04db010c87396876207ab03eb80fb48fb7027803ef909ea360f72f10c2e47ff0e691186c076a03da01fa90f8cb69a44772143109ea34dc5cbc236b90db084dc067f834181ddc8d2706d301a6410fe1e76444781679167c8c974326216200c840c870328019580caa262e1c0084c9d515c14311ffc399603c901d780f4a07c547c38de1c6d5204f007c7ae5b009eae5e21ffc398b43ac01e380f32079c4278014310f42b830427ab97d9bc38daa40a188ffe04eb028980a2004f012ac8e3851ebe07e543f42a5a509b8e5e208008402029805acd2a1c23b9185e85d205cf8d37122e406d842cf22cf91a0c069906ef3893828621371c71c14311ffc05d603b283d780fcc8fcf1315a136409b8077542193691820022cfd72a48a3f029002d1c0e50078d03d48201c08082a060f4909d6020022cfd4ab209b602190e511128c0947038e83ab80ec0075d5520897e820022cfd1ffc38c71c9301fa80e74079c03ed01f940f8ab6a914f28a90409e0375b55bba261808040530053b229380b4884b604bf2289809dc04ad54a0aa4b832c4e40c70b4363f1b4d0d91409e00f8f43d083ef86d520a260287013b852828c97432621908190e06410328032dc0cc00cce067b019280c9c066a033c8e415130c04c00447883a1af8cd8343bc411b4473c143109b838fd4737039dc6d221c8271f038f647d703edc6d223b9a0f3204f0706129e51b548e3c409e038e671c70f8743ba221fc4172888f064ba19310c840c870330032f90b541fb11ddcb1887057360d03b8a2cfd6caa0a2602870144009dc2941464ba19310c840c870320832dc0cc00cce067b019280c9c067917de01691149c0a7642980783c6906d7ca0802850c42d023ff80a440a46029201ca40f1c0f5607af81ec90f68040c1c5b213706d223b7e60d28d06034801a541b2c06cd06eb0e2ac1edcb6a91b0c389b8477230bd0c2a86165be18df300b3c8b3e5c09a18b811fe092e09b8a239d09c00ad708cd0f4e5c4a81ea111dca97c11f4281982c6811882b6ca1890932a1f20b9038711c3b0956471148765026cb856820021431167e8ffe04db010c870e8b85644a3012900eb40ecf5c2d21370144c051003a9221fc130ea33108a9050c427a826d80b9c0ed770ad050c47ff028f80e500eb603c681ea40f5c0f5e03d8a3d980f48b862427a817383db414310b9c07b65c2d213701dbc887f0447a9d19834a34180db00dd66fbb0ffe1be90dfb44ab2384c03f501ce80f3807da03f2b7cd82862e1051cdc0e6f073b8dfad09b8072054ec821fc0864d602707885d603cd03ebc1f9edf360a18b7eb426e026dc0b9c37fa1bf0ac620086438301c1723eddb0741e786c1a1db66f0e24e44777221fc41728c97432621908190e0650032a898b870328da6436a233fc1a0c0dae03768375853103e9a0b3c8b3e42c40e00470268b271f4d08ee4617a15146af219a61bd6a90210c2c8615467f81a040c5c06ce036882c790b32891f02b808e7823b223b9124c092e047f2239d13f490fa167e8c2e42d082eb80bb20c37030e03e1d0ee8887f0447889795584a7760a1884f56fcb25591834a34180db00dd61bee8df886fc285ce0fd129d91cfd05ce03f603ef80f42df360b408616430aadf0c6f98059e459f2bba10dda8cff06e326a8839481e381eac0f5f03da0de1d272430bd1b4c86d5467f81a100dda06e50314a18b45fb430bd18dc063602cf240202fd410050b408ffe054f0dea5148c052403d922afdbda480487a3c275c0f0a87a84593011b40b3cb5a20ae508ee4617a34bc0dda412a0b408c2f47ff0de710bf80bfa07eb22afc22a8850c427a818512ec6375a0a188ffe1b9401fa80e740ecf03b401e700f3a07b103ed03ed80fca07e61baba2adc433289b6027803f5d09eade160ceca9e753cb040047ff03f5d144c050e0219013b856bca9e51bada100849c809861baa2325d0c98864d43210321c0c8a0cb7033001960196c066602600950d4a340a4e053b2211c4cf414980b142a5a08028c07030b21ba50dd88cff0343033f81a5cd68e1ffc360d0eed053c4298960b8faa8419820aedd3e114e8454443f021fc09dc952e09b20ffe1b96013c01faeb72d03dea157435b036a91b2a8a79456ee8444025a028980a1c051016622325d0c98864d43210321c0c8a0641065b81980199c0cbe066f826790980887f68691ce36af90ffe0216010c83e8c1ef60a188abf1b91a956513ce509e136c050c42d0230bd6d86855d04cb8dba50858370445db02edc4c5687bc428d07d80080288ee4226816791b4c86d4467f834180d180d870854a1561156c8856024a88968477230bd6484b6cc1b750aded090406200c57a10050a188545028d013702dd08d06036101b141b3e06d406df81510167c8b1e4ced067a1242cdb902864c84c0a18b2425b700aded49c09721436a21468ba2423b90a188c2f4244813e409f409f7075783c781e6c0f3f02410188009e007a2427a81750635884dc1b06a0bc86e321b9119fe0d06067f036b81afe105a08349ce9820022cfd6d3c84321b4e228fc0a40072803c683c780f5207aa07af0419831be36a90286229d90b9005ce03db213d44854a47f02cf22c987a7c11d90cca86664321019140ca0064d13170644cb4e421fc089c4e16402407bc6c3509d66d3304f01f7d04f00fd9050c5b47a17580eca0fcf1315a13700eea887f02783580820022cfd6c34b66d44a30251c0e3a0eae075781d800ec210660c6f86b600a18854504bf213c013ae04ee02e403b5d0eaa8ea75398a90a94a5a8c0603020d36d09b806ea45e3a1a046df4d778167e8c2e5b2222eb8175e05d802ec830dc0c380e6e03ec0419831be364e1b2a82a5d149e3656425a0111008a49ae509a12b6308010669433521908190e06500326098b96624143110fe0774426e01681132e363e05af2938809e01fa26c568e6608330637c6c5804f01cfd05a042a2817a80bf285fa4ba382f18170c1d744e78216540b2c0cff121e8349c0a88055a55561ab89a6e34e08286230b96c32861a061b01f7420cc18df027801fb169b823285398a93450b1004dc02c6a4c7900932428278361782baa4dc82862d8310b040fbe48330637c69b82731426e03b9910fed6026bdc358e14f2893906c0c89866b010a260287013b808a88c974326219350c840c87032281904196e06600667033d80c94064e0335019e40ccc04c002002b2e4560210220a18843e043f021fc6bca879603d0a1db509b8a0e253ca2bb752720289809dc254b16f908a78200a23b90a188c2f427b013e413ee0726079703cd81e7e04821ab7aa79409e007a245130144013ae04ee03bd2d6f9087a087f15dba1db9084004dc084b295590d6a84ae527b050c422a2d108192e864c43b721908190e04dc0667019a8212ca730054381ad9167c868102c409eb50bba15321ffc0e76455f872e87ff358d839e03cf80fb8a796323e11d6523e369a1c2c870c46ffa1bf9164c046d023235908200a23b90a1888af022c01cb90e38873145930128411ce9ccb0b3d0a26520f0715455f870883dca2bfc74b415e470bc383915fe37be5f6e8579057f874a94452ad0871ba2bd83984ab900a20d5b21b3e06d43455050c42508415d12fc1ba50dd48dd6467f81a041a0c0d2f120401b504ab62cfa1c0c1ff70f23323b648533d642ae8d4190ae835535aaa0d58c6ac2b5121f7d0fff15d807109aad81e8453ca3432424e8ab643a8c3ffc6a92857a02c00ab40575a27ee0e9535341cfd354b073f03ef80e3407a114f2893906a8c79da6a2435346a6b0f2f1744a127549dc1001192e864c4326a1908190e0645032083338197c066a03330bf350a788a774527814c42044d4a9a8d4100108ec8fff022b022b80e6a8580071ba12743cb211c20800847647ff821bc0e20aa24457d0325d0c9a870a4321019140a4c0ce703330939029e43ffc6a2a858007978c89d744cab40144c29e568850476461723ffc160c058403eaa2be80b0007c9474b21498093a5c6e08ec850c47ff03ffc69848455023e037b80e3c07260394839980e6a8e6f039d21cf01cfcb4d50396a2afc40181fff1a6e08ca1672005881a702146809e822d913e2292810e4485dd02c6812a41cbc8526480d242a523f81679164c1cc249841682185ea328521522fbd0c5c06043f5934cf022a2325d0c840ce7028734cc850f0d3316456339e167e888f15122325d0c988642064381980197c2fbc5d1905a04617a3ff81ffe348b42fe02fe80c4806250313038bc0e32073e079f01f70187c062107eb23f1d0fdaa9e51a1383e39157e3442447721431126c049d131721d410ca08ca6427a81908191c06144334819a00dd28dd64543833fc1a0c0d2f037681b500b3c8b3e48488162009148a9642c6814983e6cd20d1c4c079a07d78a7946830b4325916329387ff0d1cd0df4075803b101da10ed8a9e51a3c2d0c96458ca620a18b442449b01274645ea4b608008476459fa1681185c8ffe07ff8d019086c086f021c010e408fa047e037b01c040e08070e038821c550e34aa24464ba19310c840c8703300335c19ce0cf6065f019a8533404c5430ea1774177c05a442de0d1100e108abf13a287ffc16bc85d20ee5a7c482f28297c2aa41151192e864c4326a1908190e0645032083338197c066a065b0199819be2fcd5a038400822a2325d0c98864d43210321c0c8a06410330032f80cccd066111e2a2454f70325d0c98864d43210321c0c8a06500330032f80ccc262e028733ed8d6c0289808008454464ba19310c9a86420643819140c820cce065f019a80ccc0cdf17e6a93919f9c1001167e8a26022a2325d0c98864d43210321c0c8a06410673832f8196c0666066f893905d1605a444ef812d412fc84aa0204214c52a7c1001167e888f19ed810215ce605a445e70cf84269417902fc41798141c134a08008b3f44b78170416fe28e408110b3f42980b9d40b48ae772d670ffe07ff8ce901fac0715038b01ce81cec076803ce01e740f6407da07db01f980fc487bd47eba996867808ab719d7a187828623ff867628a3612ada34bd0d32869a467f834180d0c06e9036c01bc039c6ab966756855c14f28addd088a323654490ffe03e2a8040401810570e7187b08e74c3ffc671e3378421b01bd80df40701038201c380e208e260717838390e348560057f017506720337c04ef8def99bf050c828623ffc08aa0dee038f01c980e520e66039aa39bc0e780e57473f2158015fc05d419bea28d985dc720d0a1884f5093fa26dd514c3ffc66b207e107e381c440e6c0764079781e600f5a07d503eb03dd90fc8ae8942ea024d8093a262e43a62868c0ca08642064b8cd71156e0abe1914a51d87ff8b72c652a3e1a0a18b2b3432ca1969196c86420643819140c8206500673819280caa0cbe03268ccd91bee0e3f03ac01d640ec40ec6076703b580eb8876c59018ca600ac005d4022a21141617a84f5197f8741932f014310b408c2f595a8cc6116ae05da05db03138189e0714039c81e681f5e0c3f03de21fa56526056002ea0115108a0a62b45f7a14700a3406e446830cbfd9364cc55126c049d652d050c54838115108a08ab702ae0c74c110c3304451b014700942294d18eea277c4df0ab8f63333242592a0ca0863bab2f54200211d9088c0444047f21021095408b702632152020c4100108ec88ee4286230bd0a8a05d4196b238181c9e0482031003c990e8aa266027a818592dd08d060223011101b3e06d4047f21021167c8588058f212310c0a045d0ef50400423b21431167e8c2f5910a13d4631032b7191221c25088c04441745823f9081085a454cc012a80b780e16426329b00544c85dd068302fbd0da80dde05eb8667859f4100564d423ba1efc8560640132414673a19d10cea867643210321c0c8a0648064b819500cbc0cef0673019f80ca40cf706478c9fd126c049d10d18ca4c65303296479f01f7131741d600ec498ba6528855c645321996523079a07d7a62e994681e440f740f4762e3328a19442c8807dfc1e3863a6c8a26504262e427b01c081c9c2b7b0f250e1e073383cb9836ca41c08a88450455b8157064dc326842c1038781cce0762079703d581f5e07b943e0a9979418c3df94ceac2ea0e9c92f5215308af022c08e7820022cfd185c8ffe07ff8b730088c04441745891350810adcf425501330099c097e426322e79177e0a275b9d04004200a23b9185e858605878387c0e6824e043e12369919fe0cfe06c3815650a6a04144222116a83c8b1d7991822adc0ac0219943dc81e4191c41431094209df1d1f322d022a2325d0c988642064381980197cc19e144cc82a09ea1d06136e49fe4c5c865043210325c111e114a1eac262e432828cc0f3b41431509489b7642b071c642f08ee4286230bd0c500e1f039a012141d2e84f524a106f815bd874895bd849fc3a4414310b408b57038a01ce40f78a62b43a7214689824a41c62de0454422821570110c265e6403075c457f076c98ffac2e87bf4c7d463dc8582070f0399c1e5c0f5607d781ee550621f060a188df7071f81d641d8c0ece1860075c82d0230bd63c085da05db02edc0f7887e943e22175017de8dc6467f8361d2f9cc74c63b80fbf03d1319684772c761091209d663a109d663ad07ba62e331a043dd2175188a439581e3e27d01edd08ee4617a151463408e060727812080c40079143d123c990ba82b8f04ef81d152dd0a2660683018590d8406c506cf81b500dc80544136682cf90b3c8b1e53722301c0ad40cff13ce01af82f942fbe0a188545028f29cc00d6c8d6f459f21a040d080d9e037289bd458f414316328851c02508c6594df089df02ea01c700df09d7e1efe8e7f5f6b317158c8039fc1c6cc37e080288ee42ea0c5f5115e045818c40239cfd84349d0d2a8d2e467f834180d0c06ed036a01bb0167caee80b3d040144772143162e4840a024081c255d8a8a2e028c826dd8b14265d88ac383c0e58bc8e192e864c43210321c0c8206500330033380ce40cf6067d81954197cc336080288ee42d0230b9185eb115443b010f0081a0e0f4384ac37408a0844605138143813be09d7027701be11bfe86fe5296a1ba50dd48dd646eba33fc0d020d06034201a881abe0d8706d701bb40d5c0dbe036a01b90205a06c0136682cf90b3ca4854d8f229fd0a8484b802c402c7c0c70060402f202dd80c5289c74315022d808e204ea46078c4610c840654024605c4d0ca28ca74643819200cfc067c52710c2e467b033ed49c4bfa5791c100511dc850c42d0230bd0b0405860587818a01c3e073407ab81214188c07ba47dfa9381529ab0dd06d321b510a380a2e04db8b6f408a08cff0683049400f848886067f01a440d440d5606af8361c1b5c0dce06bf8375839d2855953668667416bc8615430b2213c183c8604025c011b9400cadec7c7c13b877dc325d0c9886420643819040ca006600667019c819ec0cfb032a832f8198c066a067d30888663019a819f4050c57e6299786174308846fb838fc0eb20ec6076701db10ba8230a028625a450a389d7e080288ee428621681185e854502d6817f017f406240312818980e32073e05a7016a4187c062103f6a1750184c86e94375237591bae8cff0340834180d080d2f037001ae81b7c06d4037201b004ab60bc7059f2167917ec8bef44db817c50b2c0aae0245229fd0a84858d2dbf050c42d02c1fd16ae0714039c898ad0a38051a5eab3079472b03c7c1edc85d41833a2bc9835216081c3c0e67079703ef913ac050c583621470136e127f3ca92b7b0f8326a414251e549833b064847721b51422c2cfd5d162fbd0b490b3f45438ba2c0b4885bc17f38c1701cfebeda11dc850c4617a17506066303a1825213e409f409f707932becd110c2687027701de909e82b8f602d3040182201c244e3e255b04cbb00284772a0c54e6004814e87050c451b013d05580ab7b427706fe8200a23b90a188486040b012005d901cba08008476447721431185e851c028c81468136e3016424301cb95f6684440223013b8081088fe4723212a8533022a7026328acd1cbe85dd02c609b003edc2fbe080084764477230bd600489f607030bca109dc0444022301de9081088fe54cc0277c1e4e8745423201814bbec1001080288ee459fa30b91ffe2fe9443b010f0081404810384abec8096a2f7c422201118081084aa04bf21319144e05bd02df02efd6e6ca0c424fe84420a1885a047dfa93810ba80da6436a21b5519fe0d060342036b81bac06e505af2bf4d0a3406164302013b83bf41431529a8bf6427a0177427fc1dfa5b8e2cfe0f2207bc03ae01ee81e8e0f7e070781cb01efe8b3f5745816914cbc2fba1791a1438111e04b55ce9050c451b0147137c4a5e8747c1e881f1e8e3650632fa3450f8100108ec8c2e42830283811fc861d458b02efc0c58adba426321535082cb50a0a188ffe17ca239581e3e07b003d921ed41e8e8640115e22bfc15fc0e8e42788f6e8200a23b90a188ffe04cb8bd9508220876021e0243c09100714038b21c64081404810707a1c250c802f7c457f82bf80df084f11c6d050c459fa30b9185e84f01745838d90b4885bc025a8134909dc09d602f2017980dfcaec54d9b81875454e051c02cf218a8e27414310b408ffe17a9a2d580b58073903f321ef10c80262b428e0146809e007e9457f04c1013be1d3a0a18af1e428e014740a342f1f57a521d715db05a46080288ee579b222bc08b00486048701cf80e58aeeb0278039fd09dc09df04eb839190e3887244473aad5d296cbcc51efc84f0133a84c90e8acbca10f74a977427801b511f7e8d06057f05ba0ff0413c013be21a3179101e4456f63dbe26b0074843a2a83187ff2f1a978e213c157243ff85e0e0fd6073b01da00f3a0fb603e2a1ef51ffc04f007eba99685e162aef44ef8899874f414311ffc04f402770eff847721431185eaef642c283b180fbc07ba42780aef81f7e8afe135ba403113cc05e410120788820022cfd5dc80408573981691167e84b50255013490b7a25fa15fc297942788e7f8617a18550c2c8c6e52bf0420176a238fc0eb20ed603ae21d795db01fff02fd217900968134a15fe0afe03a0a13c43b64100511dcaec0424301cf8102c0480039621cb93d3e850c457f0bb1509e804ee1c8d05a0539809cc54e8685a54e1905a04617abab90bf8050c425a0134909dc05e403c0a17e90dc88d0606eb013c00fdaa675027a06168200a16815d1a85bc04b7813490bc805fa46e321b9119fe0d06067f036b81afe0dd6020a22d7909dc09d604ef8275c09e021a31747214b4150c905a03a283a191d0ea52d0ea30791548f0b3f42d222ef812ac131a1ffc0fff03f081f891f8e0711039b01d900f3007ad03eb027580a1c05101703221fc5c7ab9c615ee3e7e167e8bbe56bf096f05e704d285df012b0263410011ffe04ee04ef8275c09e00efe43a621e2555c807e45728a157453ca045452720325d0c98864d43210321c0c8a1ad80320832f80ccc0cdf1096825f912ac04aa171fa971847723ffc1eeca1a31296a1ba50dd88cff0343033f81a5e0d2e082d0af3808e88475423501184245410210a62953a0b408fff02e4013b813be04f0077f21d310fc885d402e902e7c1eec8b5e42ae836b90db086da54f28115119fe0d0603430325d0c98864d469381a640d0a0642064381914579c0641064b032f8196c0666020021005425a097e44ab012a852e2840842988108008880a77420a210910ae808c6046708e7828623ffc1dce84dc16f82b7485ba2843e043f0b7081ffe04ee0278091e40fc885d407bb21574114ea514064ba190926043ffc5ba42dd156f483dd90ba804f00fc9055d16622325d0c98864d43210321c0c8a0641065b81980199c0cf60325019380cd4067903330130009dc09df165c8ac04824417205b7c84f055bb2dca080105be15aa861d96e28c2e9133229d8262a261d0a92aeaa0b48970c42530a0e02668a66830ec11d9088804460da7104884eb2db882ae2941829a811282ad42c5809fc12321ffe0997169d03e190ab8088f14f28b5f514de2d5016622325d0c98864d43210321c0c8a0cb70330033d8197c066a0677033e80ccc04c00200230b91ffe054502268289c0a1c051015e2a1345599405e405e782f380c3aa97142ef0a4301f2cad804f07a211c14ec853a5259815d01f3e87e455b1234194b6430b90a9c8c565ab5047646172b54059888c97432621908190e0650032b032dc0cc00cf6032a832f8198c066a0677033e809800a27028701440578a84d145e782f380c3aa97142ef0b55811fca0e816ad231596a0412d009742b4814ac05b4843f02c580a9c848c4316214a96a1424dc143c262e432821945194c8642064383238192e0661032e811490980b442167e8b664273040042a6215390aa4295844230494828623ffc153c2bcf5a610c2f45eb87eb10c5285e215df86ed87ff8b22835b029e516598b3341eecad01449b81270143c262e432821945194c86420643832380c920c970332819a40ce006780330819740cd004c005438b3285a1e889e1216a662820022cfd1ffc0fff054baa42849868a96458ba17810804267302d80a45429e4b311192e864c4326a1908190e0645065b81980199c064a0335019c40cf20666026002a1c59dc850e59950401459fa3ff81ffe2cc342ee817e11b8c8dc7467f81a0419fc06a4068b03538098404c8426529e890950041c021e824580828a90a054b21080162e85e0565a216c008308ace0a790abe0fd7899ad63642cfd149e0a4e165a216910888a34e2d3a9292192e864c43210321c199c066a054382a5d087c087e49810444025a0a891192e850e27112b5320910bd702f50801858268b3f4617a2d7c0b48aca3560ea33fc1a5e06a4037681308586218a611dc850c47ff812d457ce8cff069781a901b5c06ed02610afc549c8229e07bb21f91157c268553a501b954f02a7534342012341ade147a11dc85a04617a3ffc156e055d07bb27ebc4cd62c6c45eb8af090bc40bf646e32371d19fe0681035201bb41a2c0d4e0379013080c5284c853d1213290b7404900c65040142d0230bd0a8a05fa46e32371d0dca8cff034081a100d4806c106c381b401b5c06dc0376835380d740d6f02610151058928bc602f1018a516bc9f7d4637014d04d9a8b8f4597810a4d54c100511dc850c42d0230bd0a8a27ad42642132911fe041c0246810510a3c85350eae215610ab4863a02cc210940af0054145bb0a5e8477214311ffe04f004ef813b813ae07e443a623bf90f12860104af0283c0990848a46a7a11841a0c0d5e138f0fff0374813c013be04ee04eb81f911dfc8789549da52d8200a23b90b408fff05af27eb11b5c86d845e3033fc1a0c068a069f81a980de206a50261013214f4484ca420e0124012cc86324278030183f24223c52828c974321032dc0cc004c0028704d1828623ffc12fc89df025401d310990abce06a725bc828f414311ffe06ad035a837180dd2051e45fb22af81eeca4e404bf213c013be04ee04eb812a00fc8874c477f21e250c08252d423909c784ff22a8847721431093caf1e11dc8c2f424c818e850bc24fc24542af87bb4223c52829388192f05a042f50a0d0fd6459685fb414311ffe07d642509fe083a4a2bbc3a54aea55db410f95cb4100108ec886e04378451873f215e839841c690af4385e2cb417e2093a1d2a0ab8055d1edf041609190c974326219350c840c8703228335c0ce4066a03330ae74532cab26167e8a4e054baa4280b60280b42bb053c820021021136cad4e185e8dde037a8ae34314c143109427ef20c12946e185e8d27434aa34b919fe0d060343036b80dda06d403720a9640dd8298854ab06ec53112a59534f2aea0e591fff0b6f07d55414c80483dd43ff81ffe07ea07eb01c540e2c073a073b01da00f38079d03d881ec80fb40fb603f281f980fc48fd744eb2b5e95a9840882d02a5790b4aa89a0b62131a080084d90d6c0a79456a60408533b2b54837621a186974164431acabc95a5c19050c88864203228325c0ca419131317296d820a810f85650ad160a1c04bc10f093858200a23b91ffc09df04eb813b855de8e9e478b23bfd0dd286ec467f81a1819fc0d2f06c70365c1a5c0414446b8239d08e8846402308213c158c048a54be07d287ff01720144c050e02880277c13ae04ee022a23a791e2c8c974326219350c840c870322832dc0cc00cce067b019280c9c0cbe0335019e40ccc2b0703deaac05098084aa1096897e8200a738d0db4925b43430235d4cbc30b9149e0a76429e2abe1111e04d145e7815414a3411d935f4a62d0e6901061122ea3520a188ffe02509e1087ff0275c09dc0f1652968eff854f08664fdbc30bd0c042769544d29880fa50ffe07ff886ec55ba1f8a0a788a77452fa952828623ffc0c800c7e0fc90fff149f07e487ff8ab4c0fc88afb0f9d0fff02bf016007cb41d11093aa41e088a053014fe2a248218010c8747c100108ec8b3f4437021bc1c5c21bf544906420328262e8277077c8200a113408e8aa78042704358477215140b3c8b3e449702c7908c8239e080288ee42268aab0112e8414424aaa788200a1094085011d211dc844d047f812540930044815310aa7119fe0d0f0693811d154f010d60802850c42d02151419fc0d8e06d70379c08288ac7063b2a9e10d2886954340834180d940d9e06df035b80da806e4028f216710bf08b1e44638a9f916dc0b6f15bd05a042a282d79178e8b8e04c7167394f1040182d02151416dc0c0702fc2371d0dca86810342036780daa0b1e0b390545069381b381b4c06e90473a16710c2c8ad7163d0401435421aa519fe0681069381a0008e8a7ae11cf06a50355035b80dc8a8d20c52861642d0230bd0c02062e0316816710bf0859945eb01b4516bc86811b5f04f004eb813b81efe878652968ef78c80222392a14100511ce8475421308de847721431185e86310503016712262122a0a1885ec02850a8b10bf096920a3d0616462f051e94fd050c82452247c473c15802dd08d0652b305a0436c26ba822921450228c281828f4a8791ffe2a1d1e5f2a1c457b2a1987ff81c400e6aa85a1c2e073003ca0a7b94f0426d808640452464ba1931502286420643815d45410866a029c0a429405c335c0ce4a656136c0432053b219950ccc86420322819400c9a262e4fe50a764547a99582f6014284d7411d9167e8aa742aa2249d47041114111c998a14ec8551148528088320a19110c840645064b819484c5c229a0c900c8f53c124db421f021f9279c11d10834239e0800842e042f8408864b81978114c8511098b05ce1caf0400459fa28fc0a400521536b087f076f2662820022cfd147e0520029083b7909b429b1449b898b90ca28c870336033994cac23b9185e85600834a47285000059e459f21b61164e05940683012291bbc635a152c8a9742c4017754c7c2299192e864c43210321c19ae0672067b019a85320a65611dc850c4617a1a640da80dde02ce218a50b1c11904284848a8447016402ab427ec177e131613f499e20d0a105214be0c2e47ff82a9d0aa88c670b25088e20f906d40372016710bf08b1f02f20aa682b0288982d0230bd0c2a8616460b018244f5e2d7a185e861542b80182431ac167211ac05940ae50af60f71072c457f871c8477230bd0b0a05860b3b04c844d305f8859fa3ffc0fc00fc60b49266208a906c60372015842fd42cfd185c8bae02ec81dd11f0e84da043f813154662a5060c5c18a60b4086d806eb02d79182c1856528e143208008b3f43208339c0810852a0b490b3f4527014e00a6028df0b490fff07ab81f590f748fbf42b026b7836a29459485061d82cf22cf920ea850950c527f3422a210f927e42bd83ea433fc19fc10521ffe0f9f42be074c831a861d859fa30b9111c049442c802a7c52140a9745d7061d8643864c87ff81d912d228abf0ebd050c46a7835b80dc8108a45e301408099485f844d3051e867f8d9782d021ba51bac8cff0683036b80dc80b5e45eb05f88200211d91ffe08fe458ba1949159c0645020c1d2982c481800316430b9152e8c57152d04764286230b91ffc0fff027b027b813de04f80381039381d5c075803c681e380f2c0f2f43cc81e680f38879e079f011e011ec064004ef81d11094228a4455b82afc0ac0079243c8226d946b410f8149e045148460a7682e0042482002339d0cec8642032401994191e053c4527840893fe013c146942b3845f425bc4cf43ffc515ea55c464ba19350c84064506738337c49c828c542980953053b43ffc0cc027f74803219310c9a843e05278321c0c8a0a764325019a819be0a5f0b7882bb908308ace0447813450aa02a5a167ea8a91414093905042a80214ef05300222829dd114e9d6d49c9050c5445a13600a3404dc03b6a21fc511e0454464ba19310c840c8703300339c197c09875096812a8133c8444200d055c02ae81e492da01e4209e0a1ee15ec1e5211dc8c2f4b742472820d2925b468302cf90b3c892e034c837782d52863a2095050c42d021e8509ea0580141c01e490ab8284a03c8226d813ae04ee078321de5509e85d205cf82d7922e40dae459f233fc0b100dc650c11190459716a984478229d192e864c43210321c0cc0066a04cf21345096805e40803217e5087c0a4f02ee854e82862a1014a5a8a0f0b910dd6847725ba10ba811ca068302cf90b3c9075424c82cb88c8430bd4a5a8dd6468301b500dc80b3e4b4a059e8fff89c844e6285d220c90bc605af25b9c5fb41431401820100fff8a0a50a38255b4cd01f72882ba4a282002339d0cec864203240325c191e5ada136c24e413fe053c836aa9d6822e486840372a7688617a36981b8c059e459f217e90c700594334d0c974326a19080c8a0ce70333280687ff819a80ce20b17152d087f0bc10b3f5259829dd0a788a5f2c1704de139d0699534b234180db041a60cca86664321019140c9a04544453a10f8088a401a4d1611da08a888a7443f02238803410014c6e85261329a10f810fc252713e1210210c9a85300322819993d5c30bd1e8ea53002ea029fd0d7c8d7f467f834180dda06d40372041d50b3c8b3e45fb22cb8b99c2adc0ab8055d07a3a175115e423b90a188c2f469781bb409148a160c530abf0fff8bf6822a2229d087c99560a188c2f4374a375919fe0d060376835b88ce418590c6486ea434086f28200a15140adca4520ad906010c53041a08290d1606a727a282bb0149829d410050ae28ae6442b05368292814980ad81f2a080285450226813290990841c088305a04617a151416bc8dae467f81b780dd20bc74316861682d0230bd4eee27811271017e917ec8b5e45e3036b90db08cff068301ba41bbc0615431b062982d0237191b8e8cff0340836b81a9c0b5e44c7a16e0265430bd4ed08dc646e3a1b9119fe0681068301bb41a9c0dd6026521855178c06080c5305a04617a17e917ec85e905c382f180c2aa6c20c53255b4697a33fc1b8c06e94d3705a0436a21b551a0c068406eb01b95391c1514089a24e242f10371d0d020d1606a701104265493890bc4095f06e3a5bfc264410d80dec80320b408c2f42a289cc51b8c8dc7437229b0019fe06810683036b80dda0d9e06eb02d790c2c86013f3f26d3185f05a046d321b510daa8cff068301a101b5c0dd6037289c8416bc85d2030b22db85fb42e7c0bd417ea0b408c2f4697a1a610d32a696067f81a041a0c0dc6037481b840db005fa45fb217c516bc8b6e031b0c2782d0230bd0a8a0dc646e3a1b9119fe0681068301bb40d740d7f06eb018590c2a860802e3018a514fe860214bd079103960383d352415140bf48bf642f509b9119fe068a069f81a980d7c06de037481859180e060505e3a75a8c56410050b408cfe06c7036b816bc8a570603818590dd48dd7434081a100d9406c0054328d9853fc2fd94d969dd04316836b94d82185a0bd405340ab505a04617a17e917ec8bd70fd622db80c5286164376a33fc374c16811b8c86e4467f834181b5c0dd605af2301c30b416810f74a4e042ea036990da886d5467f834180d080dae06eb01b940c2c861542fd22fd916dc0b8716bd255b4697a1a6519fe0d0606e301ba40db0242b0617a17e90c2c8615431b231b8697a1a650d348cff068301a181b8c06d80378017e94cfa2fda08a888a7443f0223847f417b42e8626ba0b408c2f527102d792d4c05fa45fb217a5250c1681185e85ec05eb07730314c162808bc12321ffc995e1efc8afe0fdb0b3f461723ff8152c8a9742c482eb80b64178219fc86824342a33fc1a0c068606e3037780db47dca08008476421f021f880a4996c1efe85790fa90afe4a7d0ffe03dea2bf87ebc3f5d0af41f4a0800a52749e90400459fa115149b60c974326219350c840c87032281904199c064a0335019980a78853a45bf098c80b4885b002d882a5d150e853002042106108b8263403e722bbc3ea42be80af41f220fd8857a1f4d075142bd074a92698476859fa8fe061741681185e8b5702d6017580bb40bb605db81770189c0c4f071301c501cde073903b281e681ebc0faf07e7816980b500c3f03110454d22e40dc646e3a1b910dca8cff0340834180d080cfe034601a441a5e06a20354035581abe0d6606c381b401b9c0d160350035380d640d9e034a837581ade255b12f925ec8cce87d192f681d3909e207e942bd07d1857b07d1859f216790b100b1f12e301e2913ac25e30276074e8477214310a8a25d4447f81264125c0b1e428f2239d08c808c70503a825812cc1326080288ee4226812292d64891f050ba11d511ce8426046f22c980972089709ad050c426c8961c0fd289e612dea10b04acc04300e9d08ee52b1012292d6489160248012440b1a0504026503e5d0eea887f12d581d392e9c07bc42aea575824e896784948845042ae01574110c0444022301f110f789b56429a855a8200211d9192e864c43210321c0c820650032b019b419bc08fe422301251119e040843e8a15880a52045c0306015a517fc185211dc850c460f813c40e9c84f20ba701ef10aba25664216095d50932092e12b0a147911ce89bf09bd08ee4245212400922058d048f813281f2e88e743baa149808da087f0d7d22a782ccc23b908e884754235101582ca07d1847721264125c0594030684e8844788a78477294c4286414310e8284a12d23050c43a2a1284b7f42cfd0b4884ad02e0897e87ff829d914ee852615dd047644438640011fc86504321032bc0cca946a49fe2cfe196c99004322824dcebac15e83dc4301c5af423b90a1889fe1296a1ba51bac8cff0683034bc1adc051e449f24e387ff83d1d0ac01eb6185e8615430b21828182e22a744cf04764320a19110c840645064b8194811fc8937044708a787ff886647c3417b063b4100108440421053b225f9149c12b608008476459fa93f011fc888e0453a325d0c98864d43210321c0c8a0641032c032d80ccc04084298029d9149c05a44256812d84bf410010ca08652432101914192e06440453a11142044100108ec8ce7433aa19d90c84064503240325c0ca40c8f047f21021126e0887114f1659167f04a0091505e202e90bf68477230bd0b0a0586166d05260a7904764673a19d50c840645064b8194808a88937024e08fe9215291fd23bc17e917ec8bd702f5017743f968d86126e0446114d0eee43e6221fc0a4c6bea3a16114a173e05d216bd0400423b219040ca00656065b819800cf40408447f21110126e050649610b3f42e482e5c2d241001185c8ffe043f8783d0980099e4268a25bc108c05e8463384948453a5ad4e85c275924cc2f18314c23b93ba005fa4a2282f5c0914a2f03ad72456524b013c1242414310b408c2f4834891c545b2a328523f813700c5c059e42ca818a50dda8cff036f091804132677a1efea481123fa45382d0216d4b5341431185ea2d95194213700c5c917a0cea9b4d48a30c2f459f2167946f0062e02cb1a31828621681185e906911a3a8b650c5c04dc122f0167946f005950314a1bb519fe06e6060722db80b7271c2185e8da646d3a33fc0d0206ed06df08a34314c9080485804f01eff24360b3d041e0a5d0476447f224dd226c80606174100108ec8ce7433a219d50cec86420643819140c900c970330819480cb80c8f486b08b609190c2f4360a361919fe068406d30377cc1642c983dc423f9088c05060228210f810fe04084260012d04cf490a90ba45a9a465086164375237590d020d06036a016790b2a05964811050c42d025b3c20d2104451c588f4c167c859e42ca82c980b2c23e742f502ab816bc8a7f51c702dbc0a5a0bf6428c88fdc09dc3bea11dc9aae185f0400423b22cfd185c84c6432f232fd0c8406480667033580a9a852102c201760543c23b9185ea3ef42c70247c0c5289c7515e86ed8477212291a5e8cff068f01ab408ca271e19fe7fe211dc850c4617a2fbd0bf48c5f028c813700c529a314376a247c19fe06ad036f01ba44132861611c70271d1994100511dc850c42d0230bd0a8a044d06d32369d45a80cff034081a301a5e06a206ab0357c0d820d8706e701bb41bce06ae06db01bc80a881f72451701464136e23a005f7a8d4d084a0896424a810510b2c0836020d075d1138e0a67029a0137816bc84b804e7017840c1c0c760c530401447721681185e8bd702f502f9c0c528b5e51a5216380914859611c702ddd0a7c052d0e8605598200a1681106c7e020a188c2f51bc236991b4e8cff034081bb40de41f72428c826dc09b8237945eb82f9c0c52a2cb0c65237517df0b3e42cf21655165c10050b40854506d32369d46a28cff0340816301b1c06ca06df02f1d39e08b6f04278299c08288ac7020d0ade8477214310b408c2f4ee802d790c5297b7037822cf90d0c093e025001a68245415690a686cde469c859611a61d748822277fd14ce053e45870c2f45f7a18c8fb7414310b408c2f519708b650a3804dc059f236991b4e8cff034081bb41b7c228d0314a18b417de85ea05af2181809dc8cbe2ccc19320c84325e09e01e0a0a18a32a45eb882742fd41431464630be0a188c2f518488bed4624a31b0b48a2cf90a340da645fb233fc0c5a7d5211dc850c4617a1470127c04a005fb212290c5a668611dc850c517ba14310da88d0606eb0185909e8509e0a188bd702ca817e9166c851a026e0369d0da886810683036f81bac228d0c2d08ee428628b9445e00b3e451b024f8094006164245244e8374c1431185e8da6436a233fc1a0c06ed06eb018a50c2c851a3ba1050c42d0230bd45b2851c059f2369919fe06ed0314a18b40c0267720b4085fa45fb2774016dc7eb20a188da6436a233fc1a0c06ed06eb07dc90a34185a0b18050c4617a66990c52893e02cb1b718898059e86d32369d19fe068106c701b289cec33fc356c10050b408522052301c181e8e8f5703d2a804053fc100511dc88af022d0397d1c8c8605030b215b90dd486810d9504ee1dfd05a04376a377919fe0d06037481b600c2c860416bd11b6167f050c4617a13d40c2a86164b74234180d32069c06df81b901bbc228d0314a8a190c5a676e0b408c2f42a28187817ae0bef45b70bc7847721681185e862951390180418bc062e03010122916bc8dae436d233fc0d0c06b9035f01a1432bc105a150d05a04617a18a50c020b5e46d7a496d0d02046a046b0373c60f43018314c1ba51bae8cff0342033f81b5c06c0082d1ce9823b223b90a188b3f461723ff81ffe21db04eb0277c144e050e0288013c013ae04be025e012f408a88c97432621908190e064103280198019ce0cf6067d832f8098c898745d701774177e0bbe04bf81691172c05bd02df0868c09a49ae8044301110111e217f030ea18d5163e220d03f081f891f8e0711039a81cd80ec8079803d681f580e988f8647bb21f910f1288fe455f031f8122c220f0b74234180d320d3e02452283c08d4126a0a18851c433121bb10cc888151bdc072607330395d3f6e1cb608008401423b223b90a188ffe047f2102143088916020a81284437c169102cf21ef50f74079107a383df80e580e0f03de01e191ede8da64fff8415c19fe0bf6420a234bc0d3a0a2e046b8126824542cfd0a1c0510025e012f441f2134a08008476459fa30b910de0438021c811f408fc071204532325d0c98864206438198019ce0cf6065f019a83b208bbf05df018750b488a0e02de812d4269475b42d241431094286de1ffc86d60a188ffe0320031fc7ebc3ff8436607160ffb87c58286266a10a32051a0b488869c3fee072e07c701f100f2407a542c70401447721040120e6d321ffe219e03a623dd90b021f9243368aff057f07518747a16007bfc3ff90c5423b90a188ffe07ff81f890e22073603cc01f580e988f8647bb21278157c5972430e07bd455f8f6f87ff015800abc1f160df00745074b884413f6e3a3e0a188ffe07ff838781cce0762079703d580faa8faf03ed21f700f8287b9474b23ef90c800abe025082bfc09ea49fe167e8c2e45d702ebc0bb204d1428684c590b0a4c90fde449fc4220888f0ff00856c13be82f208ec8c2e443f82299192e864c4326a1908190e06450320819400cc00cc7066b8339c19ec0cbe065b082e0427085c810942249811fc89fa10898277c0a1c04bd03a428484098c8bbf0c3b0acf14ad2113059fa277c0a1c051003a4284b409a4897e45e7025582d242cfd096a04ba02d222ef8263430b94228862a108981875141c2110423b22cfd179e04d2425a812d012ec05a445df0131913f408fe42c821129088a277c74fc14c82ab4843c13be1d2208eca10b448b083f847f423b9167e848a507b234bd16be0cff02d22369816fc05bd02cf22c7c2ab42cfd0a2004bc025e86ba1098c8bce05df05a48477230bd09148d2f434d233fc0d0c0da60378016792a5418a611dc90a9482d15ad823b221f83c1e88fe425a014184cf4100108ec8ffe049b81270093a0a1e047f219410ca28652465321908190e064506470325c0cc20644032e883100f6207c5505c082f4111e04c0022922679087c5c520a1884dc105e282f50e540f1e093f8746905c20b983b701c8424fe1d0a10fe79da0800885e021684088200a14310b408ffe025101294094c094e04a781be80e3c0e3f03ac01d640ec40ec603b301da1102e081e05a7816a80ebca09b428e01468b48c26d8272e824a185e8545062f8bc7847721514089a0490088308ee4286281e9126c0a2f051b024f8094204a003a0a122908600d2f434c233fc0d020dc6034681aa40d6006e102fd2805c2ce417c611dc850c4617a5a450a30099704478808d19fe0d2f06bb81b800dda205202fd240311b8e86e44372a1a041a0c0684035d035fc0daa059e502d018a50b1c16e5424521650537423b90a8a0b270597029b809148a7f42c68a5e823b230bd0a8a044d02f2017c50c3c063802cf2369d0daa86810342034581a9c0dbe037282fd9178e898604c7a10f408828916101802299192e86420328032dc0cc008fe426001418268c11d90a188937024e8287811fc87414328a13c8190e075643308259c269430bd1b4c0dc60f68016790bf4863802f8a18a50dc286810ddd0c77328f050c4226828bc127c089709a90a9e04db1ff78477214310d7c9ffb3eab08ee5002050c82d0230bd17be0bde3f510bc602f11fac836c25b791a0c093e025019148477214311b8c98df467f824f809400d2f091508ee4617a3ff83fbe858502c301cd01d8c0f5703ec83ed90fbc0b3646d321b5119fe0d06067f036b81afe10690e74a416813be3a5e11dc850c4617a3ff83f6e84f9072781d641e3e0f3703cea1e8009081fcc428e01468136e04dc0da61fbc8fdd9fca82c4054c8fe3217b413be1fb90a1905fa46e321b9119fe0d06067f036b81afe1ce9482d0277c3a2c175009e01e8a0e8a84a13337050c4fb6a1470127c04a1025007e7113be1c720d7c9fa41aff199d0e6305a04617a2f5c0bd4062945af237791a0c1b6219fe0d0606d701bb40dc87dca0c528b1e02ca8b368477212291a5e8698434ca1a6919fe0681068301a181a1e06be06e301b300db006f00fc5059dcfc1410050b40844d0291029180818081f021a054087ff07decf0842dd80828853514ff053402f7055882d0230bd22a61f7245fd02fec1f4e8b26053385718617a41a40bf49dd005eb862982d0230bd1ffc1f5f42ed02ed80fcc92f805f7a1b950d0806d502cf22c983e8c10050b408ffe0fa9a1488148c0e5603d921ed4232a9e09378506ed0c530c2f47ff0770d187c062a0f8e210b03e780e7603b405b7820ae1e090e74a3ff83e7a1c9002d0215013ae885b602e10b5e87ff1caf8f9607cb43e661f370f0490448200a23b9115e04583e3d0695434b234180d08102d036005428f94850c828627c9820d29691428d010c0e81c100511dc8dae4b6f233fc115e045806938239808601c721ffc1df00f87a1ca81d6c07b14b6f0415c3c1210690e74a416813be1d1a3d8219a70200a23b91ffc1ecb422a839381cce0738073b22058081c048002d0230bd0a8a044d0f5004e703da08cff0351036b83ba08dc7437221b950d020d060342034581a9c06ba034401a541afe06d5022082cf90b3c8588062f816303db88525052f22dd8132c0721443f9afa82862113414fe8a86429a02ab8155e1b5d421a2145809e4176c31650c2f46d303718167c8c5f17ed0ffe0b6f0415c31be1e090f0583ff839d29dd0082d1e10828623ff80a32051a0b4887ae9385a3b3e080288ee428623ff83cc888af022c8399c0e700e76440b01038120c09b7026e01c8510fe1e76464ba19310c840c870667019a8150e1e9e42ea013c073fc7a511b5c86d8467f834181a1e0d27035f040b436ba150a0b408c2f42a2811343cea9e65035f235f91afe8cff0340834180d1806c106c381a800d5c0db6036a01b90112c054402ad22cf93c3605ea05f3818b816bc84e22efd0a2608a90c97432621908190e0cce033502a1c3cca0a7f42928786d35dc86e542c401a100daa2cfa14ce1cc60a1896de082b8637c3c121e0c0e74a41683c2284dc0e419e588b3384548f2aa6fc510fe1dd23ca689df1d2d0a260f2223bb910fe0454464ba19310c840c870667019a8150e1e1b053fa299c7d3410053c76843e043f021fc387a8837053fa299c3b9410010802847642d0230b908a88c97432621908190e064103300333819ec066a05438786c14fe8535029a0105116bc841502f08102117de8444025a0179009a489ef0507061d82d02149435dc8a9742c401774167c99de46d3a16e4ef943ff813be3a7a0800843e043f1d2e87ff0738c20d273c611dc86be46bfa33fc1a0c0d2f036a02cf90b3c858e3a1b040142a2836990da88cff068301b041b0e0d7f02a20156939d2842535710681037906328200211d9185c8ffe02028101810dc086f021c010e408fa047e037b01be80e2407154717011492dbc18df064ba193120d2064206438198019ce0cf6065f019a80c3a9dcb02d0217e917ec85ea02f08b5e8286213700df89d9045070177409a285e417df0400423b21431167e8c2e47ff07621080a04060437021bc08700439023e811f80dec06fa038901c551c5c0e2f0dbf06f0838aa105708348711139d284dc021601bf108a48c97432621908190e06600673833d8197c066a0ec821774177c0bbf05f7a16910c3a85e4025a828384cfc2cfd152e84c44262a2d9c0a1a05a4425a899e82d0230bd1ffc1d0742d7017f017f6073c039f01da41e7c0f6703ee03f38169c05a9031083f59261c75b20c9a229e0a8a059e46d3233fc0d820d8702a205588e618c978bac9d6282cb059e8200a7594150c883e020e898f8200a20d80832263e0a189d4c0eae017e9136e1d143a51040142a2837190dc88cff0683033f80d820d8706bf815100ab48542453fa1094106e10520bda1d140e940750d1afe8d06036a02cf932b074560800840142268150914fe8525041b8746919fe0d0f06d302cf90b1019580d7d21d410868843e043f01274084004084320a1908192e1d0b114f06440811050c426e014681dde887f0e8c0150914fe85250d7d21620167c8da6467f833f820b474561afe8d06098b8277c3a8414310858043002a121d412046851a335105960915042508290400423b2644c0888405236fc1bc20e2a8669ce80c1d05132e66a20b409ce24216073d920d20a8642a1214d036ea0b5e45b78bef87ff039d820ae1ce94e71813c07ebc30bd0a8a06c106c381bb40a881c4e0ab1040142d022a190a848535029a103a8e6a05a082d023ff8391e07ea039d039d80f3807b103ed01f9420ae1cc9427803f5d0ba20ba716bd0400461723ff8087c082f04ab812a8b8bc1b511a0c1a561ffc1cae421f021f83920730a0a02147a0c84339e08028ffe02a1229fd20b40837074f21051093a04200840219050c88864203228325c0ca408a742231010859307d28617230bd1ffc1c9102a1229fd20b40525074f2127408a88c97432626bb90c840c8702c40333819ec066a059f22a1c152e8da6462b833fc0c3a86ed0633062987ff0299c3e94143120d21c4444db813700a341c6e0e410721508aa71362d9e1c4d44ef8e37823b230b9160c0584073383b992d9e087f074b2127408a8864c4643819a8152c854c42928177414fe9b7517df0400459fa30bd147e0521039503b792d9e087f03a32127408a8864c4643819a8152e8a9642ee8162017de8b3e45eb836990c528cff0ddb0c2f46d721b6119fe0d0606d303778dbbc1654314c1431385a1c2a443f8711109b807210b678277c3a1430bd0bf485ea05eb818a52fa68d061bbd04004200a11d90e42076d082b81051084004084320a19110c840645064b81948322623fa1c7c16cf04ef87408200a168137e21bf702a1229fd0a4a08370e1021694df0c100511dc85450226870251c9c040e048306be90b100b3e46d32369d19fe0681034601b041b0e0dae035d022580a8819ad14bd04014286216810a8a16de082b8105116bc99de4212817a80bf49b1e426e01511178e86c1467f86de82d0214d0205a9bbb068301b605af42cfd185c8bae02ec01ce02d9e074d424e811510c988c87033502a5d0a4a0a7f453387d08477214310b408c2f42a286eec14fe852505b78295c17de8bf645eb813700a3206294376a33fc0d9c0da6059f216790b100b1e42cb06be935dc04800da601d11093a1152185e86be46bfa33fc1a0c06ed036a1b778200a23b90a1885a04617a151414ce05350baa040b536ea0d0602fd22fbd0d040688034a8355c1abc06b106bf8363c1b2c06e806eb028b80a320b6f02dc02db809701b6f4543218580b101b5d059f21051158e0da646d3a10680832056e067f81a04138e06c103768379c1a6e04de02a2018a509241b3742ca831d93462849504e7060e8617a37190dca8cff034201bb40daa062942ca859e8617a2f5c155c062942cf244c0376c1001080285a042ee82dbc2c348a86422206d74082884150204219050c8886420322819a4199e584e080288ee4226822bc08b008160473843482002100508ec88ee420a21229082a09162029101211fd06450ca50401447726b5108240436043b010f0121e048806f701c080e0a0e1e071381c500e32070946fd221fc364e8a670e1905a04617a36990daa8cff03420361c1b5c06ed037282ad920d20b5e42ca82fbd0bc218a6363c85f50d88210b00a8486be467f8361c333a1c32185e855a46c3a1b1119fe068106d3037181b5e06ee059f2167920d20595204b05a04617a17a817ae05f505f386b9014fe85250d7d21620167c8da646d3a33fc0d020dae037681bc816bc862942dc8632823b26bb832260454424e023f90ca08ca64321032380cd206682f8d0c97432621908190e0cce033517c68223014182a5a644e2a56325e185e86be46bfa1b0119fe0d06034201bb40da80dd70314a5f8c59f432d932008645032699138200a23b90b408c2f4d52a1488148c0a47078f83d5c0f6007b5040f81e9535708bd702fa829fd0d7c8d7f467f834181a5e06ed036a012290c52858e167d08ee4617a6aa519fe0da6059f216790b2a1aac434081a600ddc412a089a068d03621aa6822681a301b0e08960ab51aa00d4e03c981f1c07c424ff0c2f431401f640fbc49fe11dc85a04617a69510bf805fe031201898169c05a9061f0188434c610230d058688834629a78434a21a550d020d06068701a800d7406d4098ba6891167c85f502300124034e4977d029e812c441fc23b908ea8474448f844bd34662cfa0802854502268349d0d288cff034081a300d820d87035d015103448855a4204889682a28113410cc105a434021a090d020d06034681b100d841317444b015100bea68fa0b408c2f4226868050bb40bb605db8313c0b4c0c3f0d1ea219820b48cfe4340233fc0d020dc6034681b1017de8896053f055a84772408c34161a220d14a68c5123e0460059f268911b4e86810d7508ee42a2812291a5e8cff036703698163c2cfa08ea8695468301b9025f02fbe080285452eb908ee4d0b811d51a4e8695467f834181a5e06d402452163459f4100511dc88c7023101051091485350697a150119fe0ad606d30b3e8477233f90d048cff06830349c1b4c0699023aa405459f4100511dc8c2f42a285b3d2dd089f60241018801a0c068e036101b141b3e06d406df81b900a880b3e42cf22c79338619da05e3867791b5c86da467f81a181a4e06be0342811d515ac08c72eb705a0483482d790bd42fbe08028ba6052b82a19244486be46bf2119015ae08c7067f81a0419fc0dae0350036d80828928b4258014d408500b7745f3855a82d02113410cc105a444b033f90d0a8cff034301ab40d7c06da0834866b414fe8534055702d7917de85b805b7013849464168114ae053e05af217a82ad4666d13ac5a4611dc8c2f42c68163009148629434d21a1837841630314c2c9814ce1566080288ee42d0230bd0a8a183c0c89216b40bf80bfb0312018940c4c073e05a7016a4187c0f8e4cac02cf91b4c8da7436a233fc0d020d06067f01a441a5e06c106c3834dc0d7406ca06bf841680a88196d42cb05d640a808559424a81124239a841e082904014477214310914914f42790146032b2195e02a02299c0a6a08de020a211808e6c10050a8a0a5e423001074249411882b7423b90a8a1915467f833f80d180d2f035201b041b0e105a026101510327a88ff048f85d64ca3418f030ec5d800802844d02cf215650da888964683010a08e6c23b90a8a048a42cb016791b4e86d4436aa1a041a0c0684068b01a801a9c06ca06cf036f81afe06e5058f264793246055942a02125415ac47360802853d029a82b79118e10520a18854505fb22a19217e8bc742960146013ce62b21b4c5d860d32122a126e5ad2080285a04bab063550a440a46052381c100e520e5603ad01e381e3e0f5603d801e9531c4174831fd06594b5097328286230bd0b3c8da646d3a1b5119fe0681068301a901b0e06ed06a7035fc0984055942ac218a50a808a7f4443017c80858172f421e821fc1dbe85020995059505eb85d1c2ac423b9185e8dc64372a33fc0d080d2f037681b5482741638314c100511dc850c42d0230bd0a8a18b2462781ce40b4c0c3f08a9a1f112e9c91ca06e32371d0dc884f2059f2167919fe0681068302c980b2c0cfe0348834bc0d740d9e06bf85dd10914905a2ebf18a8472783c992394059e4593079582a28113408820966131f0c2f4c2801cb823940b3e42cf2618c30de8d06034c81a941a9e0dbf0371037780984187545d30174020d28dae46d7a33fc0d020d3f03490622c0bf286380be30401447721431185e8545062f818a5178e863a059702c9c2d52848a42790146013ce091f02480263d23ae8966420488de8617a17e917ec9075431c0317c848c16810d040d7f036c0416820d205424543217e917ec85c405b78b5e8477214311b8c86e4467f8341819fc0d2f0b742416809e409e70c29a23fc123e11e023af08ee48f5a24b82454100511dc9731445781160308c86e4468301a5413ac239e307e8d06036c041a40bf48bd702f517d3836a01679164c1cc6080288ee42080104808740876043b810f0121e0488038a01c64081404810483860ac384c5ccc59f45f142fe6182345eb817a8302617d3468317ae8617a5d1c0ab48ab6429a01654302605fa42fca2e9820d29172036c22cf91a0c0c5f2daf05a04617a37191b8e86e44372a33fc0d020d060342035581b5c06ed068f81ab80d2a0d7f036a841a416bc8629423aa11d1167c8a864b20a18c40c5c058c02332466816ec1386185e97e10ba381569156c8a7e02ca817e9205a900c46e32341819fe0dd60376818a50c5c06162fa90c2f45eb817a82f9217d3468301b501bbc0b3e4314a317c17ec85d402780e3682d0235fc0db0106905af22fd92f6e0b6f02cf22ab853fc1b950d0806d52f5b0a87152d050c42d0213c80a3009e70bd5a2f5c0bd417ae468301b6020d20b5e4bd6a30bd1b4c86d5467f81a100dda06e50314a17845fb41b500b3c8b260e190c2f4ba381569156c853402ca85e502f3e8d06036a01b901bbc5d620b408690034a835fc0db011e00473241a416bc8466452b8a8682d0230bd14fc053e0806240b50bf48d0606e32371d0d4206d806db833fc0d020b5e4376835380c528c5f03170132809602dde0a1889e7027121ab50d5c8cff0340833f80d2848d2080288ee42a28105111bc11cd448f8231c58f410050a8a06a803608361c135e854402ad2215c25cc34180da8059e45930fa782c6810240a6a47b214bc0414429a854085338fa7859f25ccc2fcc1cd01d8c5c861a8c8d474340834181b5e1069205b05a04617a2d5c189e0c3f097d9153859307a88617a361d2e781b121a0c5ba20d5086a9467f81a041b8c0daf083485fa867f81a041b4c0dc6037702cf90b3c85f942ca8317c314c5b5823b4415c2dbc5ca608ec91ed4229224dc093816a2192f11ca082d041a40b3c904442cb035fd1a0c41d611dc8c2f42c28387c1eae11ca167d0454454b21931190e19aa152e8a96462b85e0825a0408823b240412d9a23fa0a188fff03f0212843a6c2cfd0b488a8702d902d9c54bc23b91b5c86d8467f834181a6c06990249048a83408d4e847721431185e84f904fb81d150edc8f0744c7a13c81a9c9096434086b6820022cfd185c843e04ab820bc0b488bae02ec0a9788ff10a986e3233fc6d7410050a8a100c42a1229fd0b18083714bd050c4617a1b6120cc8d06031e818f81bbc18a6196c88fe43228127010fc064d08a90aff082b84198b5c414311ffe04f60381039380eb0078e03cb03cbd0f340f3e03a221e410f248f06432002bfc0ac010570833013c820b4106920710408421f0454822308a785270a768477214311b8c86e5467f81a101a5e0d6f036a9676847721a642d34122a0b4085d405cf83d1c5af423f90c8419420f6810690f7d09d71e2f087e08a90454443f08fe8477214311adc06d4028f2124459f446410c7017ea131c1306080285a047ff03ffc104e04a5025302538129e06fa06fb81c781c7e075803ac81d881d8c0764476701da11dac0817040f02d3c0b54166504ef8741828f22cf90922122a0bd81356185e85fa42f202f5c0c6c075e44e78223c0ab807564a9788a789b08c9f86438cbe828621514089a155603ae215742c589657450314328245244ec5fb433fc6e342e580b9a169211dc963a4b27233fc1a5e0d5f0245224b809325002185e844d0687834781a4e06ad06d302cf90c62062e02c60138408cc57060a188c2f46b781b54272a147a0d7086860dad08ee42cf236990da88cff0683034bc0d100695024521134086a0474423513ff8477256f92ba2961209b4016791b4c86d4467f834181a5e0688034a8122926b2044d021a847484b7099e82292325d0c9886420643833380cd40a870a9908ee4286223fc2bf28a2e02fa84da0b05429382d2411340b3c8da6436a233fc1a0c069106f381a200d2a06dd063b210d40baa847443048182846f423b9089a15e246d3a1b510daa86d64340834180d08068606a7036f80d100695037281ae02bca1360424715c1847721134123c570611dc850c4617a1679167c863a048f812440a3c86b546b7233fc1a0c069106af81a5426cc239e11dc8c2f4226818a50dda86f0467f81a181a1e0d2706d301a680b3c8b3e4ae02247c086a11d611dc9393091508ee4617a11342b5606294376a1bc119fe068606878349c1b4c069a02cf22cf9086a0474423aa24b880ac14312b0889160acba1b550dac8684034301b940d70159b426c01370145c0ea6443f94d48286230bd0bf49452292f08ee4286230bd0b3c8b3e458f818e80c70091f0248856240a3c85fa49ca0d6f82862136009b80ea6443f94ef8477214312af8059e4597054a9091484dc288b08ee428621514089a0da646d3a1b510daa8cff0340834180d080d2f06df01a200d2a06e502452285828c684d8026e03a99178e0435043f82fbd086404744a6a2179017ae046a024e01d790eac84544447952f8286230bd0a8a13970a1d85200296284d804db81370145c0ea6443f854302a40952a02cf236991b4e86d54a6a233fc0d020684024e0357c1b7c06e505e382fbd0bc80bd7031b01d79139e055c044781d59114c896702828325d09a486420cc108ee4617a1514165c06380245234bd19fe06de06e314d58477230bd0a8a06294376a1bb90de08cff034081a181b4c06de06e301b840d34059e45e38122917de85960be308ee4617a1514122c14d402cf22cf9163e058d048f853bc0c5286ed4377233fc0d020d27035c81af80dbc0dc6035e0239d14bc0bc7053fa2fbd15be0aae14dd04764617a18e00b2a075e42ae0223c29b808e7423aa233808580452464ba19080ca00656047f224dc8f7415140d2886954340834181b7c06e405e38bef823b230bd0a8a0da646d3a1b5519fe068103420357c0dda0dbe0372818a5178e0bef42f202f5c0c6c075e44e781570111e075644b38141409a486604330a1908190e0c97032882299126e23fa11dc850c4617a5114290810754245234181a4c06950358835d80d7a0d7f0a4b236990daa86d6467f81a100d0c06ed037281ae00c5285fa431c851e8477230bd0a8a059e459f21634123e0a5e0473a29fd26cc0adf0314a29b90dda8aae067f837182fd423b911fe137109c2059e847721431185e8545028c81454288a145202452518c0b3c8b3e449702cb80b2c059408c8218a51a0c06ed434a81af41afe0cff0473a29b80d9c0a7f456b0b1e8617a11341b4c86d5467f81a100d18069d037681b940c5285fa4597017b017ae044c09ac849a8477214310a8a0491028082cf91b4e86d5434081a101b7c06e505e38bf68617a34bd0d348cff0343036981b8c06f002cf241a82fd41431185e861e0a06850d50a324e720a8a044d0a1221638167c8da74340834581a6e0d4e0a130110809248461027707548286213709b3c23b9185e85450245234bd0d308cff034081ae40d7c0da606e304e490da2059e459f2163018be0a5e05f7a29fd155c0adf0b3308ee4286223fc27a889b705170146427fa0b3e46d3233fc1abe135904e70275c3ab412a4263430bd0a8a058c062f84f980b3c8da646d3a1b510daa8cff0340834180d0806e0035d035fc0dca0a5e05f7a29fd0be28a671d7f08ee42a2824b80b2c059409c9233fc1aee06e00537017c417de8dc7437221a041a0c06ba06bf925c847721431185e939c09e3a317c17ec86e54342035bc0daa051e424c859e847721431185e8545059f240311b4c8da7436a21b550dac8cff0340834180d08068603608361c1b1c06e0068f81ab80d940695037281ae00a880bf6428f218b4092c049904978142409c208e7423a217c508cc8559429f0299c158e15b2185e8631031802cf920102fda0ba804f00ed90631167d06840dcb05941d7f0c2f468f0349c0d5a0da60473a2cf90c5c058c027084668321032dc0cc004c0133d0c2f42a2811341b4c8da7436aa1b5919fe0681034201a180dda0d1606a7036f80dca06b80314a11049b0423b90a188c2f4597012640c52851e4376a33fc35ac2c9c75fc2f18264430bd0c740b2706370273c46f41914326c1431185e8545028f2263c0c720bc70bf308d61d7f040142862168123da84d804db813700a340450464ba19310c840c870328019580caa13244291029180e08072903c703c7c1eac0f57076fa465508ec88ee435f235fd0d808cff068301a101a5e06d4034b01679167c858809938239d116c091f02452249811fc89fa091908ee4467024b88fbc10050b408c2f498204b950c4a062605a7016a4187c062109870446c0a8a0699036a036fc0dc406e402cf22cf9178e4c360ba8455211dc8bef42f8a1658155c048a42c68498c2046150a0b408c2f42ed02ed8189c0c4f061f84be017de86e4497a83418854c175009e01fa6096a169211dc8dc6437221b9519fe0d060342033f80d2a0d7f036a8416808ea859e459f224b8895423b9185e8545093fa122413ec0482024201880188e129e48ff234181b3e06d2036a036fc0dc8059e459f22c79257a128d023aa349d19fe0dae0834816810a8a0475491121a5914ae068405e382d790d800bef42e20542882d2219c08e20cfe4683a1a1519fe06840343034fc0d5a06be036481b200db4106909542295c0ad404b204e3128c82d0229fd15be0599456382ab80a680ade45f7a2db85af415142152925b0683041a41b3e06d406df81b90167c8b1e4945a416919fc8cff06938239d08c804ee0ef505a042a2811d10d2c8684036002a190a848a5705e382d790b882fbe11dc85a04617a4941090a12550854a34180da806e20372037780b3c8b3e42cb02cb80c52858c062f8496c20d20bef42f8a17100b4a126302a12488023a4151420b48867067f233fc0d7206be052f0a7f86d721b6919fe0686069381a1484bc23b923fc892e068301b502cf423b9185e921e48ff234180d3206d406df81b901bbc059e459f216180914891f02c7018a50b2a0b27031c048cd20d28dae436d233fc0d0c0d2703428416823ac10050b40854505f7a2f1d0b4a0b6f091124169084c0cfe4340233fc0d0206be035e029b853fc11d5150c8696434206c0847721681185e85450854a34180d3206d406df81b901bbc059e459f216180914891f02c70239d0c528d27434b218e019fe0684067f036b80d80105a083482a1917de8b6f178f0401434101a541afe06d8082d041a488ac11d911dc8699036a012290b3c8916058f823f90a0c125213ac46d214bc1502080286820348035fc0db011cd482d041a4150c8ad6020f04668200a34981afe06d808348150910ac0adf11bd0428135f11cd4683041d520d28dae436d233fc0d0c0d27034291cb834101a5420b4239a0b408da6436a21b5519fe0d060342033f81b5c0d7f03728416822a6106902fd22fd9150c854242e202dbc8b9417280b981692080288ee428621681185e918b4291029181e3e0f5703d801ed423321196468301a641adc06d406ef012290b3c8b3e42c7012440c52863a0a3d04e5137d1192436a234181afe0a7f42ea013c07b7416790b281ea20a188c2f46b70377822e6147a11dc850c4617a44790ba805d005d3045a50908048508aa045c80b3c8b3e449701264165c10a94683035b80dc80dde028f2454c0c6218a60b408da6436aa33fc0d080dae03728454c5af41054204423b90a188c2f48a7a34180d320d6e036a01b901bbc109602cf22cf90b0c048a42c7012440a3c863a08a9818a509e01fb60b408c2f42ed02ed82fcc23b90b408c2f434101a541aec0d7f036c042a520b404754897844e416bc85da05db03138189e05f942452371919fe34be11dc8c2f431281898187c112a024522cf91a5e8cff1b4d040142a28118808c00a5e223f0401447721514123e048a4697a33fc0d9c0b1e456b0231c22221502080290eb0888234180d04069506bf842a520b40a8642a1211d5083c0856082908ee428621681185e8545034c835b80da80dbf0372042580b3c8b3e42fd22fd90b0c0bb602f20317c20ea848a471783cf81f9c0b4e024882f1d136c051e44c3011410a080c974321032dc0cc004c009a30400423b223b90a1885a04617a1210090a0926085f81679167c892e024c82cb821528d0606b701b901bbc051e42fd218c4176c10914314a15701c5e073c079f03d9c0fb80451464ba19310c840c870320819400caa066a047f242a0217610220da890a54683011a4854c100111dc850c44970126421528d0606b701b500dc8051e459f22fd909f8058802ee81231105c153a0d044262084010a5084c859e8200a36990da88cff0683033f80d2a0d7f082d0105108ea841e150d05941f4f0695082d0474847721431185e84f9027d051e8477230bd0908059607c706298326a1914333423b90a188c2f434c835b81bbc048a4314a14040a14147a08008ffe076781ec4204430b90ab80a96454ba2a9d18ae05900c3b08ee4617a1a640da806e406ef012290b3c8b3e42fd216380c7018a60b4085d005d30b5e847724170617c23b90b408c2f427b01e580f340f3e05af236b920a61b6208028866043384148477230bd19fc8682467f834181b4c069906ef01679167c859502cb018a50b1c122a08008fff076381eb0204410050b4085424543214d00a6a102d468301a080db0041442968b5e8200a408c0a848a86429a840b51a0c0682034a81051083c11d6185e86d40372037780b3c8b3e42ca82ab80c528c5f17df08ee435f235fd0d808cff068301a101a5e06d4034b01679167c847542cb0247c245423f90810865243228644823b23ff80f3807da11fd050c4320017e9167c86e5434206d58200211d90c820650020421e340f5223fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15048 19143 == neg 8 ||| neg 20 ||| neg 23 ||| neg 28 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 23 ||| neg 28 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15048 19143 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 20 0 [21, 22, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 43, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 8 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩, ⟨(sz.scCapC 14 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 23 ||| neg 28 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84)) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = true) (b28 : f 28 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 47, 57, 65, 77, 86, 168] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 23 ||| neg 28 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 57/2=28 by decide, show 57%2=1 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b28 b32 b38 b43 b84
