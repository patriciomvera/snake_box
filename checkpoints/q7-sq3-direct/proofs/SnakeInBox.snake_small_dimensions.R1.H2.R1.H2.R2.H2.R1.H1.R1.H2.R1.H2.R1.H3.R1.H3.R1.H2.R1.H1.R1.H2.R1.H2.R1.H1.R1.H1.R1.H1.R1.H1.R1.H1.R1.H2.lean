import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 108311895646339)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109411541508227) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110512261177481) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 86321394720901) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719821861886777966726)))))) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114910844559497)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 18143619768341) (leaf 31337759301653)) (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550660251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))))) (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 99517413531813) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 1384489) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128154696997159993552978084))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 103915460059301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501))))) (.fork (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 135802505322663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023577) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55530505150469)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 136616439954784637960077444)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 137220976660575446774595718))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 48933166964805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 57730333810761)))) (.fork (.fork (leaf 57729796874249) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 123709085556881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250453817950360633488)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327672045589))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 119311307415701) (leaf 134705007206549))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))))) (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 47834326425623)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415255))))) (.fork (.fork (.fork (leaf 135804653068499) (leaf 135804116164807)) (.fork (leaf 135804116164759) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 123710025179345) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328477483107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605)))) (.fork (.fork (leaf 62129856946225) (.fork (leaf 70926084202601) (leaf 62129856913489))) (.fork (leaf 62129856913457) (.fork (leaf 70926084186217) (leaf 62129722695761))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722499121) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615723))) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4342047)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4211027) (leaf 4276563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4309349))) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4309353)))))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4473225) (leaf 4505993)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4473289))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424153) (leaf 4424157)) (.fork (leaf 4489693) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676))))) (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))))) (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 37850546188) (leaf 37984780302)) (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39193231434))))) (.fork (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 39998783592) (.fork (leaf 5046837) (leaf 42149421623)))) (.fork (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 5390985))) (.fork (leaf 5472915) (.fork (leaf 5554845) (leaf 5636775)))))) (.fork (.fork (.fork (.fork (leaf 5718705) (leaf 46981849669)) (.fork (leaf 5800635) (.fork (leaf 47653020231) (leaf 5817021)))) (.fork (.fork (leaf 47787254343) (.fork (leaf 48324190793) (leaf 48458424905))) (.fork (leaf 48592659017) (.fork (leaf 5980881) (leaf 5997267))))) (.fork (.fork (.fork (leaf 6013653) (leaf 49800766029)) (.fork (leaf 6079197) (.fork (leaf 6095583) (leaf 50606170703)))) (.fork (.fork (leaf 6177513) (.fork (leaf 6259443) (leaf 6341373))) (.fork (leaf 6349397) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1001b7548816076f9436e8854100111dc850e47ff23ffcb726840a022a823e80e440750075701d680ec40ec743b301da4ad40899b0267026781cfeda586d0f0a1e47ff96d3109ec0729072b03abc0ee20f3703ce03d1c0f4887a607a701ea40f543f0a03cf311000f588662050f36d3d274c89eb0354a1ab1198e0669033901a540cd05b71449f8744850f23ff90e88cc1644d302bf8161e058907a321e85225c0abb2da8810012e88541603c8211a8370688bf040ba29dc0a8c9727452d036381e7e86ce038501e1510dc088f62e70abf22c58f3f83a23305915fcd21e0a1c8fff2cc622bf8b66e8e47039281d481dce077c43bf01e040f045804428b01d0908740eea681eb110097bc3c1e080288ef428723ff91ffe5aff4208021dc09080e5b0737a1ce81cec0e7a278bb6c1c1cbed97b222002edc0bb413a6473f21aa50d548d56435622c3c0b120cc70332833380cd207344733219a80ce4067c034a81a8419ae0cf6033f01a9019dc06682158a4506cc8c14390b1405880587039f91ccc873444f3510e8200a23bd1ffe5ae044138116408b408b60241024180e420eb603b223b381d9e076a076b0fc841d74c44003b622c3c0b120761475fb43290a1c85d82b7c24e990a2d0ac60a1c8a1e47ff96b110e6a0f6703da03ebd0fb007d903ed03ed8ae08899b028b03c5d1d2c893f027a010e81efeb54d622003edd0cc405891c5410f0e0c2c14391ffe5aae4292839681ed68f6f03dc03dd81eee56a0428b03a39087407ae5aa6b1141274c8b0f02c483d9985621ec60a1c8a1e45ab231dd1ffc8fff2ce196a3d16cc0c0e0607818200c140f5605af83eedad40899b0267026780a320511028b01e391d36da58049f83e196aba058a06338fc687ff969fc0fbc07a507b503ffc12ec5107450f229f8929a89eb22c5228791ffe09a61d2f040042872287916acda5c4293029380a50072c079d01ed80f7456a044cd814640e8c893f2895a29f811be5a6403de22c3c0b1207b243d82216eac5c3ff90bb8085b021a021b8552aaea4055f8f5e828723ff9b4ac872ab2770a7e222043c08477a28790c78da46427c813e81eae56a044cd81d15127e273a450f311001eb4866261eb0a1e6ce49686114fc44402ce321988161e058902872287916ac8c7747ff225d813d65a2d42f302f380bd00fbf05ad02d78ab8084ceabe95a252d14955f91337162a0fac87d0615884e99d1fc143916ae863c428b028b8ad40d3ca460b0305c183407d643e824f05d3f414391ffcda112b5023e1d0b1453971f8f050e47ff2266c133c0518028c814440a2c59fc42c501620161c043a074f21d290e92874c042d93644368a98245ec30a1e45aba1f041f0e07884747b40f50bb059d303e2227ac161e058907bf21ef910b617264da2a36190d928672433a2361c0d940cc7066781b700e1c0d1606af967707e12177a16ac8b5742e602e68173605be4c160255c72ee3c9a304886a946ab21ab1198e0cce0334819c819dc0668a1d90b17058b010e67c6d11001f8e4c6fad410b57431e23ffc0bca05e902f502f5c191c073907b701f801f748e9a6cda2266d1b5414391ffcd3ca6cc6b1100b2f60bb702ed04e990fc4d7b50354a1aa91aac86ac458781624198e06650667019a40fa88f9e4335019c80cf8069503508335c19ec067e0352033b80cd042b16644044b80a2004f0aaa3043a0f8559482cc423db80fc1647eb30a8f6703ed591facc123b9c0f03647eb2fe8eb603b5591f87ff965e41f760f6ab23f050e6c8f0ffeacbb83a6ec99c2879127e5973473d5933850f225d8134c5969429283cec1eec0f7723c4311028ca410e8b2c88f3a03dc81eeac91c23bd0c78d95c427c813e81e7ccd772220539c8b8682879b2aa8f876220137010cc546920a1c8ffe6b50213380a3005162ca6b11087c356524b0a8a3b4062f491ba2204c6f8200214391ffc8fff0204021dc0e420e470395039680e6a0e6e439c81cf0ad40899b0267038fd08740e5e6294454d850f23ffcb23e8525072d83ad81dce0f3a07b383da91edc07ba2b002266c0e8c893f0b8688ed08ad68c5e97bf170db239099e05ddd3ca8200a1439143c8b5747ff23ffcb08e899b0267026780a3005162c7da1050128e04a40252812980e4a075203b903bd80ef88efe03c1020780b72074265c5a15801dd4c4402c370f0785aba18f1b1e68b7602f4817a817ae064646dd0a1e47ff963a51d8c0faf474b224fc9b2c0f7f62204dcd87ff9613cb1ba07de073781d900f4a0f6b074bb637914fd110a1fff4c56080288ef450f362b1104e0459022d022d809020482076b03a9d0e80893f295ba287914fc444003b621988b16207616c620d3f1160d4d521ffc85d8030084e99a1043be00354a35590d5887556b508331c199c0669075fa19c819dc066805834c8882c08d7f50bb013a66158d6fd8200a23bd143c863c47ff361dd0824087e043f81100120e0e7b278ba1c811c9c85d80300824fc9dc28560055f8397d0e62c44009d3239f90d528d5643562198896b88cc70667019a410b60672034a833b80cd0484523f481cd11ccc9c71430d018601b1c485746e701c6412f40648450d04c9850f361b51e760f77074731e2114fc444022282198a5efc23bd143c863c6c2f229f88880539c43311618509f204fa26d80745ac2f81d3a637d46925efc2879b0aa0f87079f03a3db0a8893f062f0198a4975394a6cc428791f0e0e8f449f88ed22b5c1ce81d9c0f4f07b783efc0e98843a222107c185ab231dd1ffe58042c1c960ed0bca05e605e7017a00e740eceafd153ca42ec583883ecd7048200a23bd1ffe582b44138116408b408b60240812080ec88ecf076b575d87ff9608d1f74d82503f13110269ec28790cc56016143c863c47ff96049b00a86620330032f80fbc0e6f03d283dac0c90871946c701b182e4c3a5e0a1c8fff2c05839bc1f7cc44004f3510bac04839fa9ce41439888009e6273b5104862f580383bf4bfd8200a23bd1ffe57c142ae15fc9104e0459022d022d809020482048301d911d9c0ecf076b575f85ab231dd1ffe57c32b8215f890bcc0bce02f401ce81e9e0f6f07df82d6816bc55f40fb904014477a3ffca79485d82bec21048120e0e6f473dcdc287ff95f140fbc07a507b595ce1274c8544074ba1aa51aac86ac4663833380cd206720677019a022835d1aad40949fadff0ffe455dcd3d85aba18f1aeec8b7602f2817a417ae0e76076794f290bb057b048a0a33b9199c0d5609d34d3d87ff35dfc0f8493a645db81768177606a94355235590d588cc70332833380cd2066a0339019f00d2a06a1066b833d80cfc06a40677019a0225c0e9a484b831d90c74d789242281f5118b40798664422c18186e3e7a0a1c85100278027780f308c37062d03e7927f455380fa90a1e478da134413fc09561363213051b0c8d870dc30b576b8215dad0b780e7b076b0c3e10e288d8706c305c983a74100511de8fff2bae2209c08b2045a045b0120409040764476714f290bb056f89c690fff2b9b81f701cde07a507b594f290bb0573849d321aa51aac86ac4663833380cd206720677019a02282112e074ba3ffcae78484507d32d7181e5ccc88458303e6d7ea471c60a1c8fff04ef0d71879743ffeb7f4100511ded6a04209021f810fe0907039d13c5d96f0840047ff229f8274c85da0354a1aa91aac8d57435633709198e066506670333c0cd24b5c6768819c80d2a06a10359034ec0d480d6e0677035e80d400668060d81cc526e2112e238382b18186e0e664583029680a8cbe1a15ad0fff039b03b181f5e8fb6ad4150d81f0f49910f810ebf51efa30dc1bacad8518ed050e450f23ff914fc444005db81768177613a643b621aa50d548d5646aba1ab10cc409eb066381994199c0ccf0334819a80ce4067c034a81a840d640cd7067b019f81a7606a406b7033b81af406a0033404dc4225c11412b63a2bf8161e058926441081c0ec2d5531d7f0a1e6b60a15700e80893f04d356b8850f21d01127e09a62b5c2ef80760c07616383875e828735ab913bc07556b2d0cf6d1b1c0ddf038c92ac25bbc100111dcc845056301d8577de05aa458f95a841d7e8b06173f0fccd5ecc985e6de423bd143c863c47ff3591516340b1b02c701cd40ec4077a07b381ed00fb007da29e521760ac908a7e222002edc0bb40bbb09d323edd0d5286aa46ab21ab10cc409eb066381994199c06690335019c80cf8069503508335c19ec067e0352033b80cd0149f050f2237c225c11412b29159710e10870943852361c0d8a0d8e06c301c080e1807000b93149889910139121178796850f2fdd85a7c2d5d0e10870a46c3836380e1807161f9cb694828722bf8161e058926441081c0fa48f9a62c3a1442a9c414391ffcd3b21eff04006b1fa20581d3e0ee6077fd3bf85ab358c916cc0f5607bb111341f0cc44007e32287912ec09eb1ceb458a8200223b9ac00880e0204021e810f6043e0395039680e70040429e5358781cbcd62042c5136da6e141439a7303ffa0a1c8a1e47ff229f8888005da09d322eec0e7c86aa43310199413d6067e0342034ec1c7e893f25efa2698161e48e44733b580d17f61815492e04c687ff22fbc0a70156616ac8c776adf216c80bcc0bce02f401d941e9e0f6f05ad02d78abdc07c16868814391ffcd3970fc30a1e47ff229f8888007e1433101d3115760ffe660b3570115fc0b0f02c483e9d0f9cd5cb0897157540c0886b2567e2331c19f60d076a05050e4513028bc0a342d910da2a19c9198e140a452fba608663219910ccc8cc70332833380ce4067e0342033b86a052f5e143c899f91a508ef431e356b109f204fa075703ce81e7655b1622003d690e8aceba143d050e479f34381a1a209e6a20554d8453f153fc08008a1e45ab23ff911be557e429281498149c052829f8a17600bb807bc4331027acab2e085bab230afe0543816049b7c87b264a53be083a333059161e058903d921ec111dc8ffe455d815190d2a869646638199419d60d471330a1a885cb499920a1c8a1e47ff34f29888005d809d322eec176e05da0354a1aa91aac86ac466381994199c06690335019c80cf8069503508335c19ec067e0352033b80cd011410897155411ef4866207473305915fc0b0f02c493218840e0f6643d8b161d0a200abbaa71554c26e02fd9415fd325a143c86622a9d92114aa8a8a1e44f5d5078200223b908ec88eb4e5215431982c8b0f02c48a7a43e64143913b609deaa4104004477354a83706d514045f8117809640817423f229dc0a8c842a456713b88200211c408d213a2440ba12a414be083b42a322b9d36142879aa100e87679c228e8147c0522081ba4b880da88d8e070dd4038200223b9370688bf022f0205d08fc889626d9074a45879252885cf36e2a634287a15fc0a870583016049b70cc1626050ef803a54100111dc8a1e420501158115c0458229294f291dae93a6433101aa50d548d56466381994199c0672035081a901af454e7260b0e7f863ba2bf8161e05890dc1a1d811d7c85420543015a90aec8aeb456b23298192c4092080088ee6a5ca102808ac08ae03ad01008080a075c69e52287912ec54be466381aa430480ed743310162813d626c6436326e281b1c06d49325066c0339152e915fd36d210ce6e0e0a1c8ffe6a58a14940f5cd0d107bd2197a892c1439143c8ffe69f9a1760a7f80f5b26d922bf811be54a344ed827ac72a94fd6143c89762a442291c14740a3e0291040dd093c12e206d321b510dac8d8706c701b28a7fe0d9f036e01c500dd00e1b071b13cbd3f1e3a851d44878882872287918ee863c69ff93cbd0cc40b0f02c483df90f7cd41d2a1983c9908d414942a25a281ca8bc851408a0a3a3d19d686764677233bd198e06650667019a40d100d170687035ec99363bc9664e0269c09ca8c47032121924ba4c287909aa0a1a063ba18f11d1ed08e0b93a36380e320648432481909188e085b0da2ad5f50ce4c948134f08ef450f23a3d2e88052444ff027fc2e4e8d8e036a036dc1b7e0dce07138121512fc089e20f9a1325096c08de4368a1b140d885c9a35b60a1e4747a26982e4ed42946c701b501b7e0dce81330a1e429224b880ddc8ddf4ba20361c1b1c070c0717836ec0e2d503e0a1c8a1e44ef03c991d1e89a60ba205c9d7ed20d8e036a036fc1b9c097e69810a1e45aba18f1753a5403450b819210c3206384274818b0266625ee16aeba9567a6212e1d4bc143918bc09e6a207444b273914fe0a24731aa0a1c8ffe432f4c6aa891935d5cf0d4f2988963d6e0a1c8ffe47adb4fb0a76c1ef2143c8c5e033114f2d15fc0b0f02c482c5c0f6487b0450f23ff90e8c893f29ed83d790abc62060a1c8a1e455f8c12513b609de03c8a26982e4e8d8e036a036fc1b9c0ddf1a602e2a04bf530583a354e28a70a074007ff94edd1d3e0ee603bd03bdd1df60780286d81dd10a1c8ffe69dc94e5c7834287918bd437e1d354ed60cbd4ada1ffe0e97474b53b0a842a197a92c439fc143cd39a29cda29f88880539c433101d38a07a87450747028790b020b0603a5337050ab8187b26053be087ad4d1283a7507a857f038fe9cb41cf90cbd448ea7288a7ea18b050e683ca1628a71c8a2f29000e9ea868214391ffc865ea38b04014477a104009080724a09104014477a1439143c8ffe47ff94bcd0cb80cba032f028bc26e28d77435e235e9198e06650667033fc0d2a06b2069d81aa00ccc0d5629a82209c08aa0482048301c840ea20764476783b580ed8893f29ae22bf80b1435fda0f352b7450f229f86bfa89eb02c082c180ec28ebf51662363885cf36f2143cd317453f103fc6bfa8afe2993a24fca688533f07ad03ede689418f10c8c0c8e039c81d9a63454cf5a346e8fa0c78d337299a219100c8a076998d1075a079d81ed261ed4cc51d5c0762933308ef431e34cac987a8b1a058da37b8477a18f109f204fa9aef0fff07dd01f781cdc0ec703d283dac1f5e0fbe450f227ac143cd31904d3458a87ff22aee5c743ffca628043a0f810a1e449f94c2d1dcc077a077d81e000ee8d0df1e0d5309421d0e5e85abb4c0d16ec076603e1338903f154bf4a5fed07942c54c6aa70ea3dde83d43ab80eb4076203b483b5d0eb8858a02b0144149b7eda220800850e47ff94b7908120455075701d680ec40ec743b301da4a5c0075c42b01481d13cc0ed742c54dc2853f1110289a4100511de8a1e47ff94ad1104e0459022d022dc0904090603a881d911d9e0ed6049f94add14fc44401a43a1db115fc066202c082c180ec28ebf450f34afd0ab809eb77c10b5766de236380e020e07070d81c5830f6eb9a08743aea0a1c89e6a38b0a1e45aba18f11ffe527542dd02dd80bd40bd70323032380e720efb02db016e01f74893f269ea287914fc44401a43a1f8915fc066204f581604160c07d447cf22879134c527742ae02afc0f929fa8170b844b82e4c84520453036190d8886c646c381b141b1c0dae038a01b989b964de204cba70190f308a37024302cbc1236845c87f152076614cdfb8477a28790c788fff292aa2c681636077a03da03ebd1f6c093f292c229f88880348747dba2bf80cc48dee16ae8581058301f491f349c715d6f016f90c3405c80add0f7f67391448e842c1439143c8fff29129481d13b6524643b803bdd0f0050db03ba224fc13cc523b1e0d050e450f348a9127e5239439501cf065540e5e44f301cf90cc4058a96cb043a283cb1100a18a8afe2758823bd0c78d22e427c813ea6cd428799a24866228d2499a87ff81f780f4a0f6b021d495182ae0e8f8a41289db29061386d143c893f02b002afca41ec4402862a2bf89d62521447abcec2850f334490cc408a728d2493a87bdb0fa03f513aa61ffe0ef7686dd208a8e2d1c482b00774a8ff947e11d3e0770077d9436ca36a8c5ea2470400440701ca80e7251b5462f11102891d47cd0eb40f3b03dc147168dac3ffca3d08afe286823178a266d1c54763a16201d7c885b5d350fff28efa3ab81d8e876603b49463588804e8da26708ef450f218f11ffe51c528e234341191c0fba43f1224fc0cc44d3d42c082c180fa88f9e4b93236190d8c8d8706c701c200da805aa49a505a9862f5131a8c094634a37e84a00723d0dd8477a28790c788fff28daa13e409f40f3b03d2b3ae87ad43ffca2cc8a1e449f946b10a4a0ee607bb946107bd42879a344878003dd03f1da1a08662057f1306850f4bfb07ff4287916acd19842da01ef10cc44c16457f02c5c0b14c07a143cd193222393f989d55344a14fc518f4783261ee86f541e915fd434208008a1e47ff8102408140eae0763a1da41daed0d0433102bfa60b410011ffe055c1d1f145dd08120750075703b1d0ac144e2a2ea84a0a1bb0fff28b521dc01e740f3b03d2a3d5ca1a08560057f13b0879f42879a2ce893fa2bd0fff03ef03bdc1ed40f6b24a8a3ef9a1a0987ba1b90400450f22d590ac00abf222394520a1a08525029302938149e052803dd01ef11eb68545433101a5513d60cc7095026bf850f22bf8a28687ba275507bc850f334490cc44eb1050f344e51f0e858104f58425d589d266a6d6c10010814075a03b49266476bc31788a4a512a43a3344ad14fc05840a4f9b1b821d0f5ba220134f4a24c0ebaa2473f21a2470eb703dc014391ffe09e62886a1cd40ef407b407d7a1f601f6c0f7f66da22bf8161c058803e923e69a21c30b91b5e0fcca779543b8c125442da1c21f06a212bf160ee90fff288201f011fff383a161ceb523a124e6e23c4136c915fc50e24354a35590d588cc70667019a40ce40cee033404504a1da4f8d42c402c380e92874a442dcd91821d0216c0800abd94475b12081efc9798422f022fc26d26cb63049436a08741d329ce43d6a13d6058a93230ee797fb0afe93230a7e888d050e44f35072850f22d5d0cc4058a2868a16f0a12ec3e2a10d39ca1ffe50b6453f142f0a19287645a43874087ff943151d8eb4871cff0fff25fe942f41f7407de03d283dac1f5f2546747f40f608008fff040701c841cdc873ca0031d0907ff942a108aa0750075701d680ec40ec743b301da40eb88ed742c54e8f850f22d5d0c788fff25fe941e5a12c85bc060b0305c1dac07de47e3a2f1c13d60662031c29c2438a5411c7e420fff284823dad0f71421e9a78508c98d50d775b3a9b47850f23ffc13d6499142c54e0e87bd2162a6d143ffc1f5ece721f6f33ff4376237691b0e06c5038a038680e30d6ee9b4536d21ffe07c043d701f081efe0eba07c3d009828723ff90cbc44401b5e0c2e4a098d06907c3d03da7290fce09b648b0e02c4028790874074a43a281d257e863f32185f2fcdd1ade8cc7034292e681d0e89e70de189c092596270246c70377c0e3210071fb18e8687ff81f780f4a0f6b9c230e769e2f0fff076301ed01f5e87d907db03edd1d2cd03d5afece72828722879a00207ae03e103cf81efe0eea072f1402513360518028c814580f108e8f449f8e67d9fcc85a5055f9407d2e1a085b050f33e4813fc0f7e5fb393e04bcc428790f8889eb0b93a5c99114c0d8e06c32363d71588dc603888361c0d9004e004ab027f8130e86ea03748135096fc26ee9b64cfe642ae03a3d157e0f7b61f407ea273fc28798880348727e803a7974980742071f8e9341d2c066227f52157098de09eb13b601d2133662dea1d5a8c3690a928a5f0e934fe6050f2e67d0a41367615fc4fe143d301e79690e1d120a1c8ffe67c02266c099c099e028c014640a2c4fcf27e813f4c1e7c07c19f9d35fd27a201d167e74fc303d74fc2c3ae428799f3e8c5e033113f1c1d1e874287810a1e449f8d7f44e54078844f585c9d1b1c1726443701b380da806d806f701be80e14071106c32363d0d928d87036401b280db806ea037881ba40e1c1dc908140e2a012ac09fe026a025ed1376974644c78132096fc8da2143ccf8d449f8d7f41dd40e5e03c421f1147684f8b0bcc060892e1a0a1e44ff0fd9c10b6147e1e4d0e8f62200e9e850f224fc6bfa078843e228ed009e809fe1fb38216c7efe3c9a0a1c8a1e47ff33d180eb807ae079f03ba80f820e5e046f83a3d127e4f5242b293d981efc8b0f264c2197813cc36bc1f990c2e42282085b7e6f050e450f22b9809a04f5843310b96113b609de079325c9d0a1404b51c544e048287332610b1889e6038229b3d7dc414390f7c8589264c227984768bee2080286c6070d810552050096f7529444027a1ad7f43a64d21c1cfe0e3f07ff32ff41d1c4f2f42c481d2574980abb9e6f139185430a1e679913cb90a4005228b15050e4433013c9d7143d6a64c4287999308662058781624143c874943a5227ac9e3413b5434aa34b9198e0cce0354835dc1ace107709c8c37e88972422027230bea080288ef47ff8104408240877043f021fc120e0722072b039bd0e740e7a073d93bc515fc4f03453f0d21c390414391ffc8e5f42c502c380b100e7e439a239990cbc09e6185f25430758e0d764334833a810b7253a143cceda44cd81c81127e4ee142ae015801cbeb4876220039f90cc44b5c4583030dc7334b4709dbac440021d0e5f850f239f913d6ccfe1ffcced7455dce76a76801cc59cecc440073f33709157e1c82143c854c21f407ea09cfe8a7e2220092851cfc86620583039999b848c3796b908ef450f218f19d7284f9027d03d690e8a86629b5f0a1e66e021988160c4c0a0c3d92d95982d2d7a143c872e075b83cec0f680f7726cfc45083314c16828733a750e5c0eb703dc03ddc0f5ccda242c5016201ef4cdfc0f63050e673fa11540e440eae03b101d980ed2075c6747a16280b100ed766fe0ebea74303b5d143c8e7f66db024fc75a8399f42c10760850f219881cfecdb6049f899049b7eda2e9c8c271e271a028799cba8c5e0331134f49ceac98f1cbf4e7147db03dfd0b1536d29cda4dc626d7339487c3c287915fc058a0587816247e9e0f7e48a09382d0f7cce4804f5826989c20850e44ef445ca72b8397c0f840f8703e2339466da539419ca2498f2729134f26da410e83a742bfa706c39f80fc40fb707e383d689b5c8afe021d4e0b8287213ca701c14391ffc865e028a828bc0a34137146bba1af1198e06650339033d81a7606a406b7132859c66bf211d7504004477338901cbe4e1d457f02c3c0b1234dd07bf21ef94e4cb67517140b94440bc23bd143c858a270ea12101cec0e7b9b334dc626e44d9587ff83ee80fbc0e6f03b201df00f4a0f6b07d783ffc9c1d25465a6eb7fc59f9043a1d2f050e44f34e008287338150b10058a03a4b37f074f49284747c3639fbac6cfc6a0e1b398b5f3a1d031a25e603420608a13cce8760a1c8a1e45830160413bc0f9e43ea21e619b968c37062d137710e2a87165d1ba2cbc118c09ff0362836381b5e06f20380037e827186b12143c8c5a0285012d40994c43b0dcb04014477ae8980c728485438a223680b400d87036d0379c0e043d59457da103029f43edd0cc48e720a1c89de1d70079883ec83eda6da43ffc0f4a87a807abcdb4850f227ae6dc439fa6894991dcf243ad896ec1ef20c78870a038c8d9dc85fc287918bd366e0ac0072026d9336607bfd36b99b303cfa143c893f61ef4d9826d29369d200e871946c701b19cbb4287909e9368e143c893f1d1f1494928f0fff07b5b36603d741988982c3a3a143ccc7843314b76a6bb8f5a84f5c9919f9c136026c9410e874b414391ffc865e98d1043a9b1f2bd9422f13ca89c889b191b0c86c646c3836380e1006d4038c936111d2c40de74340a1e4803813d24a3c23bd143c863c427d027d811fe0c8704cf89cea4bfc28790cc4c3de11dc8a1e47ff3343d15fc4d1245dd060910bb20bb602c1018c40c6006a94355235591aae8cc7033283338199e067203440347c0d7c067e068b834ec0d500cee06bd0343c228204c4269c211a0119c1455023f334ec72984d3d26a281d381d1c0e8f43a422af9f9042879127e4d41421d0f87a69fafce2228410e86b183dee0f84843a1d35050e450f813f0a43410010a1ccd2f450f81395139c9c1404b3210904734100111dc850e463ba3ffc146c8506028281909167c047e6690222ec11cca3d872b10400447723ff9134e1a0e44b32eabc0848042904732122419348bff05fb0ab687e383de80fc531e2080088ee428723ff99942982445db01aa50d548d5646aba1ab1198e066506670333c0cd20672033c0347c0d420d6a06b781af81a2e0d3b0354033b80d340d7a068781a800cd01141266aa11a008d408ce040ba2b1808fc88ba15eca106499ba0a36665b027ec122e056a9941050e463ba287c0a0c04e20bd321909192c319e080088ee4287231dd1ffc8fff0475a11d1105e0817421202118996e8a1f0283014140c84847e445d81224134e1a0e43110317c167c0c9a5ca602ffc17ec3a630ab5141444772143918ee98244354a1aa91aac8cc70332833380ce40d1f06b78345c19dc0d7a051b2403009f806424c10847ea63507c4863ba1909185c0c3f18cf046074cf0b5645cd818904e741f117eca0a1e474f2d535274c89a60354a35590d588cc70667019a40ce40cee03344c8588a0844b898f2143a0a1c8a1e442d85c990d8c914106c701c64200e04f41fb503cd913bd0f827eca0e9e450f226982e4c86c646c701c64200f31a60a1c8ffe44cd81338133d0f0208743a7a09e915ae0a1c8a1e47ff2197019740a2f09b8a35dd0d788d7a466381994199c06950359034ec0d50066606ab130f40fc40fc707bd131101d3c893f262624e995f0ce67d087407c442c0844b898084c281ac60f9782ae03a791ffccc3f5f91b99287ff22aec3e242d5d983e8b76050f23a69127e043a03e124e981ffc8a7e089713010749a858103ea33094985207c942af4c288b9426f0820022d5993743ffa08008b5647ff21570157e49ba0f930a1e45abb30610b78074e44f58425d87c5300c9829300a143c89eb97bf0a7e089713010143ccc0a04f592f7c1d1c4b7642ae4b5e850f21480127e10374747096343a4c2c1957144e98143c89eb25ef83a3893223a3e08028a1e45aba3ffc08280947025201294094c072503a901dc81dec077c477f01e081036081e02dc92eed0bb04bd6222f231780cc409eb25ef0da3412f6ba8493254bc4143d0afe02c501624161e0eea4777b266c3bcc216d3934276c66ea850e450f231780cc44bc3458b82c3c13bc0ede65e4a26983a1425ed0db88d870376038bd962424fe53c4287911be0edb49c8827f89274849e049d1475a5d60287997640f07622003ba90e848560027a4b8b850f231780cc409eb25c20267e49742bf897244b91028723ff91e0e865e22200c2e46d780eea42c402c381dde87795fa18543010b7120a0800846a1c22a22fc08c0081744d381091b3d4cdd50b140eea5a4387428a44025dd6d071626143ccb884331445ea5c102879970826f58ad70a1e449f874283a122879127e09a68bf90b57431e23ff90bf40c9b02e485f1a4c88e5f8a1a90bfa5b8a28790e40cb62049fcb60a5b2b29dd206ea725436b236380d940e1b038b038d8205045b30c754b6049c78496874342879134c1c829274b33f0e41399f5df04586828722d591ffccb1044cd81338133c0518028b129dc962a444725a5a2d981cf4076a22a68f868200a23bd143ccb2f4208011001cb60e5f43902393913d64b391afea1604160c073447332e9a91664176018ec8714438aa361c0d8a06e506e78375893209c32143ccb2c475b4b11a594a1c848a9a397a080288ef4c3d8ef8092368459045b03b381d74874043b0a3a9d157e075e42c08c2e10bb00c7651efa41bc38ac28791cac0eaf03d4827ae49d42879960c8e56075783b7c1e6e07a903a2224fc13d7161208008a1e622392bf508100877039083979932838fe0800850e450f22d59954089db051712ba50a4c0a4e0527814a01cb60759075b01ed80f720746449f82afd35fd2a98080288ef428732b4508800e5f4390227780e50cad942ec031d90e288d870372c9909afea1604160c0734473328b311b1c0dce93210a1e656523b380e98893f24a3a134878d4143994ee3be02555a2778955084014477a2879157e499a44d30116408b408b603b0a1d790eaa858119edac2e11b1c05d806ef81c6418ecb3e9038aacfe90d8a0dd65b0f0a1e475d12a64747c1d003787251e143c8e7a03b503a6d127e09a692790a1e654c239e80ed40e9b449f861ec134d251e08008a1e45ab32a1d0a4c0a4e0527814a01cb60759075b01ed80e8c893f055f83d7913d724ce143cca81439d03b380e98c9940f830a1e44bb1266494ee4a6f075d0397c1d1e89eb04d3493a8477a28790a40049e049f824e80e400740378904014477a1439143c8b56431e23ff90bf449d64208011000e408abf04d3027ac0e62885b24f10d53587962e171c32066cc87d00581058301cd11ccca2cc5fec036381b9c0711038c838e81c7c4a35465d04dc51aee86bc4663819940d640d3b0354126c917ce0bea05b529c1d132e9d8505bf025e8146e0648642b99f5863ba18f11ffcc388169ba1ac91acc86b4466381994199e067a067d81a081a0e068506bf834dc1a9c06922502a2fbc73aa0728650ba17b00bdc0e4e43212e764aa4c287918ee863c6507819090c920648450bc9e78287218f10ca2126945078192113ee0b2e025f0e6e0d45423b90a1c8a1e463ba18f16830072864d30269c93ca49e84503828dc14340a364324299610c9219f442ce0190935c698fe02f60688937fe0a5b023f212282a8c28790a4889fe1c9d063c45f38e7bcd3dc176018ec8714438aa361c0d8a06e506e783758683004d40d2e8e4e828722879937c8740455f827ac0ebcbbe003b0a216c0b022ea449d321aa51aac86ac4e1c2331c199c0669049b819c819dc06688b0f0a1e64cd027ac3787163693648bea05fb82da914b60a8e429d0f13440bc23b916ac8ffe47ff8301d17b60b6a429c91621151c8b3e454d2682828723ff987102d3761df21ad117de05041d0e2333c09f8552285624e9a9328287a143c8455039101d711cfe89eb04d3458d881bc93aa4c7c98e9b460a1e821d0720850f218f11ffe4985433101980197c07a51f8e86488477a18f192bc84f9027d027da4bbc9b19086c06c4436281b300dcc0e26044fa3cf9f9d09b191b0c86c44364a68a91b0e06c5036501b840e2806e60387031d9143c899f05abb258920f60b970260878685aba16f90bac0baf09950bc71363236190d8c86c94d152361c1b1c06ca038a01c640e1c45b318ed0fff03e02fd864a6c450624143ffc0f80c4401f7d0a1e42903ad28663868585ab315ad18bc493a45b302d9c8b1a0f86649e89bfc3e5415322e4498388b183e1a143cc9322497214941dce0f0e64908746935c26b0825003b7c1dcc45ca888f050e450f23ff98f8884ce04cf014600a2c4831248da1dc40e8887855fee05c9d47ec0d8e1cffa140515952408920e8a7e2469123909108c54d4200a287916ae894702520129410360776476da2afc111e2aca44ff110ea482323f54e54ff720e8444b21d1f054c247a923f40e8445c81d1f272a130701e215a58972751fb0157077c0e78a1ffc8a7e02af1234891c8040145abb16290ea0081e02dc8237c91a2c8e31c20236381bd414fa1c8f1116910888df0200a2d5d8b148947025281d40103c0b6f02dc83b6d91a2853e46f523638114d215e0efd153608028a1e45abb22119146885b24278e67d0b020b0622c532111128e04a40252812981036081e05b7816e41db687794777a1148114c485746c70376c1bcc071619a0014d89106c8a8430c02cb80a0406394260215e020e21b8a75fe8b3f031511a7d760018e608028b57431e2e1011b1c06c606eb8376c1bcc06fe0b9321290094a04a6040d8207816de05b9076da14d891068ac742b231764668048850324260fc167e1a578d3f061834bb07428895486f1c20236380d8c0dbb03808381c08028b57431e25c99128e04a404bda1760733e8581058301de587aa3bbe08028b57442d9213c733e85810583116299088894702520129416de0edb4777a1de508a408a6242ba36380e020e070e0488945d7fc18f11ffc85fa06e301c44098484c0464f05f182ec04e990d5286ac4663819a40ce40695033411fa6422416062c3c100516ae863c62c52251c094804a502dc83bbd12f68dbb436f2e9291b1c06c80597870191c5c44413827040145aba3ff90a52052a052b839680eb4079c07b78207c1e1e8e8e564ab1f250a98055e046f91f89902e399f42c082c181ecc87b1442dc79a8477228790c7885d809d321aa51aac86ac4663833380cd20672034a833b80cd0112e23f481ec58fe6858107b330f90886ec3f1024302cbc0a021c09023f22b790c90845c1a72a23990a1408ce0f250a1e62c390f8011d68f6643c92119413fc04b5062d3782820022c1814b43b054475a1519117e729a70808d8e03808381c0e2c478c1cb821760274c863a463b21aa51aac86ac460d830dc198e0cce033481ec50ce406950350833b80cd11d5a143c8f5f487802afc21a658c608028b5747ff316108dfe852902950295c1cb4075a07b78207c8f62855c1c20236381bd60abb138007aea3c38e67d11be47a607afb1e9c7080c78c06c709c043d742afc7474153087d01fa808a091e210b020b06089703d990f628e8e63c631e400f248c5a23c6a36380da80db706ef81c280e32f8a20a1c84e004ef443f838b3adf9c20236380e020e0787b53f380f5d05d823a28e1011b1c0deb03808381c0e2c054a031d231d90f5c8c3b09d321aa50d548d5643562331c0cca0cce0334819c80d2a06a40677019a087888400431e30f68225c475103c92316818ac061907b3219210a700e2f42a32361c14be0708040ba16a508d2059c15dd0a5a23a703d9918b4079261ed044b82283099608008aff08970151914ee0817445f84e890b222b5e1d1c840047ff22afc38c08f5f42ed02edc274c86a94355235591aae86ac466381994199c0ccf0334819c80d2a06a10359035a81a7606a406b7033b81af406a0033404dc48e2407b1452d11c54158c112e08a082c18840e0546429d0205d117e2e73456b2164030ac2bfc0a70085b0a8d063c489711c1c1eccc3e421f8870240c908e2f46c381c51d2743ff90a7005810c32a15190bec0b3a0cfe86048200a2d5d8ba28947025201294094c0e4703a801df81036081e05b7816e48bf8855c236801de58dc4c6e642ec025ed0dbc86c807173a4e9ccfa1d090ac005811dd50eef636521d09157e056003bb23ba914b413a6457f814e00d5286ac4663819a40d2a066808970546a35e83bbd8d96862a230846caa3638e67d160c46ba1dd5063c42ec025ed0db886de46c381b201c5e0e2e0df8064882b28237c8d7285600e85063c477531a41190c0b3f031501d09157e469b235711a8c76f517510dd88dda46eda361c0d8a0d8e037701c200e300db77c510ffe42fd013808c6206d003728379c0e05177e1b4c8da746c381b140e100714037a03818169e863942b63b4b8287218f18c220ede44ef118ac8c748c3b2324819210c920b2e030c031d90bb00742455f81dd93f5019b3170b844b88cdc8da646c381bc41bfe0536050f215b90af0265846c70375cc2343ff90bf44665232b237fd1b0e06e50389017e631dc10011ffc852c029b22a391bcc85391e25214e81b1c0bdb040ba704d789a0486352d08ef42b728b990af0057902bd011704cb0c3f846c7012181c0e22e4090b0e2f46c381b840dd40e1f031e23ff90bf40742455f918b50be28618064f09bb82290996831e23ff90bf40639430c019210e848e2f455f8361c0dc20e1f02f88229809843b6e0c788ffe42fd01c510e2a871646c381b141b1c0da6037281c481c5e06e2038801c704cb086485374217e4193c0742455f8265917cc845109810c5a8c1905d8031d238b937da25ee0e848abf061b86f380c728714438aa1c591b0e06c506c7038bc1b5e06f2038001c71dd4ce1011b1c06d206eb8376c1bd40e07046f917541dd4863c5b4721760733e8b0602c083bbd0ef2c5d922f3019210c30a1ce167e45d40315016a50e108d870372823bd0a7c0afb446da1258125c13261c5ebadb46c382cbcc04c2f1db474287918ac0a1713ad458d22e62157070822d2c1d1f45b10747ae105157c08ef450f218f14d8cbad106c321b110d8ca22b0d152361c0d8a0d8e1cffa1bb80e100e0e038c823f835d81a5921b90b575b49063c93070397a2d543ff90c0a860645ed817b8e51cb4b17fb83be007bf31688733e8580111607be82ec088b011de8a1e4b93236190d8886c646c381b141b1c06ee038401c501c1c07191cffa23f80c749aec22220524853f025da2c542969d3041312193d161425e4f2dc7ff4a4015ecc16043a54e7b9dccc1ca40ee2079c03d3115b00f3c8744442d888b00f42949f05830e67d0bb013a65fee071a90d528f3f62b6a331c14b4069574c13be01e8d260e0e89085b222f915891e6e079c03d6311000f3cc4620e89050e47ff315300f780f06039f03b5c1ef407e107e311549099c099e074f210e886fc1f121d3cc46203e22fdad0ab90d3212ed0f020800850e47ff219788a8488160773111000ee8c4620e830b56629da2d981eec444007c33118874dc2d598a6885b207b7911000f82c4620e9944e52228114a48a588f5e629689b35dc0c2afc3a3511001ef6b58c1d1f054c8a45040042041110072f41001081444400eb90ffe628e21cb01eb685dc02c22b6f8287311001d1e8e5e03ae05c991b0c86c443632363d13cc0d870362836380d9006ea037701c201b6c06d4038c8e1010dd244fd1ccfa2c1c73e887be5f140135088d61e22304886a9435523559198e066506670347c0d800cee06bd0450489d4078842872287988b68a1e450394d18287228790a2207884a6944598287312dd0a3005161f9c111881d0c8e7f03a3038fc4d8c8d8643632363d1b0e0d8e036401ba80ddc0708036a01ba4897a98244354a35590d588cc70667019a40ce40cee0334112080e94bf63225c03a1d0e928b0784cb399f4583816080e92874a5fb1c47e9f9c111881c7e0e7f225801d21157ce1060a1c854c04f301d187082a6c642ae036190d8c8d8f46c3836380d9006ea037701c140e1006d40374911f5304886a94355235590d588cc70332833380cd20672068f8347819dc066808a0813101d0cc48203a5312000e92a28e458382cfc84ca3f1c1d0f058214800476a2322138009a911ae733eba1d170b8b4dd0b040749435921ad10e948cc7066781a380d2404c422322138009a80e86450f2255813fc385351efae69415b66952143cc44c1d0f056013202496dc2043b9c1e0ec44072e73f6c1e4d0a365f098287918ee863c4b8a219210a14064907932e508321414940f5cc4401ef5043a1d37050a736b043a0e8d050e47ff2267a17c503fc3ba5110207fc25da17fc286835f46e7e88810dfa195e18ea14fcfeee8872862a1128a1c091b0e071475bf44240787a23bd0c78c42a46c3836981c5e04854324310990c300b2e06ef242282b741bb81bfe44261fbdac99850f21430a68c23bd0a1c8a1e447f01218165e43f946ffa1c010e02c3f146c381b141b1c06d006d301c081c5e0dde038481b600e220e3a132c2236c15f49aec1374214917ee08a0702230246d08b843f8428c88f79198e0672035910e35449e91b119df08c615bd08ee61f4011f9119c08e64339273a5f92c37fd0e00870146c381b141b1c0e2f038a89bb132c433bd73b0866906bd93718315089450c749b980e05040044772ec1511d688ce02342226831e21604160c0f6643d8a8944879e05aa42b721c210c304daa0c788b2e05978eb6c32441aa51aac8cc7066701ac81af413715a6f0c370f630afe02c482c3e0c9c287909e90dfa5a6e9b3c1f9289abc0d648d66435a2331c0cca0ccf033d01a500d3206a906bf819e419f4068906ad035f80d24439521d2a1439870231de11dc850e463ba28d9729885050283011f977648642445d82c9809c20c2702462eac426cc143916ac8ffe45f5069ed16d489fa0613b94c847721218165e04461dda847e86bba35e9198e0cce035903558274ce53a143e09fa0dfc86428287228791ffe4327076b81cf81f8c07e107df23a79127e149f21a6214600a3205110513814581e3ea3b4050f2216c2e4c8d8643632361c1b1c0dae037701b500e3214d14477a28790c788a37050d014300c9084854d582166808b8434f457f0d7f557b24e9a70809abf45733f06828730cb86bfa93a64354a35590d588cc70667019a40ce40cee033404504225c43321fb503cd913bc42651d82a23ad0fa2a22907d7216161944287914760cbf1f8a9726857f02c180b0239f443e8a8ed07c22d8be143c8fff217fa291c14744320125d8e978287228791ffc893f049f040dd1b4c86d4436b296341b0e0d8e036501c501c360e3608140216c7f780e7f03a603a6c1c7e07494743b081813bc430003a530ac45b2213a630a70b0f75a10a1e6117108c10cc40e3f03a603a6c1cfe050e6150a14600a220a27028b03a1985cc8afe0583016040e92874a5166236387080855c77c10ffe616e81d29161e399f43008ef8070808d8e7609040047ff30a8908d442af1ccfa16240e92c2b1042d8abc411d6ad91033923399276a8cc703328180019f60685068b0351c85708460215fa29780c280a8f5fbb9a9a85ab22da914ec1a0157312159814bee55a16ac941e44d386e510b580a5e099209669d82a1178e1c43ff9176e13a643552355d760a9c3843328333c11760d1706878269cdca4e2a0743c3ff915764238046f90a1d0b120b0f03a4a1d298518912e4663219990cd08cc70667019a40d640d7a035604e996eecbab90a1c93a656c5a277a133ce67d0bb013a64354a35590d588cc70667019a40ce40cee033404504225c426a213981d25186e0c765d2c8716850f2159484ca0e8742850fef1807a8d8e04ffb9ffa13101d2584ca0e875c540e868287227787efaaf66080288ef450f218f14b1a0c3702cb031d90e288715438b238b91b0e06c506c701b201b7c06e506e781c481c5e0dd603800377c0e140d9718660e14c169e887644bf0e164096c085604cb2d060090a84c9432d01350118c09ff7e890afe0583016040e92874a51662ef801b1ce8ea1ffe3a5e0a14fef211de850e450f23ffc2e4e8d8e036a01b601b6e0dbf06e70377c1c1e070a071381c644da641f603ee03eec1cdc0ec70b93236190d928d87036501c500e1c102821030d3ac0a48850a028603cb9090a89de02434204a102850e857f3a83827823569afea4e990d528d5643562331c199c06690339033b80cd0103c48a0844b8e0b4287982e48a3783e53859775508df20bf907ad6b8c8afe1afea176204cc100111dcc1da4457022bc0eca0768020281d5183b68afe1afea4e99827a86a9493919fca0ec063c831e307287fb83840602d0192111de8a1e431e3016d0a02091a04bf02d3d0cb20452132f0400428722bf80b120b0f1afea1760835c8738073b810101c9e87324733a4e9908d406a946aba331c199e067206878216c11d69b83428901180134f04f616ac8c7760c2b0681181e0608030481f556af6846a02a1044b90aec915a0cc941934477a28792e4c8d8643622361c0d8a06dc036883c690a021359755b050e49d3304dd0d5286ac5d82a24dc198e0669022f019c80cd007cc48971cf6879781e640f2893a6609ba1179d82c1439143c89de20bb8d7f50bb0409904ff0784857f0e1010ab83be0111613fa8477a28790c7885244503814281434050c0324212150b34048620afa17606bfa8afe1c2022d3d0ab904060a1cc14e457f02c3c6bfac14d44ef0393c1e5e079903aa01e55274c93a2422e0246d088c1e1282425c9a080088ee6090222b8115e047c03b281da0080a0754609e8d53515fc05810e352f03c3b044e990d548665033f0345c28aa67fe15fc058905878d7f5274c86a946ab21ab1760a9c380663833380cd2079543e6219c819dc0668045f84504225c142c11d73ac1357f4116439325c991b0c8d8f46c381b200dd406e9026a4100842d888b02e4c8d8646c7a361c0d9006ea038a01ba409a84100078d01e380f148b061afea4e9927940f164587bb859df01afa830c9a5d82002287916ac8fff025001288128c0e46039203a7c0ea20770077301de81dee8efa077d83bfc0f00080602d803c190cc4403942ec027ac81a8899b076d21d05127e172646c32363d1b0e06c81fb481ba80dd204d404ff069750c325d32143c94f703a0a24fc293e40bf450f25c9d1b1c0ddf2061a28dc0a1c89de03b7212d47150fdd60a1c8a1e429221429ff245c9d1b1c06d406df837381bbe0e27038c838f80a1c8a1e431e302350a241141433b219941a2e172646c32361c0e2840a00292214281434076e4324213910c320c3b0c710a1e451b90179161e0778604c8c1603b7412d411de972646c32361c0db8097b4c4781215113c34185a46897ea04501db97ed23b6a11de850e450f231dd1ffcc05544fb828dc80bc8afe02c482c3c1ddc877842350623c090ab859202fa331c1a2c0d770ba82271d341c9371022f014181876047443212690019cc8ce742c901994199c0cdb033c8359c0918860442f7088783391715850f2ff7029ca222c73ff08ef450f218f1140c0c9f74970a1e4292228680a1808ef431e21b501c1e070a038c812150c90848602cd05d41198e0672202082d3d7ea06bea15fc0b0f03bc211a8b8ac28790a488ddf46c73fbc8287228791ffcc01e2002a32e8144c0a2f09b8a1af10cca0d1706b7027ac10b60a1e5fd581d0580400eeb575222bf8160c058112b18eee9fee22afdfeb4287913360eda43a0a27ac127e085b111605c9910dc0eee46c321b19160c0d8706c70ba901b340dae037881be00e1006d406f70d578775c28797faa09eb0a4f8ff8d15fc0589058783bb90ef094f7042d8143918ee8ffe429c01521261486954697234bd33168cc706670333c0bec0ceb06bb81a440ce8064243260ff6cc29427783b741d057fb80eeb5fef0216d75242c1844583bba157eadce13bc076e5c540eda83772efb46efc2bf98534287914740a3e029001488127c1037424f04b881b4c86d4436b2361c1b1c06ca06cf81b700e2806e8070d838d83f1e10281d428ea2476d412d5d4ac1439143c8ffe47ff831780cbc05dc1fd2a1c900ea20edf03b803b981dee8eff1fd5224fc3a0c143913cc058403a0a53fd3f9c31dd1ffe3f914607019001cee0e7a03b401da81eac07da03f003eed0a1c8a1e44f3016105f9a399f449f8e9b9fc7aeaf43a64143913cc05841d5e839fc1c7e07441890a14391ffc8fff026701460757a0e9743a239799c6f811d911d688bf285908ef431e22cb8165e4bfe09504eda127e3a5a0da80dbf06e70377c26589ca616ae8ffe42fd02e385f34fda43c445ca1c2043c7d143c89fe050f21428ba342879127e3a7a143c89fe26d70fff074ba28796bfa8afe04f58fd652e8e9b4e1ffe3f5602c08fa687ff82c181f36a2cc46c701c6475825c9a143cbf49449f83a3d0e94858161710fff03e023e991d2e85816bfb1adf0c91114142c1033ad198e0d6f031aa18d1187c06202f1b0bc71eb526be0c75043a1d1d040044772afd408eca9e811d70b564675a33b9198e0cce0359035bc1aac0634431aa18402f3c34ec16d506725d2f8ce7850f224fd393c10e83a049b39148e27034e4b27030e330a1e428509c091b1c071908039714821d0741850f218f11b0c86c646c3836380ddc0719080394d09afe8e8e9afe8e7f821d074485bf016f912dcea1e1dae07ac03f083f181e3e8e9e455f83e5d7ca2399f458301f452e8e1728047722d591ffc86d406db8377c0e140e3a1f1403cd97d848d77435e235e91af68cc70332833380cd20cda034a834d80d640d3b0354035b80ccc0d560677844b87d968bea02fb017f016d48625052d82a390a7423d742ab06add153c88ce0221047e85ab23ff90c04be9005b5214e47cca0a8e534919fd85ab231dd1ffcbea24675a33b9198e0cce034a834d80d6406be033303558225c3ead030122f6c0bdc0b6a5f32864285ab231dd1ffc8bea02fb02da90c848a5b1f0ca2a390aac96d2143c8c77431e23ff97d3485f60321219258d0c3ff97d248cc6466381ac80c048bdb042dbe7588970f9d5080088ee4477a3ff917b60a5b0301235991ace86650667034dc1a9c0ce7069702a390a7408175eaf82399119c047e424301108090a9b2842d026a785ab231dd1ffcbe5e05b5214e47cca064242f7018090d648d674663833381a740ce77c7508ef4328831184cb0859c02d00514ce19c31dd0c788ffe4354a331c0d64060242f6017b80c8486510324230e9cecc3ff9274c85fe0354a1aa91aac86ac466381994199c0669033901a541a760cee03340f8852e4e8d8e038c844b8465e85410477223bd143c86d4036c0377c292e052442860e971090a859c024306ac1156c847e422e01244473423bd143c850a02922537c090a889e7b03040043e8a2968160c112e15eca1519117e4d6a0c788ffe4324817b80c90be12193509f729ab0b1f34ef0ffe5e9ea1760176e05dc076b81eb00fc2073e07e304e990d5286aa46ab21ab1198e06650667019a40ce40d1f069b01a981ad406be067b01a101a3c0d3b0354033b81a0c0d7a03340450426e2112e0200228791d3c8abf04d303e5d7afe0817429d0f6642e5008ee436a036dc1bbe070a038c8f71c1e6c846804732f745091c047e445d812200c2ce53211dc88ef42872e971090a859c0243011f9112e0505092b08ee4477a287909c03daa0473223ad7b6c3a5c4242a1670090c14df023f21491112e0a07092b08ee450f23ff9091c0a161ec0a11f9736a844a048782fbc741cb95e080088ee4477a28791ffc84660213011f9090c048542d0028584cb0b9b5432882fbc4d242ada0a1c89de079b25c991b0c86c443632361c0d8a0d8e06d701c201b6c06d4038c823bd114c04521ec08e971090a8b470a6f8231848dc168011b4f5520a1c852e0b93236190d8886c646c381b141b1c06dc037701c201b6c06d4038c8f57c79d4097b42290f4b011dc88ef450f2239908ca3d531ac5a11f9146e04860242ae94cd3b4100111dc841a045d011f9091cf53a11de8a1e4242abda40b404aa674a62d3e143c90a14467027dc26d63cda11de863c47ff81b500e140719071d0e971090a8b3f0a6f819210c920c3a0cfa216500bd81546747c399f42c20e7d81dae07e107e30e801143c8abf07cba7ea05c2e19b30897026982e8ef4aa13bc04b51e6d0400428722d5979d28a2f04ef0e7605a6ea6af079b21ac9198e06a91e8102da9496205cc0547214b8102e84220b93223b911de86c4436321b141b1c06f4070301b50791a053e023f21218090a85a0046d0996118b62bee143c8b57431e22df879d42d2802df212e02e4c8d86436221b191b0e06c506c701b700dd40708038f01b5012f6bb8c032421401cd2c255878fc8de85a50040045ab23ff92e4c86c4436321b141b1c0e06036a0f3250b580bdb052d82a3914de053a040baf13c789a2d3746b32359d0cca0cce069b835381ab40ce71e2c08e6828722d591ffcbcb3465d032ec26e2b9de06bba1af11af48cc70332833380d640d3b06ab02da90a720bea0d6f2911c5474100111dc850e45ab23ff973b02d375357892c40d648d66435a22a39198e06650667814b80d1c06a906bb835ac1afc0692040ba2da979068bea02390f23408fcbbb2024401858146cb94c05038f2247380e6d6091c08971d2e21670d90c31dd1ffc85ee054d06bc90cac2abe0800850e45ab23ff91ffe3c6e465d04dc51aee86bc46bd2331c0cca0cce0339034ec0d500d56047322da908cc8fe208008b56463ba3ff95a6ea6af03592359d198e0cce035481ab819ce0b6a447322fa8084c084f023402ad9174c8ca634730400463ba3ffc083408ba041b815450b8c8c960b29046502393c46828723ff91ffef0fa16ac8b6a5258a518c6ab4143916ae8ffe47ff82df817b605be5e19232ec26e28d774663834d80d4c06b20603a1558202e8a9e42210594847722d5973b02d374c5001ac91acc86b4466381994199e0671035b033581a6e0d7e03490f06408fc88d74221020ed0aa285c4048bb94c8477218f108f008ce079b2313c0c5c1a96457da192499e4efbc77ec870c470d2386d1b0e06c506c701bb80de20dff038a038dc0de80e06036a01c6476f20ebe45830e67d0bb00e7f431d218a9dc2cefc50e328d8e036305c9873fcefa1157e39fe0e10870a46c3836380e180e2f038b1de687ff217e875821de6438b236381bf417260ac304014477aec111b1c06d406ef837e80e140719071d038f877128714438aa361c0d8a0d8606f3837ec0e040dd61d810ece1de2c2d5916d485de530c06a987ff217e82e4c0e8642b0a28790c78a0f305638eedc0c9085f002cc014089ca4ed2d0bf07616119c091b422e08e6847721ac91ace8cc70667033ac19ce3b9a08fd089e093508ef450f218f10c90a6584597014000b40048544630100545cc891b4d708108029b422ec473435dd0d788d7a466381994199c0cff033f035580978897749ef8eaec25a42879167e0a1722233b2f1dc203cf87582e592766631da77008f3a1d6085c983a34ed9d747c85d8031d231d90c543b331c7f0401431e2eda40c90a658430c02cb84dd8a6e8431ca17880af0056e456fa1548084214da0c541a49768b063c5d9e2176020508bbf0386238690e1c8d87036281b281bfe06f4070301b242e4c3b381d9aaed140c90a6f4132c2e961165c063942bc09ba10aa415ba0802862a059f82bd90af8885a0a7d062a059f818e5169eba5c42b60699115ec846c0a7d063a463b218a8766c8a1e44cfa3a18d73063c9ccfa2c183a4c28790c7889a611d09ae68200a23bd08b2045a045b812081d6c0ece03b502068081c0eba4ef321c311c348d87036281bc41bfe06f407030ec341d7eba561d89018e918ec8c57031526f485df81d01157e0536029f225385830ec290bb0ec1e0c78863a5ca78c769a0922afc3a04eba03564386c0e2cebb208b208b647c1056c4c25063c47ff217e80c908e2f5d7ba361c1c3e17c6143c8e2f438c2361c0d8a06e1037303898130eba11051b84cc85aba40a00c74a6bd18ed06690e1aabd98e38ae9580b7c8c5774c90b0615711fb3862d030dc31cc2d5d18ae05d515ed08ef4717a38d91b0e06ca038401b5898142879127e990675a040de178ee1ea1b4c86d4436b2361c1b1c06ca038a0386c1c6c721a198c86684663819a41ade06ac36870d864364a361c0d9486de1ffc85dc7477040045ab210a409600a8e42e28b6a9d51a16244b1a103771970400441b04aa820022138a2ac100511de8a1e429221404691a048544bda62600858b6720b12258d1d3fa40dc1b1c1b6056e90a1e45aba18f1146e050009fc3a9582df230d9c244386c08028b5746cb036ec1bb6097b441f0256810ec85be431633639d43212d412ac25ee09a88f7e4d8e1006202a1b720c748c764e43071f89fd49c95385c14390bb013a6431c21aa50d5893ff438a21c55198e066904ef0361c0d8a0672033401e691b0c06ec06eb339986c70371813fc4d3216ac85c005bf89b782ea8afa85ab231dd179e2a5a0a70151a198e0cce06b3b85b8477a1b500e14e8f21b1c0ffe42fd221985aba186835c815c2143c8b2e05a3869c1146e126a186e31da690e3a6a690e1d1674802d3e0db88dbb436f2361c1b1c06c8071781c281c5c26ec169f3859090b34870e9d0738073b9e5a89858b4f82c2354d836a01c280e32ab4a7466863942d00683438b423bd0c728714438b2361c1b1c0da6071781c28090aaad242d522cbc7cf42d5d1b4c86d446c3836380e280e1b031c81f882df42c1dbfdc3ff9157471a611de863c47ff82c6816360faf474b23dfd0ac02d3a16ae8ffe42fd396384772143918ee8ffe47ff82838141e047e432122cf8164c05ee055b229fc2a8c161074f423bd0da80dbf06e70377c0e0c070a07138e794242c1eb10b081e7a73e2858402c08fae83e2216087bf47614844c100116ac8b9f02e9012c03356198b0547220e840bc6be450f41d810b003afa1b1c8a82143c89eb04f38f36863ba19094d2486bc433286a88ebf8a1e863bae57c7ff4e05450f4100111dc850e45ab23ff917de0504051b212f82646098e4262a205d089804b1023f22da9122e048a05ed814c42a8c23b90a1c8c77450f82838141e047e5315064285ab24c8c5ca4131611de850e450f21b501bbe070a038c8149129be09f70242a28d9091c05a00284a194532c423bd165c0c3a05a7a26fd0b404ace143cb960432e0401d0cc4071946c701b187322b9701cb685c984d8c4f8e15743e5e731c8e9b5afeb5fe9cc421d400eb40e7f5afe899003ae4e6150e98b5fd6c77050e47ff2e5c9099c0518028b0e5c072ea39765aa681d101d3ca76c042db1e4825a897b87753964853f09b194e541d0a72c4396e47472d7f564ace5ad0e84b5fd4e55085b13630e5916a9a0e9e428722799863c5c98747c2e9c2fcc1d116bfad8f26d16e54e19d68cef4de98331c0cd206b206bd987d833e01a20a51433e80d12528a0cbc1f122e1a384a42ae0216dc9f418a8d7342d59305e3ffa11dc850e463ba3ff9146c85050283011f90c848b2635f70ffe4328830fc0bec92ce0a1c8c7747ff2e369133604ce028c01464144e051603a2039fc1d1c0742074d81d301d0cb90f4663219990cd08cc70667019a419be0672034a81a980d640d6f035f035e80d5839140747a2af80e90b85c074f283050c6a8bdb41ed0b56453f0ba900a90a0f03351040044772e3ed14fc385817520d5d1198e066e034c82a584370b8fc4697a333c0ce808eb42130124444d4c3a05ab428791d1e8abe1c2e03a7913fc38ef0743a14280a48a6c6480706ee8200223b971be04764475a11a0119c0817445d011f919d68cc706b7818d10c6a86212f6b0cea4334835d80c68b7830c6b040044772e32d08ac08ae047d01d940ed01b890dc381d7137068abe0673a75f075dc1d301d360e8e02872e29d145e050e44f3027787176877103d621e41143c899f1c54078583a103a791d0e99b31ae28e2d143b0dff60e908abe0747a15210a7219e045570155909d43c990f8887884a4a0985850f41d0816ac8ffe43a20e1c43366389d4334266ad40bec4120a1c8a1e47ff2e1c81d1e8abe03a42e2201d3c865e1b5e0da08315408eb49c883a1d0c688465025a830ec70f2de0a70ee8cc70675835dc26e21cf146b3a3338178e0ce7023b223ad4452074a5c3c26c684ff0e869b1f9a2a83590b4dd55c407495115a6c68fe4b4ca82872146822829c3d4675a33b919de8cc70667019a40d640d5606bd988b8663219990cd099ab4663833380cd206b2336d260d4d8d0ffe5387860591498a1e8354a1ab1198e0669033435748477a287913fc0524428601428090a84d4046304de83a101d11c2341005083cd39a1cfee10a0a1c89e61b5e04749c1b380093818377c0e1410bf42d4a23bd143c863c5309a43b9196c53aa0a1c8b56463ba279813bc085b1c0a218241eec0fc643ccada406d2e0f9f536303e1970468d8e070db813836a01c280e3210bf5385816a555a40b1f03e5216700faab597452d04a2573e413443c743a39c0941c59c02c1d301d3c8e875b4809b181d1ea76c03a426d804e16902806c701c59c02440a018ec863a461b018649c343a6c0e98085b6fef26c61d1f2e185c97050e47ff219784e3c9c4a0802850e5bad2266c0a3005191b0603a191d1c37c9074f29b181d1eaea403a426d804e16902806c701bf81c0e0716136b81d256fb48416020aa12d812acda3a0800b7d14339219d1198e0ccf0663034bc55ec205e08ec88eb422f01194285813cd0743ad6143a54287918bc095604ff0de506f5004764475a11706f6c8cc706b7818d5183609bf46eba4b891b1c0a1a4c270400447722879198c0ceb040ba88a408cc046803a5211f91d0e848602853689820021005143c867246752331c0cd20cc606bb0205d0c6a863442110306c6f0604154743a142825c4041e137f0401420b01055096c37644663833ac6efa8cea4334835d80c6a8634461d8de0c1d0e88576f0506212f870a1e4285027690a4890c20dd908ee450f22d5d08ec88eb422e022fc1174046503a4a11f936e088ce06c703a1d1b760dd706ed8142812f689bf44ed29b180ba80b8f2fdb067206b7811d90c6a845c045f8306c137e87494e528dd78200a143916ac8c7747ff2da846e128416074703a790cbc30b915fa8daf00e929b7046c701b181bb604155b992450519d68cee4677a331c199c06690359035a81ade0d5606bd818d50c68979e0321260700ca42e74185d0b56463ba3ff908ec88eb445d011946e328ceb4677233bd198e0cce033481ac81ad40d6f06ab035ec0c6a86344bcf0190924e286525ce908ee4477a28794452047e43a521238119c0e874285012e413b48c5b09c884d2038bc12161d1c0400428722d5918ee8ffe474f219786172081742110daf06de291414675a33b919de8cc70667019a40d640d6f06ab035ecbd2c1005143c84764475a117008ca04690233011a00e948e874bc981428082a88ee49c8812b0096a36d04354a3559198e0cce06b7833b80c6a8634423f2306c1876045e04ed24be83a4c2d5916aeb6b403a4a6dc11b1c0dbb06ed8386c12f689da5b3c0175018760e8f4bf6a18d15d480b7e094e0b6a8339233a92fb80cc70334835d80c6a97d42f730b565b57a33a92fb806695d1708ee45ab211d911d6845e0233011f919d68cc706b784ac80c688b6a42e7113d87470da406d2e074955710da644d8c30da1d1f26c615c58e8f8db8230dc1b1c0e1b038b102d861b01864e3d41b2528c250d228be25ee4dea287a133ed0626bfa272a6d11170a0a493686421d075c9aff0b2542e1ad9d237b02d5a1ffcad37455d060dc0d649a69431aa331da74c52790c446ca634f22d5e0b528b2e2679046a5c0336061b2b2266c08740788450f218f12e4c8d8643632363d6c188d8706c701b20114c09fe04ab01b840dd406ee038c81ba40a488987450d014280c9084d4064d9a5d9b1d2216c4c1c079e03e08d8f86c9a0f7b455fad2c8b93288b01b0c86c943df2361c0d942d37438a01c3859f8102807bf218e918ae9b8644582ae20f7d043a0f3d043a0f83050e450f23ff90874079e03e081f110cbc30b904d30d8b86c185c9a08008a1e42ae02afc4d8a0f7b57cf873c51efc8d6746670339c2282085b0b93211485a2808eb46c321b110d8c881742328361c0d8a0d8e023401bb80e100db6036a01c641e4c850a6b170a1e4363236384c2690ee450d14f29b01010e80a1c89e60f89260e0287227786b8c3c9a08743e1a143c8b56463ba3ffc14fc354d46070303c0c1006090320039dc1cf4076803b501e041eac0f7603ed01f801f76893f1adaa276c10b635cc428723ff913cc0fc642c482c3c1f3e87d5455d814e008008548434aa1a59198e066506630351c0d4405764238811a427582b5a0a1cb5b904f3027781f8c87994b93236190d8c86c946c3836380d940714038c81c3820500c764d99863a8287228790cc409e61f8d0400450f23ff96b48865c033103f190c6a8d6f435d2331c199e0cc606978216c254e8abb6ae1050e47ff2d5dc1f8c865e031aa35bd0d748cc70667833181a5e2fcd6b2b0ffe42af21d7842d810011ffc8abb157b01525102e852e03e522afd579c23bd143c85244a6f812150b40126a16ae8c5a0dd1a18e50c7485d5057d230dc563c23ad4b1c13960b120b0f03eaabf6c7cfc287913d6085b6add0400433901a5408ec8549557b11578b93288b01b0c86c64364a3e7d1b0e0d8e03650bf6c0e280719038701f5520500b0f390d0abf3b930400450f235bd198e0cfb068b013d013fc1747080385d190a1407994a1d21395109e259a0a1c8a1e45ab231dd1ffe34fc42f302f380c820738039d01d941d9c077e07b781f71127e3527428c014640a2c149f1a96010011ffc860243592359d198e0cce06630339c1a5c72ae1ffc912e46632331c0d64abca1ffc94161a8fa44b9198c8cc7035902aec603c1439143cb51444ed8279813bc07e14797a19880a1417d61e35040047ff2527c180e86b246b3a331c199c0cc606758339c1a5c1141395706b246b3a331c199c0cc65a31050e4288013c813bc04c549918967850f23ffc690e0fba03ef039b81cde0ec703b201df00f4807a507b583ebc696c09a669cf1805227b0a1e47ff9a5a8310830fcbdcc216da6e420f84dfc28791c5e8e3646c381b280ddc06d61a4585249692850e8b93236190d8886c646c381b141b1c06ee037301b501b7e07191a458d33513b6c35e697e097e1a63b0d787ff22aec3366d15e0a1c8fff04f3027781f7c8f2e536984cb1a0c41439143c8fff186ba279813bc0fbe479729b4d30b414391ffc8fff04cd813380a300519028b01e312e1a085b0b932ba901b0c86c647c7a361c1b1c06ee071b81b500e32348b1a4e29b4c68763efa11de8a1e431e23ffc63c80fbe5a47228dc0a180a1a0242a19210be00b36272914d1143d097a04bf84c98477a28791276049c090b0a1e449f8d0e90ab80abf0f2d0928468240f5f07cb03aec0eec07a003e483e381e7e073111da02879688c89eb02002143968a0345a428c08fd80f8a885b0b9321b111b1e93bf036281b201c0c0dfe056387ffd198e0cc606758205d4542912855ed19b3101f8216c08008b5642a42152561b48539020e2bda8287228790a2c0a2f0cd98269810b60548429c892d4cf0414391ffc8f97432f0d10013ccc4860a1c8ffe4267014600a2c328763c90a1e5a080d048618a30b807af83e581d76077603d001f241f1c0f3f0398813d0143c89a61a0b219880a1c885b0b93288b01b0c86c656bc2361c1b1c0516038401b500e322ad2175707c6850f214289adc14391ffc8f97432f313483908c2e03af4100511de850e42a60caa513b6051605178caa867928455022c81208120c0eaf076783b599ff48cc850f4143910b609e619eb076c850f22d5d0b7c870c470d2361c0d8a06ea06ed0cfb413ae852442801386850f218f1146e0a1735750a1e431e212e00c580bbf027621bb11b0e06dc038a025ed0c708619026e133085aba375c1bb60e1b16c3ad8987ff22aec33662eae186d215250ec2852c052f82c3c1d7e8596061b9280850f2cef11cae0772079d862ac1eb486620b93236191b0e06ee026823a185aba18f167508b7605bb819181cec0f4e02872216c676009e60fc50a1e433105c990d8c8d8e175701f51161e9bc2143c8b5759c4a16f016f40e7b03d50ce2d0cc4085b0b93236191b0e071417572b13820021005672004154211025bc102e84ec445f9c5b8200210585bc0081742349b838287227987e3c1439143cb3714331032fc0cc2338144f30f7a8200a23bd0c78b373032421c651b1c06c619bb221f810feb4722e4c850e44f30f078287227987dbc23bd0c78b368458d02c6c0e6c0ef603da08de82d4410e40a1c89e604ef049699b04100510ae042c13b53337199f89c2d4d9a0d8e06ed82d5d1ffcb34b45bd81d680f380b6e07bd22aec10b630ce0cd98c3690a928a5f0f633349078397268200a2d5d56e684a603b883b7910b62eae03bca31696ef4100511de84110209021f810fe0e7e591c845487ff2ccad0e440e56073f22aec336605890587839990e68885b276b331e07ff21eb01dae0abb0cd9862f85d5c30da42a4a3eb914be05850fa30b0f19790cc650ee232e80ef3330c5976021b82e4cb2f046c321b110b320d87036281c201c1c1afa0b5108ef450f2cc082e4c8d8643632361c1b1c06ee036a1328850f221b82e4c8d8646c3836681b5c06ee037881be00e10052442800cb6c65ce089e08a9079c19740f66850f228dc65d8043428eb0a1e450b01e400f2a885b5d5d0401487aa18f10d8886c64362836381b6c071903242168408a0126a0802b2d4020aa1b110d8a06d11969846e842b84018200a23bd125e0857020aa1b110d8c86c506c701b441b6c06e6036a036fc1bdcb27e143c863c59592caec13ac8c5603242140025c44fb2143c863c451b8285c142c064842372186426fa1b42143c84ec4275231b818de0a3704bda91204ddc9e647ff43ff94f3204014477a2879645431fe44130209c08aa0459045b01208120c0eaf076783b58652485210803a38bd1b0e06ea47c1050e47ff2c9d40ed8865e028723ff910b631214267014618f242178225c86644333219a10cca0cce0334833781a76069a035602a5811dc8b5647ff22aec3fc6c5de64e6888f1d4f326059338216c1ffc8a97455d81bd91bde8d87036401c200e34c90a1ffc8589058783afd0ec28abb042db19f842d8c8bc1ffc8abb050f227ac649405aa5921216581c5e871946c3836380dd406f1037c0387c0e2830e602aa28f7d87141c250e1486c506c7037580de4071611efb21c831e216a90b52859802cb019211d7e8b3f18cf876186cd21b391b3c8d8706c701b200e180e2f038b03858c2443ff90b120b0f075fab6a43b0c100511de8a1e42088104810fc087f022001104120e0484073b039ec134cc85a0df207101871015550aa8859661cd045446cd2366d1b0e06c5037281c301c5e06e2037c83939143c8b57431e2c8080c90b20002df2286812dc13260b3005f00aab0bdf04ab84c28200a143916ae8ffe58992266c099c0518028c8c6790a520a5603ad01e701e7607b403dc03ddc21e00f0f450f2216c63cc866263cb31ce07bd2100111dc8b5647ff22aec3fc62af84663819b80d320d3a035482a5816d49ff54d6f214e4124e0548444d234bd084c4ee6143c8ffe44f58c6e408a88d9a46cda36791b0e06c50364036981c5e06f9070b02a9d55a4059607b321ec527feb6a211de8ffe444f02aec635a8d8706d3012155930858905878c6803d8c23bd143c863c437701be0154e859802cc812150dac86ca071b0534832443d995b224ed608028a1e45abac62d128e04a4025281dc40ee40ef6077f0206c1db6888f042d810e461940f0743312acf85aba18f16272318342f4817a817ae0c8e46d508ef431e2216c62cc84f904fb01e192e4c888f06c32361c0dc24d3216d49ff54d6f2249c44d4100508a88856020aa36190d8c8d8706c7036b80de206f8036a037b8ee4c5c99087204340437036190d8886c646c381b141b1c0d9a06d701bc40df007080368836d80dcc0e26036a036fc1bdc0719189f8401c62921dc903c28c32878fc23bd143c89eb11158ab48152e30c20242a14303130b27e143c87aa078f2c3283b9286621f8f063c464783d1c62660fb7442db106862f2aa0989021d881e8e31251894a216c5d5c07d24587a39c828723ff91f6e865e62430a1e432e019881f6eb102620f08ee463bac43909ec09ee04f7813e00eac077103ce03d380f54063e187ca28790cc4050e584d0ffe850f2c4150cb80662042d8c381504c3b5e61903ffa0872c32a10b6c3fe0cd20bea2785050e47ff2197985a4c3d10ea00eae03ad01d980ed230a655e718861f8f0a1e44d3027acba2c2d591ffcb0e049b8a35dd1af48cc7066701a540ccc0d56055d815213f9266a208028b57441f86b94537441ec223042f21ffc8abb0cd9815210a722b8133c1040045ab2c34c7ff4100116ac8ffe55cb82aec33662d84101f87c4c2a441658186e42d6118e05340ae5086e021a2a95855d8a088611467ba1ffc9e5a42af073085aba1664111c2ca726970c77431aa18d136868c1e35ff30b2616f2deb1ffd0b5643342495c9e1c527c532e660a16ac8cc643342331c0cd206b206b781ab00c6886354bcf017048ed4237c609284f6039483abc0ee2079c07a381e981e9c07a9182e079e83d62197816ac8ffe455d8c1d4610c8cc7066301aa461140b6a4fe4a4a4c1a5eaef5256f0b5642d6014e4490c152208008ffe434401a540d640d6a06b7815250a90aaf60302a18d52526126f02ab02ab8413c205e16ac8ffe4433021780862112e4663219910ccca76c066381994199c0d1f0359035bc2fe60cde034d052150c0c86354c7802a580b82827a10b62ea4079fa496982bc11a84e3c5c9910dc0d8643632361c1b1c0d9a06d701bc40df00708036a037b83b921e1608008b56580f212800942075103b803b980ef40efa077d83bfc0f0007744287228791ffc8abb181983c190cbc09a62eff0a1e42c482c3c1ddc87784c41226982e4c886e06c321b191b0e0d8e06cd036b80de206f8038401b501bdc1dc91db50b56463ba3ff95fe085b102d901798179c073803b282d6816bc0c7b063f01f05600607e142c482c3c0f9c8fa7455d8301d0d64acfc466383318897414391ffc865e0da884c650d648d6646b3a331c0cca0cce066301ad81ad60ce7035c844b80c6893110c6b0ffe57f5a39dc3cb48abb1cbd0b56463babee116cc0c0f0304018240ed00f8657e683f190b120b0f07cfa1f5510b6040055788bf48102e8469053b815d91a8ead810d4908bf052f82b59383292a10d4304004477214391ffc865e0d6d2493c1ade8d764953a331c0cd20cc60675833a8228208eb511481f550b0a29e91f3f050e47ff2ba285de60f5b03ae03cf81efe07c207c383ba81d7407ae03e22197824b42f9e07bdabe840f7c8ffe455d060dd389416141efcacf61ffd2f6b42c28165810dc04014477a10d0082a8d86436221b191b0e06c506c7036681b5c06f1037c01c201c3e06e6071301b501b7e0dee02d42bdfc3b92048544bf012615cfc100511de8ffe42fd023f8111c0454442b010550d8886c6559c21b141b1c0a670707037b830e40a970ee4981183df2216d7b3c100530ce23be5ebe0f7e4a86045044e5093ff0675251e8da1cbc9c5ea2172646c321b191b0e0d8e037881be00e100e37036a037b80e32a652080288ef4222820fc083c2f2d17a3016a10b400b3f17a20485838424a10384c28790c78af3746c381bd81c5e0a97032422a9d140c0df6448da1b2036cc28790c788dae037c0ac0512368def450301b200e3419221b4c86d546c381b200df00def223908ef45a3016600b322f21444f24b7978f05c993576bc06080288ef450f218f11ffc8445041f811511b348d9b46c381b141b4c06da037b038bc0df20485454b819210aa8850c0328817b0093494ab05778301917ce5e5a2e4c8d8643632361c1b1c0d9a06d701bc40df006d406f7077243c44333c0b8252565dc22eeb57768bba51dce0f3a5da7075007572ed3878383d69769c14391ffc865e1756a44b924ae2eaa42af1ac3828723ff90ecc0f6e03f1219785daa2ea414068a8280fa885851f3d112e53b62eaa828723ff95d7e885e02188bb285d46040056f488178200210281dae9b89176101d810b0a29971d7d0ffe455d8a088d7e410015d74840a076ba6e25413414391ffcaea3175683de80ed80fc707db8babd0b0a2eae1f5d2ea00fa329851ffd050e47ff219794134331924ae0cc708c0235bc23e618d60a98adbe0f78865e055da66a95710ba7056de2a0a1f2f054c15052b648200223b916ac840a022b022b81dae9b890dc1a19c919d497dc0663819a40d520d76224d0400447723ff90b120b0f1738a102808ac08ae03ae2216c15766e1e117e1c185ce70400434aa1a59198e0665066301a885ce6205e0b82301a117e0a5f0ad5040045ab23ff95cb08526052701ec11eb687b25732a45055cc833ae10b6b98a198e069524bb08ee4547a1a551a5e8cc70667833ac0ce898ba08bc05920ad5085b5bb3050e463ba3ff9146c89fb25a705d112cf082e0417811d1119e047e42c893578200223b90a1c8ffe569ba9abc0d648d6646b3a331c0cca0cce0675819e81a8e06b6069b81a881ad60ce7171405101105c082f020c811d1119e047e42c886ca10aa28ad744fd813f017b61856080088ee428723ff9108e08460212811d108bc047e459d8125515dc8ab6428402fa8313411a9709c14390a34114149c6ad378200223b95c021371169ba1ac91ace8cc70667033ac19ce0474445f8117808c01440423f21090d0cc100111dc8d77435e235e91af68cc70332833380cd20672068b8343819de0474445f8117808c01440423f2269c084851e20abc9286225c8cc64333219a1198e0cce033481ac81af406ac5bbb045c025609be825aaddb87ff22aed382428790a14275a080288ef431e23ff95b6a2dae458d02c6c163c0ec6077b01ed01efe8f9a43e9216a155c42af116c58b6440e10870949d5a361c0d8a055e06c301be41f1cada74211029dc082a8a8f4222814b0553c28790eb00772079d8496813d6174447430ffe56d2a1f090fa88f9e56c58b644c29c100156fe205e5a6c125a16cd2b66d5b3a076103bc83d996bb4b64c2004237824d41eb96cc41ec41d7eb5f60800ad7d475d23afd0ec2aaf116c20817834aa34bd198e0ccf0675819d139341439280070e20b7c84b83897095a061b09be8362871587ff22aec3366abda198e06650339019d93934b5d91dd48eef56bc2ab896b84abac56de1f165ae6aae216b787be96b6ab5bd55d6854c56770ffe54c287cc820021ef91efcacfc15788205d08442d3707bdab5185a5a08ef450f25c9910dc0d86436221b191b0e06c506c7036681b5c06f1037c01c200da20db60373038980da80dbf0ee48115112fc088e15cf812150a18b27e11de889e0b932114010dc0d8643632361c1b1c0d9a037881be00da80dee081c2cac967e8ffe87ff21058572e2cf503df23df91ef6aae2167e2cfd8b940dee850f227ac38d49028438721b280d925c9a0a34137146bba35e9198e0cce0339033fc0ccc9846143c8a460803a8ef822a433ac19ce068008a0a6118200231dd1ffc8aba0c55073c54d8a2713031aa35991ace91410332833381a6e0d4e0673811d91174041a020e01545192c9036157473c60d648d6746638333819d60ce74e4d0aba35fd08ef450f218f1592e86621674a2c6816360736076303bd80f68b01e080288ef450f2b33d08220412043f021fc120e0e76073d8397d59b609a608a90a1e46cd21b391b3c8d8706c701b200e180e2f038b0385813d64fd6143c843a079f01f081f0e0eea075d01eb824b42af342c4827ac2e4c8d86436221b191b0e06c506c7036681b5c06f1037c01c200dcc0e26036a036fc1bdc2ca502d42772412fc2cac42282b9f85aba1151113c2b38454b829b90b94155611de8a1e42cc01664090a9b0534e11dc9044f025f8093484c9425a88de861b856e844710d3964a0b1ed08741eba080288ef428723ff910fc04410483812101cec0e7b072fa39f90cbc2bf50733216580b100a660553a1be10df28d870362838bc0e1242f6143cac29432e028ec148c0cbf03308b1b51d8c0ef607bfa3edd57ea2c054e63063c563201f110fc40f5a03b603c1c1f8e1cc80c912bf5163089ce962bc2d5d0c788b7702f482f581d9e07c247cf2602d58081be20802863c562083e1c1dd40eba0324238bd0e308719438d2361c0d8a0d8e0364036680dcc06c6037001055089c042c56db2c3a4200a23bd08b208b7076b0afc875fc2d5d0c78ac2f0803a2de8182c060c03e8216204daaac041bff040145aba3ff90bf407184c229cc8828723ff9581a2c23432f0afd5610c1f881eb4b00a16ae863c560a0b0090bd20bd603e123e793016859602c401be520e016aa0eb00772079f21e890b2c0588160285aa8477a18f116340b1b076303bd81efe85a843842361c1b0c9902080288ef428723ff957da8459045b83b581d74876c432f0afc81d7e88bf09538af655f0416580b100a66056f249f885fc14391ffcabd315f3a197855c41f4657ca043a0f7d08bf09538af6457c0043a0f890b56431aa1840183c0b6a4c02929f85b521aa51aac8cc70667019c819dc4a7616ae863c42b28165857908c16030603e1d0b1005aa48a826d5850f213404e542bc342c427278477a18f11ffc85fa15cc05c991b0c86c443632361c0d8a0d8e06cd036b80de206f803840387c0dcc0e0e071301b501b7e0dee0ee4816a1152e097e15cfa126008a005a2559c21555190c0a670be508ef450f21151111c048542d0814311e7c5e60e35c10010a1cab7f428d04dc51aee8cc7033901a5408ec841c0a4f854995c40adbc570c3ffa1ffc854c055d8ada9387a99b302a421558155c817a56d491414675a33b919de8cc70667019a40d640d5606bdab71838b26d78db0040a0e354527c311670f61ffc855e4bed04544264a223c4bf410011ffc8abb0dc0066cc2f2215261ffcab6055812ac3c2874143956820fae558d023bd143c8ffe443705c991b0c86c443632361c0d8a0d8e037881be00e100e3706db01b501bdc071914ca2166436e804854286022780934846556730ae60b93236194d9a8d870382058c95888ac6d597cac70475c23bd1b0c86c646c3836380df006d406f70ac04242cac7908bc0400447723ff915761b800cd9823ad0a90aaf6029c841d9102e99e042488155906bc3ff908ec8abb3701050e449b024dc228290764675a331c0d2aabda0fac8b0f310d050e5581a24dc22828ceb46772331c199c0672034a81a840d4c0666069faaff87ff22aec9dfc1664152e4d2e18ee8fff045f8297c11d493d9056313d0833901a54ff3c3ff91576053a0a9126cd2e4d0abb0c050cc643332331c199c067206772726828723ff955c6855e11d5292850a34051836a307c8546704004477214390a34137146bba35e91af68cc70667019a40ce406660677811d953d223ae11de863c458797bd9565236991b0e06e104ff04c08477a2879554e8d8e06f30aae91b348d9b46c381b140dca06e20260228dc0a021359099308ef450f21151113c04854280813010dc286e246e3a1b911b0e06c5036401b280dec0709036c837dcee4c23bd143c86ce06e3011510980889e4c2908ef450f218f116340b1b077b03edd2e4c866206c3242302d4423bd0c788c5e02c20a6210aca2a7b458d02c780ef40ef607b381f600fb4172653b6036191f1c8d87078ba1bc40df0088f02aaa2a9d17be29ba16ae863c553a22ddc0bd205ea05eba36a8c558a9c0549e8eff4fe70400447722d5918ee852605270293c0e58075903db01ee4151e86954697a331c199e0ceb069d035dc0ce806ba08a0811d911d68635431a21178183c047e432121244124c0652156f0400551f239dc0ed01ada46b7a35d9254e8cc70334822fc08bc0cc60675833a82058a9f4102f0b56463ba3ff954242a3345e701ce00eca07c842af070f51d5423bd143c863c53b601dd81f2c172646c321b191b1e878946c3836380d901858037081ba80ddc06d4038c81ba409e809560803814910a18050a050d0121509a80648486f06ae04ddc1530541017264363236380e3228300803a9d982002a8084774100516ae894702528391c0ea0a79e53e6063546b7a35d9254e8cc70334822fc08bc0cc60675833a8102e847e48a0937b8200223b9183c06100c028460124ae129f489e8491d117e045e24110a1e476da223c511a84f404ff0306c0980863546e324a9d1b1c045c06eb937585ab231dd0c788ffe46c321b194d9a8d8706c701bc40df007040384038dc0da80dee038c8163153288b1f02cc019210ca229b342f302f380e700765055d870f40c0486b246b3a331c199c0cc606758339d150c14391ffca997428c0289c534206354975a35bd1aec86000663819a43cb40cc60675833a82f8e8a8618ee8ffe460f018400c848d774663819c80d2a0abb3fcf0ffe541102aed389423bd143c863c42d421680167e0a970242a192126968a0608950a6e828729fe013cca60a157605380cd9854885ab2a59116cc0b670607039dc0ed0078103ed01f801f3e9ada4b93235bd1aec92a743632331c0cd20d8e0663033ac19d4071908a0823ad200e22290db8216143eac100111dc88ef45ab231dd0c78a7f31495a1498149c0a4f039601d641dce0f6707b701ee8100e0b5b03d822a3d2e4c8695434b234bd1b0c86c6466381994199e0d8706c7033ac0ce00d3706b5819d00d740708036a01c6422820476431aa401c08c28c2e42430243c091206490325012150c90855002d08543c7af42d5d0c78a91a147da2ddc0bca05e905eb03e792e4ca76c06c321f251b0e0596037c043802aac23bd143c863c458d02c6c0e6a0762077b012001f349726427a036190d888d87036281c200da20dda05a7216a10b0a0a3b03e9211b85018a3fe445223ae0c68949e061d84d983cb42d5918ee8ffe5469a1798179c0bcf03bf03efc16b40c7b03e725c991b0c86c646c3836380e100719080386dc10b0a0fa7546d01f210abc060246b32359d0cca0cce06b581ae493e43ff90b2c05a842ce02aec0a701bb70c050ffe53b60a081519c279951750400447721158115c075003b483af9370697264339233a94d9a8cc70334816141aec0760431aa18d1187c615a0a1ca826428c0a0c050e40635431a2306c5100288d0b93236190d8c8d8f5366a361c1b1c06c806cd036b80de206f806ff81c200da80dee06ff0a2390b2c283e42c2830f80c4005640bdca331c0ce406950475a11d90ae8045c0547a14b02b8c77243c541005143c8b5744a381294094c0edb427a0697513fc088f06eba8d8c26041005143c8b57451d828fc0a421007497101c651b1c06c60b932129834ba3b6e143c8d6f46bb24a9d198e0669022e0331819d60cea0475a88a450b88a3b051f81484200e92e2038ca36380d8c13752e4d08ef450f2a1281dde078a4b93213d013fc0d86436325d191b0e0d8e0286036b80da807190d5284858200a287916aea83e0b93212980ef28edb427a08f7d0b0a270d1baf0d86436329b351b0e0d8e02c2836681b5c06f1037c01c200da80dee0ee48f16850f22d5d0c788b7a060b030681e3c9726427a04cc8d2ec3ff950440634455d9d7d87ff22aecc55428790f8a8ebb03bb03e580e601726427a036190d8c8d8706c701bb80e3210070db8216140f8ca7ff1401a35bd1aec92a74663819a4198c0ceb0675088a491dc18d50c68862008f991808287228790a3018580a3f014910a143c9e0a1c84f113b409fb84f9c84a003bd03bec0f0023b44bf50400447722d590a4c0a4e039601d641dce0f6707b701ee80f608a8f4b9321a551a5e86c646638333c1b1c0ceb033a01c64228208eb423b2401c11761b70423f21614119e1eca16ac8c7747ff29e850bca05e605e701ce00eca077e03ec03efc16b40b5e063d831f84e761726431aa18d11b0c86c646c3836381b340dae037881be00e1006d406f701c64200e27a203e4215780c049c3d0359235991ace8cc70332833393a14772478d414391ffca76c13b1214604ef0a79813c422aecf2d41d400ec4076603b483af92f8e97264339233a94d9a8cc70334816140d520d760c148760863ba9cec4dfc06354bc20307c0c8497f046bd235ed198e0cce0334819c80ccc0cef46ad07c5475d81dd81f2c073007c701f244e7617264d8201f190b0a5e4e1ffc854c02af07969250c2d5916cc0b67073b81da04e766b6a08008b5653aba12800942077a077d81e002e4c977f522306c685ab231dd4e7c85b2039c01d9416b40b5e063d831f826329b510359235991acea73b066381994199c0635431a233180d6c0d6b0673931187ff22aec36366aa24e72143a08743cfa1ade8d764a8f2331c0cd209360663033a8c08423bd0c788b1a058d83e691efe8588169d043a1dd5097e099327261efd26cd4c811141368b08ef431e21b500e141037458d02c6c2d342d5918ee8ffe46b7a1ae5198e0cce0354835dc1ace1f820c0b23d01ffd0635460f01840d3c41aa41aee622e1b1c9c2e09a869760e3210074d790d8706c326c6850f226590a38266a311666ae1b1c06c64d8d0deb05e3854a855f26ce8354a35590d588cc70667019a40ce40cee0334235682688edb85aba18f10c340618270508ef436a01c2836c416aa0c788c76431d2186099bc23bd0c788b3f02d001921090a861830110d86436321b2534908d8706c701b280e28071903871c8582cb07154fc7c165814cc15ba143c863c4330032f832444bec803c9b190d8c92c946c701b500e321b74217f041e08c9261a08030ceb4b41a331cb0dc23b9122c090f0ad526b01ebd062c27db0c5727db06d4038501c64395842fe10b611414675a331c0d2a043a07ada99702a349a983a3431dd1ffc8d3a469da331c0cca06b2035e262c858f8b4f828723ff94caa0f5b5340a197826e287bc46bba1af11af68cc70332819a40d2a0d36069d833bc4d188b064cb308ef47ff81670167c8b4f4247130b847723ff90a8a8bfa05ff02a7915368916023f22abd124e156611dc8c77532e099a80f78885b1116015190f608695434b2331c0cca0ceb069d035dc1a6e06a2130e899980c84847e42cf1ad6828723ff913cc05dc3637045e02c8856a823f2233c16762bae18ee8d3a06bb8190916746b5a0b080b0603de288b03d8418f10e1407192963050e453f01580399207bc44f30992d15fc0582132087b29322298a40f60982b0db8236380d8c99024c7e07b2458705e4c369210064c4a8d7746bda331c0cd20672068f834d819de085b0477211d911d688cf0bf2811f9121e153a08ec936811d706054d02060685930c9a82c8030784c3a93260ad30c774321230f816741ad6457521a79199c1a961ffc85ee02c80a9b821b010e020ac331c6af43638e38c255813fc96620a021216382a43ba21182d3e367e097752ff84bc82b01b4b86c321b190d928d8706c701b280e280719038706d1034548c764e3f072091504100111d684764427820dc40bc100116ac84a10bbf8f0682002143916ac8fff12d6a14940a4c0a4e05278396c0eb20eb6077383cdc1e740f6707b523db80f7408070203015250d2a86964697a331c0cca0ccf0338833ac1a740d77066d834dc1a9c0674035d04dc44b608518028b01d192e1a08ee52e1a8fd811d69406023f21244124c156211dc8c7743de218d10c6a88eb423b296d00c848c3e061f8235d08f008861206854e863ba3ff90bdc0c9615370c7747ff294ec9854100116ac8fff129621280094204a204a301c901d3e0751076f81dc01dcc077a077ba3bec0f0005b00a7b896103a0c2879096a050a029221bb91bbe8d8706c701c301b7640e6223219ca1b4c86d4436b2361c1b1c06ca038a0386c1c6c7e3e0a1c8a1e47ff224fc4af489db0290861ec1e0c865e2eff050e47ff2957d0cb80cba032f02898145e13714783235dd0d788cc7033281a541a2e0d6e02a4a152114b40eee42c4814e00ef086250d00013903b7414394aac0f064b9321b191b1c09e6038c8401cbbfc28790cc40c7747ff25c991b0c86c951158361c0d940eee436e01ba80e1c0a5a0814015250d2a8d2f46638333c19d60d77033a045044a7412b74d02198b8287228790a2c0eda423b2117008bc175004ab08f7d13fc076e44bda13a0ba34287918ee863c47ff23ffc49420fba03ef039bc1d8e076403be01e900f4a0f6b07d783a5d49f88bdb052d815250d2a8d2e4663833381aee0d6709b8891e50c04a3db04cd83ef90f18a4bb04f5817d80c8486490b93236190d8c8d8706c701bb80e320648465f14d287ff893d8497e0fbe450f227ad278c14391ffc8cba065d8146525741439143c8b56463ba18f11ffc8fff0fd721a551a5c8d2f4fc6a331c199c0ccf028c01458198c0ceb0354835dc1ace067405b522fa80c0485ee0321219442e4c8d86436321b251b0e0d8e036508ea8475e8476511481c500e32070e07cda3e990c909028030c016180cc031da0a1c8ffe432f08f6cfd7423bd143c893b024e012152e501b52155c055641ab0cae42ce1c0785ab214e430aa73c608008b56463ba19093f500d7746bd2331c199c069506ab0152543ba152211dc8c7751fa213d81cac0756075781dc40f380f4707a701ea808f408f7031f031fc0a1c8a1e47ff21d11127e09a612228216c48e607ac432f247885ab23ff90d2a8d2e4697a331c199c0ccf03548359c0d740b6a49008605852d92ba85ab23ff93f5c86954c198d2e82872287916ac8ffe4331027ac2e4c8d864364a88ac1b0e06ca03d0a1b700e1c0a5a0814015250d2a8d2e4663833380d520d67122ba28bc0c0a92ba28c9050e45ab23ff9489c0b6a45f5018150a3413bf48130b5745bf016f912dc097b44ab07858a498dd6854d0c0789bc90078287214600a32051603c2a216c143c84f402002287948160549434aa1a591a5e8cc703328333c198c0670069b835381ad60674035d023ad08eca41803d62198847ec172643d0a1b110d8c93bf036283638102e8e0e1204a11a416fc0f464587a14a820023ff90c6aa40d120722f6c0c22061002a8a1068230c49c5204c3ffc159e165214b6052e020022d591ffe1fae434aa34bd198e0ccf0663034e81a9e06a9033a0205d16d488eb423481098167c6c86143c86624459040044772143916aca3e1422b022b847c48518028b011d10ce4867446638333c0d520d2f042d9f12842d9b87842da3ca8753a695850f433ac1aee0d7f450f050e4fc6a14590e1410604dbc2d591ffc853905b522f6c439085560c050bdb35fb0ffe42fd01325132e896e0bf3050e450f2876113360518028c81458441223b3433108ef547603d6a25f6366a475623b103f103f1c1cfc0fb707bd03c1c1d3c9747200f0a1e427a239491d5876c90e11fae8475a50900ce891273eb521c243830a5a02a4a1a551a5e8cc706678331819d60674454308ef450f218f109f204fa0a4908ef431e22c6816360736077b01ed046f63a5a11de863c4fd721a551a5c8d2f50e10331c199c0ccf0663033ac1aee0d67033a08ddd16340b1b039b03b181dec07b4074b23edd46f20b4f4ba1870882c488a847cd42d5d0c78a36211a922dd816ee05e902f502f5c191c0e76076783a691e369728050f23718380c85010223098686c70dc685aba18f1182c0c17060d03f1d1e3ca354031ca1c550d8a0dd634bb08eb5192047682c488a843e8423bd143c863c51a3a13e409f40e5703ac01dc81e7617450e8b0a1e519c239391cfc88eb423b28a8408b82229073321cd1186e095604ff04c011654889546240f7a078383c7d0ed88cc6096a6e82454207d14477a287911d68476422e08c8013fc17464b932143022261b1a080088ee445d822f8904423b9143c8486028082cbc088c047e448da23381b5e8f364362814281bbc1492080288ef450f22d5d45b6841404a3812980ea4081b040f02dbc0b720edb516e88b7111d68476423281170445207795165236381bae0de606f501c041c0e0536029f08b9045cc22ee0242a14044dd418f11b4e86d6436281b280e3c0e36115d06488597018602b9428790a18089e02d00126915f6862a375d058911508eef8200a8acd104e0ea7516a2162445423afe11d684765150888a41d7e87615165236381c36102838e30a1e463ba18f11ffc8719071d038f845740648432481408165c06180321219410bec70d218ee8ffe4328876150c848be702f706029150a276850f25c991b0c86c443632361c0d8a0d8e037701c501c6e0e0e038c885290a489aa00d5e9a54910608eb8477a28790da80dbf06e70377c0e0c0e0f03850389c451ca2920242a1430c4c423bd143c88fe02809b06850f218f1380e8b4f46430286838c22cde11dc88ef463ba18f11ffc8af7457d21680167e0c3b0242a1921090c0649023f219090bec69aa080288ef45aba89150a52052a052b83c3d0f6285890475a11d908ca045c111483d9944ae1b7046c701c041c0e071602b822b7915ee8afa431b02cbc0b40133b497e84859127a36380e020e07056f22d1c57bc18a8167e2bda18ee863c47ff21c641c740e3e10eb0180917ce05f641ad08eb423b288a443b40b57511601e290f98972646c321b110d8c86c946c381b141b1c06ca038a038380e32214a438702dac0bc41c8534911726436324de50df4100111dc846923ed11f4102f0ffe42fd01d001d1c0742074f223ad4418074942c48885d1b1c0dfa02b09b70870d81c582050063a463b271c40c34061803a524e1808d43a1e080088ee50f184768200223b9143c893f0523814800e800e9a03a701d141d2c0720074701d08206e8da6436a21b591b0e0d8e036501c501c360e3610f0a1a551a5ea1c206638333c1d3c8cc60675819d03f1e08eb423b21d2508bc13bf2411054950e08296841b03a7a0a5c0b6a429e081782c482c3c3e6466ccfd7429682a4c287918ee863c47ff217b00bdc0642432885c51380e8648451b82d1c0c30194211dc8ffe45ed8405d21228916110d1f6c16ad05494fad2296d060c36190d928d87036501c500e1c7e3e1cfe86d60e28070e3bcd07400b86814391ffc85fa10c1a15300ac286fc46fd2361c1b1c070c071781c5843340e9e432f0827d0d2a8d2e4697a66cd198e0cce066781458fe1c7e3c0e928a5a10532143918ee8ffe434aa1a591a5c99b3466381994199c051906bb87ef91a6e0d6705ed8405d0c048590300d0400447721439143ca13a434aa34b91a5e99b3466383338199e0518028c81458198c0ceb069d0353c3f7c8d67033a01ae81d0c9f510dc903a79225c04764475a117042aa853a040ba22e8277e047e43a4a7b29119c095604ff030dc0c920e874bab09bf8200223b918ee8fff02ac215650ca80926023f22cf911744eb6143c8b5746c321b251b0e06ca038a01c38205005be431d218a418ae17144e03a1430d7d41439422a851605178835c3154212f074f2216c0a90853933dd0400428722879225c09de02a4a152137000e87429d014e0102e874a420e0297c161e0c5a0dc1a1d25096a050a0232830dc13b486394dcc06ec828722d59420c851909b8a835c0d788d7a4332833381a760d560fa882da910b67f260a1ca05e428c0289c41c48cc6433328279198e0cce066f819c80d4c06b2035f035e907a41838300c180a10b683c211de863c42cb1c78847722d5918ee8ffe42a4a11d914bc053002e102e1c0c0485f6032124960957c1001225c203b02a4a15213f7c927906638205d0ce45e463f1e1d2640be827a3b0a68ee0a1c8b56455f88309145e051909b8a35dd0d788d7a466381994199c0695069d835583ea20b6a4db3a03f905a206f85ab233190ccc86684663833380cd206b206b7835e80d5806344fb00b6a8200223b941488402023c83aed414a8cc70fdf2296c414c869643328336c4434216c2a4c3368443482743f7c8cc7034a881b510b67eba3fda2d5a080088ee463ba3ff940e4207545ed8296c41048695434b234b9198e06650667035dc19b60d3706ad0359c15368602448b017d8110c8642441b19838200223b93f5c85454417014e8102e8cc64663833681a6c0886448b0a9b83af080e83366817a0a1c85160cd9a03f8fe303aec0ebc203a0cd98817913b6050e450f25c991b0c89de06c383c9d30b006ee26d7203d1ffd08ee45ab231dd1ffca03f0fdf2331c0ce40d1f069301ac80c0c860545f5017d816d48d564356233380cd20cee06bd019a0228206424897011d911d6864c0bef8455823f43ff940769ab545ed19bd88971fc98287228790a3005161019a27ac3fea3e5e08008b57463ba3ff93fea0f97442d85c991b0c86c443632363d0d928d870362836380d9006ca036e01c501c0c071906ff01c383f1e102803e2a2b1c277e1fff4663833181a740d770fdf2205d16fc1fc9452f014e80b7c869642aca25b80cca05fc02fb025ed1ab4064244a7030982e3419c80d2a08eb42a424ed408ca142c053781f1930dc3c9e16ac9fe30fdf2331c0ce406950ff3a44b90cc886684332819a41a7606ac3f770400423b215250838551e16ac8c7747ff216b03fa48cc7034a81ac81ade0635430701704170e060242a4a17d82f7444ba198c112e0fe4a34b91a5e8cce06678359c0d746e4a080085494ccc85488fdd07e6d08aa7eca1a741fbe46b381ae83ea26e4a16ac8d3a035487d445b541439143c89db0fd927e6913d60a273ea71cc33f4b050e4fbfa14600a2c7d3e08008b5642a4a152114b6052e3ea10ffe4cdea17b8fd142d5939701c9116d50c7747ff21999358699ab4667017d0cf7c7dc816ac8ffe4e78a1ac91acc8cc70332834e80d520d370fa89c3f82c4840a0e4242d5918ee8ffe434aa34b933168cc7066701aa41aee0d67030322f6c0bdc62b616ac9cf14fa101ac91ace8cc70667034e80d520d2e0fa88152514b62daa0a1c85180513814583e1e1f533e9f06954697234bd198e0cce066781aa41aee0d67035d018d13ea48b56463ba3ff90b9c061e0cf886028200244b80a928548452d814b824f2205e3b743b5e37242daa39e63ffa0a747c4e1ffc9f420f8d27cc50d2a8d2e4663833383d948d6702f70798517d4180a16ac8ffe4897233190cc886684663819940cd20695069d81ab03da08a5b02a002da917d41566080088ee47ff27c690d2a86964697a331c0cca0ccf0663033ac1a740d37033a011f908ec88ba02448205d153e853a02fe0559820022d590a928548452d814b824f205392029054942a42296ccd4423b911de8a1e431e27af111ec048e0f6c87bc510b617264453036190d8c8d8706c7036b80ddc06d4038c812150a020524450d06a800c90891b43248117026107b2a11de878a42c48216c2e4c936506c321b190d928f1646c3836380d940708038a01b500e32070e0242a40a0165e14df063b21860d2a429683da08695434b2331c0cca1eca469b816402a7415253d9a9ec3225d054942a2a14e4f61431dd1ffc8d3a06bb819090b3c05f60ab5100f198d0b5647ff244b90a8006684d608a9e8200223b910b61726421a0229808a40d86436221b191b1e86c943f221f951b0e06c506c701b200d940fd6438a036d80de806d406f701c641bfc070e07eba2a5c205007ec47e7a1fa91fb487fe07eda3fec0fdc8ffa07ef23f7d0fe087f247f523fb93cf207e9463b218e91fee1c820e3f01fe80ff20564053d879951fde07e8434aa3fac08b00cc707f3034f835363f3a11dc88ef450f216900b120b0f0f32a1a551a5e8cc70667833ac0ce817c7023f21218090a850c024d21194475c15210a928538052d07cc85ab21a550d2c8cc7033281aa41a6e6bb6080088ee4287228791ffe080f0204021dc0878087a021f023ec0e420e470395039680e6a0e6e439c81cf03afc899b028c8289c0a2c0726471fa24fc10b6043a0b93221b808680e5e46c321b110d8c86c946c381b141b1c06ca06cd036b80de206f8038401c500de806d406f701c640e1c10070ef2a2afc114c0452054b81cc10fc887e547e7a3f591fae87ec47ed23f6d0fdc8fde47efa77b43b74073e44f5840a00fd487fe07fd83fe80ff80ff603fc01fd83bf48589058781cc90a6a0e67453d829680fcc853803f8a1fd07e741fa518ec863a47fb871f80ff40732429a83fbc14b407e647f583f9c3f8c287915fc058402c081cf91cce89eb08141c868ee481cc13bbe8afe058306dc0399428791ffc9dba039f227ac2050143442c482c3c0e648e67452d014e00a928695434b2331c0cca0d3a069b815650bf82a7a11de8a1e444781151113c0a970242a14040b32091b42d521555154e8bdf056d0a6e85ab231dd1ffc9d9c42fe02f6c0bdc1da04663835bc0c689da605b521aa91aac86650667034ec1af41b070ab50c77429c818780ab2864248c20d3b85ab234e80d5219a80ab30b5647ff2760517d405f60ec427639198e06a90bdc82da90c6a9091495a06b8863ba34d81ade1091031aa3258c02c4bad153e900f2f730a1e459f828680c5432de1ffc9c4a0c050b2e33691cf83af51b763ac70cce06b39cf1842d874d83aa81d09450f275c10b08073e43310758471fc14391c7e97264363236380e3210070c55075840e7c89e60dbb018d134229a333a0f0a1e44f583ff92e4c86c9436501c3820501434455f873550e608bdb39e1050e450f22d591ffc865c032f04dc50e7c8d77435e235e913d60cc70332833381a6c0d3b06ab038fd2e4c843a0364a39790d94070e0814050d1157e1cf50e1f8730828723ff915fc1d23432f04dc50e7c8d7746bd216280b120b0f0663833381cbc87324733a1a541aac4eae3a269d1f039f26dd8e84c31dd1ffc858a02c482c3c1cbc8732452f04add338c0bda0de306428e88873f039f4143913cc1a784d08a586d198e0d770e8383979087438fe16ac8ffe4e7f8662c0c0a854846b3a174099ac2d5933a40b9e26150b5647ff21628161e739e143c893f1c7f046a11d70ffe495ea2fa80a721566363c3ffa157e12bd43982424514b60d364d562331c1aee4dc61cbc8e674e6f0181529460b6a4354a331c0d2a448a16ac86b246b3a331c199c06a9069702da914ec152216ac8ffe455f84af50e609ccb42f7018190d649a0638951a7b0e251c6282c51b4b8200a1c651b1c086f021a927d85ab23ff939780606495ba359d0b8a4c4e16ac85c205c3052582a4c2d5939688b9e05cf90db85ab23ff90c0a998b06b3a1521199c05d222291b740b53054842a4a11d911d6841c0214081786c71b7084f50a1e84772143916ac8c7747ff22da90be80b9f04bba33fd0d008cc70667035dc0d22064244f7027bc51b410010d5286ac4663819a419fe06950334025dd0a909a4d27f7063a4e410c76831d271f863b42d5d0c78862a062b9b2f85aba18f10c34061802df218a432442d3d0b400b3f0242a192129be0618222b0b57470d81c580c748c76462b90298bc997268a1a1726847723ff921060605423f21ac90898435e35e63ffa0a0214921d1c85600f5d0a1e4e2a0716829241194dc1c23bd143c863c450302468982c42342d5418f10ddc86f046c381b281c5e0e170324216682d5418b027642d591ffc86b246b32331c0cca0d3a0354834dc0ab2853905b522f6c848c14391ffc851808a0a4e34302c1ab1279486690334112e82f606028657270c124e435fe080088ee465721b010d8286c24332833380cd20664033b01a180d180cf7023f22338092a89ce447326e89109c09a7445f0817856b211d92a001a8a119c23ae29ea18f209ac269e11de8a1e47ff217e80da80dce0713812150bf2050c099506180597056e8df78a1e8477a28790da80dce0242a1430113c265e0b3c1a6a446703118092a8897372f08ee4287213f008fc859e0d352233837848c4637d9061918ed1b9f42861714836406de8200214391ffc91410467028d9092a8897040ba6e5d095008be04d70239908620419053d01719155e8bdb152d09774c43a100112ee931436a50ffe4675a6ed9198e0bdb29ed063c46d321b591b0e06ca038a038d835cc18e608009bbe11dd1033090b138f1d0d0b56435482da9188c6b3210f4043e0733a3ff90bec0b3a0d7a055a880c8aaf85ab23ff919d68cee4663833380d640d56311d0a1e431e21b691b6c8d87036281bb80e1007180292243845a7c3168d06414390a0c13960a1413aa11de863c436a01c280e32048549968b4f86c38714867d8345812cc271e09ca97b433ff0b56463ba3ff90c68863542e085ee50ca4180a3710287a3708143a09a23a9a0a1c9b834dc0228bcdb3c143911ce8a2e11d50ffe43392339d0ce88cc706670333c0d520d6706979ab1828722798db9423bd36aa18f225261998256f08ef431e21b500e140719085fa16a5165c0b2f36a7050e428d04dc51aee92722f8f05a942cc93018477a18f10e188e1b46c3836380e1006d4038c842fd0b52859902cc04300242c257840bc31dd0c82073803b284c65271a450608029448021a821bc20ac331c0ce41361279b13f016af0b56431a218d50c404cba0800842e0218081787ff26ad50bdc66f6080086ac49ffa19a4085c0430282f0b57431e218b018ac05be46178648847721e780eb80e5e08fd111a341d08ee435923599198e06650675819e499b43ff917d40539156d06064302a17b8d3dc100116ac8c7747ff21498149c0f3703db03d6d0a8a998b434aa34b91a5e8cc706670333c1aee0d67035d14e9865306428d7d052484ff0788863ba18d50c689829460f830f895546840d09417b8d3c4684031a417b864d4690431e414303130052445a7a68e831e4547c69d469ec302c31dd1ffc864246bba67e4c50442445b5423bd143c863c448d02818266e2d3e0c321922172c05c818ed0c774d3f0ffe8895018702b9430e826f43ff917d40539155f050a143d0b56463ba303c0c10319a08008b56463ba3ff9149c0a4f079b81ed80f721806155f0b56463ba34581aee0d7f04e721909173e32ba0a6c15ca16ac94521ffd066905ed93c286c326984362430bc20f619422118361a0c90861909bd0c9b130f0cfe034618a1863ba3ff90ccc998d335719be0c0d0a1e431e23c7d354e3a7a1ffc8606454f24ad06b346a74c96c2868088c4dda3540091b486f01d2108923a1a143c863c42cd10d4860f81844d3c414e056341719136e8d5b4667868a8477231dd1ffc9a7b0302a1ac9198e0ceb06bb835fc08fc9a6c0c850a1e463ba3ff91bbe070a0d2a21491169e864905038167034f606054d3404b0c359431dd31663ffa178c4c0e327c6846167e2d3e11de8a1e46ef81c280a488499169f0a1e431e2377c0e325c320a1c850802cf0cae8c48050e87ff21815195c936d0d6505a002be215b05a7c361c0d8a07080707137e850f2255813fc26ee13fc1e320c788c862721108c0b5309fe04ab09ba850f218f11bbe070a038c8149121962d3e0800843202a4a20e825e42efc31d42d5d1b0c86c946c381b280e28070e34130cb60b450c77431e22f9c0ca40cb708448642864f8b3785ab23ff934408c4e42e70547c35b42d591ffc8d7746bd2331c199c06b206ab052b0302c2d5d1b0c86c946c381b280e28070e09f8063a86238311816ac8c7747ff22da9342c86a94329151f8287223580a0a507a16ac8b6a4312a4af8355462a831a467dc63bc1880187c67c23406143a218216a616ae8e1b038b016f90c748b8f0c730cc70354946482fb19f184e7a1440273418902bb430dc84cc143913bc271e15342abe0a1c8510028917c7866381ac8c51467c118f467ce17cc0b2e0ca10b564c9a0ffe82f706428c7218ee86bd064287ff267810bec19e605ab24c290a90999831b505380cd3a143931b099c604ef98ee820022d591ffc998b0cd5818150a9285484359214e8198e08174354814c05b542d5918ee8ffe45cf017380be805484321234bd0c940ccf035d063287ff235dd1af48cc7066701a540d640d560c58060587ff233190ccc8cc7066701ac828c4181a1af406ac311705020ca1069546972662d198e0cce0354835dc1ace622e1ffc8cc64cc88666829c8b6a82002143916ac8ffe432f01819261492b743592331c198c06a9029c82da90a604d6a16ac8ffe45ed017080b8205494c64198b8663833380d640d7a33090cce06bd180687ff21a551a5c8cc70667035dc1ace13710c0b0c960b8d0400428722d5918ee8ffe432f064f10b5812570c9f231e82bfa161b466381a081a0e068e069d0353c32bc8b9e02e7018d10d7086b9435d21994199c0ccf06938359c1a5e060642a2a17b8083214ca08008b5647ff218151ace86b446670333c1a5c06b90349018d10ba0062002e8818840a8a8419040ba2118328888ee425f013180a128494156d08ee428723ffc146c8ab642480b3e87ff247fcc2a42d5918ee8ffe4c72063b918f4158b0c9882da9300a151f0d530b564949864b10b8218aa0c6b0400463ba3ff90c0c91da0359235991ace86b44a440331c0cca0cce0667819b819f60682068381a641a7406a9068d834dc1a9c0d2e035c81a4830380545431a210940ca40ca6061f8205d12ce082e0c7da63f80aa20a9602ad25f5411dc889a423c04fe847723ffc122e165211dc850e47ff828d9097c109d0c7801569152c85514487059484772247c44d42d5918ee86424b0da331c0d5217b905b5218d5223e408616ac8ffe46bba35e9198e0cce0359035bc1aac115c0c0d0b6a4890069585ab231dd319a0b6a4355235590cca0cce06b7035e80c5062fe16ac8ffe45ed01704258418ca18ee86954697a331c199e0d77035d019090ca418ca226018ca1ffc912e4663219990cd08cc70667019a40d640d7a0356188c85f5017d83140190a16ac854949d7854885b5217d03214279828743ff91ade86b94663833380d520d7706b3988c85f5060584b309ce85ab23ff91aee8d7a4663833380d640d5621e908ef45aba3ff90bf405a1024c05c5012fc553213be18d213fe287a16d485f40c0b060545ab231dd1ffc85f62943095f16d50b57431e23058182e18e630f83bae08008b564527061e87af461a4321414e0c3d427ac50f414391ffc8a5a0c37a151519760d2e4879186b831e232180b344d360a7061b2161e0c5a15f5186829970ffe4a65a17b830344e4c2a2c36181b4c40260800850e4897045040a8c8a5a029701588102e846902bb223ad13bc189a143c89fe0f1306202f7311210d6518050c0b0abb275708ee48a0811d911d6845e023f2233c2fbe87d507d3937182d5251e42d4c14004ddc1b14094804a502dc81b981c4c4d62143c863c450d032bc0cb004ca42d4a4230372c2d591ffc8d6f435ca331c199c06a906b3818190c0a8bdb28c9046a139d07b042c40f5b85ab260900c6a86344308911e85ab260647ff4605c7bf430fc119c0c67423a226bc272c2d591ffc978445db017645b545e600b101f32080088ee443d021ec4c7417c82aac1001254e88eb4a8f222f89b4c29980b2c2a9a0e1016aa143c8a062edf05f60c850b56463ba5fe80c848d7746bd2331c199c0d6f06ab052b031a42d5918ee8ffe42fa0194816d497e60c69066c035904564433c31dd0d520d772f4f0b5747ff217e80b7c85e443862361c70f4446c354c23b918ee8489023f227bc08e0521611dc850e448f121c85ab233a92298866902e7035d831a427f8ba3412f8a9142d5918ee8ffe43392339d19d48cc70667019a40d520d6706bb05e8431a4100111dc8456045704748339233a9198e06690bdca35d8bad416a50b5485a02837138e0c850b56463ba1aa41aee5e16187e5e3608008b5642e88271816d486a943552331c0cca0672033f02599084823ae2f08190a2f2010020c6a86344bcf019090ca4061e08ad8c0685ab231dd1ffc864a0307052b060341614161c1efa0c788e2f071d95028a4921680964c107023b422e80918882e08ed0b56463ba33b919de8cce0334835581af6112b16d50b56431aa18d10c22061e16d50400450f22d59094004a204a3039181d3e0ee6077d016b80b6017424243013d02eb25dba0b34194211dc8a1e463ba27fc0e8297464285055350edc8cc706b7818d1187e0642435e235ed0cca0669068b833bcba6c30fc31a428790c9209ff2e990a1e431e21ba925c48d87050b93788477233ac1a2c147808fd0a1e431e25cdc3a0c28680c9097280e330a1e429221bb9201c5c9a0a1c8a1e431e25c390a300eda43a0a5c342e60864904ff05c991b0c86c646c3836380ddc071921b90c774b92a331c1aee154d0321219442e288d8e03630424c200c28790ce40d6f031a230ec2e1e8651061f81db9096a050a0b8a236381bb609da42328216c475c28790c788ddf038c853f82924216cb6945c0d09e8287a0c908a1b0a4908ef437721bc11b0e06ca06d30385c9814100511de8a1e42620593110b616790b6925b5113ee16df031a230ec187e0c3e03b721de10a140b0e02c2814910ddc8d8706d301bb01bce0dfb038101215158e08da02d0027690afc842c025d053e8477223bd143c8d6f4953a331c09100ceb0aa6811f929a814922d2896c30e830c774321235dd0d788d7b4663819940cd2067206b78345c19de0635431a24504ae3c31dd1ffc96ba466381ac00d640d6f031a21948b55c143918ee8ffe4675845042d4e86b8435ca1994199c06b103488359c146c86550603210e80ee8855e17bd050e463ba18d50c688ca7061f028d90ef08691496c82c380b0a0cce03ba23bb919ce04764475a15a08d54143918ee8ffe4b41845042b0a8cc706bb819092b160a364348a1a49199c0ccf035c81ad0a92431dd1ffc8ceb4677a331c0cd206b206b7835ec23a01816143c8c77463d059402bfa161b4663833ac0d1c1141076d227f812ac1665031aa30782c608eee497121614a79c23b90a1c8a1e435ca35d9254e8cce0334811700d220cea051b223ad140e0492029224b880a1286ee44dd21380a0cc3ff90e828abb021d0774850f231dd2bf28c7a0b11043b91b1c0dd70b1b0590526f458ce1ffc961b43032331c1ace8ceb0667045040d72085b0b180635850f23ff90bdc0eda4775a27f8a954287918ee8ffe460d819280c0c8d67476d2333813fc09560673826fd08b811da0ab815fd042d8586d198e0ceb08a09619863ba53f47ff423b90a1c8c7747ff21a382c0a0635431a219280c0c8d67435a23338199e0ce70349023ad146c84e20249050987ff21ae5199c0d670303217b81dd68abf0e830c7747ff21930192e4a3e11dc88ef42872287918ee8ffe4adca27dc0a2815c242ae05761198e0ceb06bb855340c84852443772361c1b4c04854247011f90910085b023b24a9c19ce86344667019481ace181618ee8ffe433901ac81ade0605431aa18d10ca40642435e235ed0cca0669068b833bc10b608ee4968023ad08fc947825a315ba4663834681ade0635442d8551425a013fa10b6559e18ee8ffe4a5985691228287414675a33bd198e06690359035bc1af606344321219480c0a855c0a9503bad087453e211dc88ef42872287918ee957642ae0216c2b0a8cc70675835dc2a9a0642429221bb91b0e0da60242a123808fc958b051b21a4525b24d2618ee8ffe4653819540c68911f0c0b08ee4287231dd1ffc8672068f81ac81ade08eb451b218150c688492027101948a8cc23b90a1c8c77442d8559d198e0672068f835bc11d68a36431a2124809c40ca72a3308ee4477a287918ee8ceb06bb854f40c848eee4aa6814910ddc86f046c381b281b4c0e170242a16a5091c05a0023f21de108bc0c3e095386348a9b0a1e84cba1325175c17e60ca219220d2428da0ce4128d08ed14ce0a8703bb92a7a8cc70339035bc25d811da143c8c7746bb819090ca2153302922281c0a1414e40edd063c437721bc11b0e06ca07178385c0c908b2e0b5508ef450f24438090a850c0880949b831a21948302c31dd1a0e0d77296f12a80c0b08ee46b7a4a9d198e08bb2877050e463ba19091aee86bc4663819941a3e0d1e02848a3682cb05a8830901180a5fc31dd19d68cef4663819a41ade0d7b031aa18d1183c5406196e1922187c190a0cca339a29f2287a0a0419220d640d6f03032192831ac26983a0c15783ba44ee850f41ac830341c64265a42fe29b21de211de8a1e46c321b191b0e0d8e0377042fd123414920c0c8635431a219488984140476d431dd1a2c0d770272230fc321423bd143c863c448d0281826782d3e143c8a070285052bc3b74286829241bb9091c43c6143409fe0a49052442800648860f852ed297a18d618ee8ffe429c015150d2a8d2e4663833381aee0d670321217d8302c18d5136c86b8433286898287213c4183e09fa09b50642428723ff917dc41e2143c89fe1db5064845970b4f8a4f21888286c35be0b9c2daa18ee86b246b3a331c199c0d77035c8447432142fa87ff412a84dbc19092042519215763ffa0a1c89df0311063482d4a14911c2e86ca0de109fe143d10d9097906ba0c6b13b7143d06c51b7508ef431e21b1925928d8e059f81b500e3210bf499684858200210c8a20c269c272423b90a1c8c7747ff227b80f58865e146d046a0311023ad261a18d20cd235da20504cee0a1c88ce028289c78200a23bd16ae848546d321b511b0e0d8e06cf81ba80d8c041544a38129826ea89bb461b846485f50b6a8667035e89b8c1b280e1c40a20db88dbb436f2361c1b1c06c8071781c28217e8e2e286b0b5645cd8966824304858663219990cd08cc70667019a40d640d7a035604dc487a42d5d0d929434436501784177c070e0b7d085f102f0400440ba219d198c8cc70cd90ceb08fd0b56463ba18200c14139222321392267616a61b0c86c64964a361c1b1c0714038c84cec85fc10010a1c846804670205d20ec8cc6449b93fd866321999198e0cce0339033b891dc1a141a2c09a7138f0485459f932d826a2361c6e7c19a040bc287909a01d32080086aa46aba1ab10cca0ccf03348345c1a1e0668281313e10801081744d3811a04e3c100116ac852603d82152508bc4d7e126e06a949e52331c08bc4c1e0852205e0b020b060f990648425c031589f742d5d0b1405aa42d4a4ced177c05e10b7d0638461b05be8200a2d5d0c788947025201298137689d6430c937787ff22aec747c33182644205e08008b564257041c816d49314102f0400463ba3ffc08d20470040ba297c151e8ae702b522b59192c165611d684764467935d847721aa51aac8cc70667019c819dc4ef60cd206ac16d5112e480913a6845f8297c9b0411f9228208cf11d704d11db5135e11d7092715d704d10f110a77102f040042a4a152127568a5f053b901382e102e785b5411a440bc297c40bc2d590a928548452f029d85b542d591ffc8bb702ed0b6a847721aa51aac86ac4663833380cd206720677019a008fc914108970233c473c186432844dc524001a56133e287a0b344dfa09a2287a20e835ea255033ae1ffc85fa02310246d089004440ac30b57431e231580c58064842df21c651b1c386e0b442d3e1b0e06ea1377046611d70aba1ffd0d8e0e330e2f0c910c560c91132d1237040145aba251c094c26ea0a1c8c7747ff232e8830c331c6bfc2cec24ac142829244bec3244119840bc1178119e11fa096a276a0a7008cf02a4244a0475c117823b41525225011da199e19d208d208bf20ed04b50993053a102f089e090b05f9099508ee46bba35ed198e0669033c033bc08fc9141022f048c82d105a884ab04c084470aa782d0130b88918635850f218f11b4c86d646c381b280ddc0708071b014910b528500059f8648831e231d90c74864e032c06488246047e866701ae431a425682df436191b0e1baa0a488a170c91061016d5059a0c9108ef450f222780a14048544ff852486a32333834e429dc547c4c682004100116ac8c77468381aa416d4906002f4049a84c742d5918ee8ffe42f302f386034253c25e412f1199c1a02080088eb423b249ec983435d90cd233aa165e12161ffc90f80c0d0cc7033904768938881782d524234324417802df416a50b401216216c26fe090a8648436b21b2871b4361c717c28790dd88dda46eda361c0d8a0d8e037501c60217e89bf480382cbc0a3c43ba09b018d618ee863546b7a1ae1198e066506bb835f81934190a143c86ea46eb2361c0d8a0da6071783778206e49660d2086914332833381ad60ce7259d064245f71073846792c28339035a808ec845e045d8c2e86c701b5081bc36190d8c8d8706c701c200e3240aa2400190a18ee8642431421af10cca35ba1ffe0e5e42b00e6e87ff2157817b60ffe42a4a43dc3034199469bc2318242c337c1ade115e0c6b050e47ff81185164e09fa1935108f0c850a1609350cc70d650d6f46bb2331c0cd20ceb0675129d8663833ac8a0c44f42298114108ed0ffe46b7a1ae5198e0cce0675848e81ace121b180d0b5647ff22e1c0b840635488f86068693035bc0a6485680c6b0a77023482a3d15d690160d2b0d87036281bd80df24472217e857246c7070183630415861706358234011a43144100116ac853c021402da911d686a946638672845f822f8617410010838083a052f8136461742138262c14391ffc8a0f05f7030190d6486b446638333c19d6069208a08a36855d85458282096786c706c684d30a1e8803852482448c9a863ba33190ccc8cc70667035bc240c8d7a22670b56463ba303c0ed006354897235bd198e331a16ac923d42e7018d11ade8d764663819a419d60cea2477113d08a604504475c31dd198c0ceb06bb835fc2282121b08a6011d9226688ee4287231dd0d7086b9435d21994199c0ccf069381a441a5e1156023f21248124c0a364326019090c3c32ba092428da080088ee45ab22e780b9c0634435c21ae91aec86650667819a41a4e0d2f067502a3d08ec841c08ab0205d08cc11fa16ac8ffe4359035bc180c85ce0c690cc71aef0c7743592359d198e0cce06bb81ae40c84861e0c6908174467822e823f4100116ac8c7747ff218380b820b8702e20184423b4112e08e7246c0102e84280547a1a551a5c8d2f466383338199e0d7706b381ae88e8c31dd1ffc8cc643332331c199c06b206b7835e8180c863443290642863ba3ff9237a8cc70675835dc228206424475a339d19d48cce03348359c1aec0c0643290634863ba3ff90ce406b206b7823ad180c863448a0a194819de864243348d7b87ff24644234211aa466381a54897c23b90a1c8ffe46758450408fc8492051b2453c348c143918ee8ffe449b822e808ec86724673a331c199c0d7703488359c0c848a36432a8c068477214390a28118742440122808ec883b46732199466b43ff923060abb0c0d06650d790d6643328346c27f4100111dc850e45ab231dd16d486a946ab21ab1198e0cce0334819c81a3e0d26034a835a81ade0cee0334018d52282112e0475a11d922ac047e424901198146c8817464b81360117e30ba0c20061108c3063542e08b6a833286a487ff22fbc8a6c107040bc10011174045e040ba14c808502a3e20e01c02199c0d2e225f0abb0c0b0c7747ff219c919ce8cea4663833380cd20d7706b3835d889a423b90a1c8937049b047e863ba3ff919d68cef4663819a40d640d6f06bd830190c688635430f0192832142aec2a4c100110bc0431102f060e0c850b5742e51124833a2333c697c2da90c2018d6172c1942199c1ae60a70152216d48cc70d5310f20d73062016d50c1e0c6b0a97154f0cc71adf0d6f46638d16831e23ff90bf4422e0be019420d0025de1b1c06d4090b0b5742ea02e9c65bc28790c788da6436b2361c0d9406ee0384038d80a4885aa42d4a1660865c23bd143c84990865214910b3006f042d521b2870bc15211ace8cce1a5d0434082b0b6a45ed860686670d67880a848587afa223c787c23bd143c863c436a0377c0e140719085fa12150b52849902d081491193e19221e36888f0f93044604470789886a052482a4225dd0d3086690d030cc703410341c839c28683244100516ae8529052b03d7d0b3205aa48480aa7865b06488477a28790c7885a1024c819210a488e2f46c386ee86c7070a82d08648838501c64200e16aa16ae8e1b038b016f90c7285d418ed0d8e1baf0a1e43310100516ae85aa438421c250e148d870362836380e180700038b031d90c7285d402df214a414ae15ba11dc850e451b2124847343ff917de053a04b384c5862d018e50802871446c3836180868086e082b0a5b153d10700df30d5646670d7a8717a361c3844326c2f941b143804192432442d5918ee8ffe4663241f882e42d5918ee8ffe4675a413d198e05e605e7100d85aba2e380b9231da141e1316203a41ba0800900511dd0cce0ccd04be131d095b12ef0b4f4362870983628dd685ab231dd20d08bce0830240843214143916ac8c7747ff2301d0c0a85e6065d864285ab231dd1ffc8bce207b050e45ab231dd1ffc8cc64333219a1198e0cce033481ac81af406ac2085050e45ab231dd1ffc8ceb4677233bd198e0cce033481ac81aac0d7b080e81909197610210302a2fac5b5423b91ffe07a408fd102812f70599090b08ef450f224e8093c12161b4c86d446c3836380e280e1b08140c7684772409463bc401c2d4c18682df42d5d0bc40bbf0b7d064008fd08ee463ba23e8321414391ffc8cbb05ed0606828723ff919740bee0c0b06b246638d3a88080ffe86638d4786c38da685b52205d0d5886690cd10bdb15370cc71a6d0d871b0d06b2180f050e44fd013b851b4121511361056143c90040c791002102f0cbf0330864883332333819dc11fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19376 23471 == pos 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19376 23471 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scIncC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 11 4 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 4 (by decide)), (sz.scIncC 13 3 (by decide))⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scCapC 17 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = false) (b12 : f 12 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b68 : f 68 = true) (b84 : f 84 = true) (b87 : f 87 = true) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 44, 79, 90, 137, 169, 175, 181, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 68 ||| neg 84 ||| neg 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b45 b68 b84 b87 b90 b103
