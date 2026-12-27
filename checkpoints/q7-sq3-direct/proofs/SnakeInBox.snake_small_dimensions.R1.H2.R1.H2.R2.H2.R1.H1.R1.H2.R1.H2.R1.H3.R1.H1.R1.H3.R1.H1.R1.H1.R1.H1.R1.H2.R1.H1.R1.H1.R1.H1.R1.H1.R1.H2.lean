import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 95118293049477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 96216999387271)) (.fork (leaf 113811198713999) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114910844559501) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 84023517546408279781031942)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 48929945346069) (.fork (leaf 48930482233365) (leaf 48929945329673)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 1318945) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291364786691915910) (leaf 1384489)))) (.fork (.fork (leaf 57727112241189) (leaf 57727649128485)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165)))) (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130304812884139) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 105015105872015) (.fork (leaf 131403384938639) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 64324987412517))))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 30239992635415)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 135802505322647) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377182341))) (.fork (leaf 136617030286625992909299906) (.fork (leaf 1630279) (leaf 47834058006599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023060679) (leaf 127008023109831)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 1646665))))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 57730333745223) (.fork (leaf 57729796874309) (leaf 57730333745221)))) (.fork (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 57729796874249))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 59928820162635)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59929625468997))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 44535523106831)))) (.fork (.fork (leaf 43435743043599) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 134705007206611)))) (.fork (.fork (leaf 134704470319253) (.fork (leaf 134705007206597) (leaf 134705007206549))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 122610110881991)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 103972048137830297584173080)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470702081848601379020)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 52232641437727))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)))))) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 140202699579599) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 123710025212113) (leaf 123709890961617)) (.fork (leaf 123709622460577) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 57731139051561)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147497805479605312215908520))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 139104127590573)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311194236051052899713198))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217)))))) (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507191877809)) (.fork (leaf 132507057856721) (.fork (leaf 132507057660081) (leaf 132506789224625)))) (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 2007157) (.fork (leaf 68727329300533) (leaf 68727329169461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905641238713)))) (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980598971) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607285) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103)))) (.fork (.fork (leaf 4276487) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4325721)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4227453) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4432411) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4538781)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4424125) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4407763)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4473319)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493)))))) (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))))) (.fork (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 16308863020) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe5680452f814c02206a7ff6acea259c8894312543ff15a0114be05300881a9ffdab3a8967222514c04f5fd58e09c5ace3328ae1596509fc052e052f15675163c56742b294dc887ff158d812ce0a0e2b3381fe00e500eae03c003dfc0fa00fdb2680076c83ff07c94acc4d3012ab6876e87ff958d80e600e66039c01ce80e840e272680073287ff03ffcac745651073f3571c0b2b5722935d5736ac70563a2b2513721ab8e53012ae755c883ff03ff8ab7c56362b1c158e812ce5634429881250124c0491044b156f11fde8b1eac350ffe29830eaf87ff157303c0c3ff8aaac1fe6990a042e2aed014850ffc55be2acea2c78ac10561a07fd01cb01d6e078403e201f140faa07f207f301db99a008482656e814041afe9ec81eb5052147ff156f8a60207f8039403ab80f000f7f03e001f401fb607ee03b633401090489ff08d30f678290a3ff8ab7c08fb023f15775a60207f8039403ab80f000f7f03e803f6c3b8e076c66802140413fe0f5747b3a14503d8c4ad80e01a363d0d9086c946af0357c0d600deb06d701c381b760532451f019210c4806365465a13e409104b2e0ffc0ffe02ca8fef83ff03ff8abaa0fef459d55c887ff156f8a60207c003f7132140b314bf68cf40b3a8d0307fe07ff81e15a602399e197f56761ffe55be0298814b814be04942716a1d000b6d56f21ffc556c0fa307fe07ff956b1aaac1f31424a1186d09240ac6073381ce40e7c074164d72120917cf567a0ffc0ffe07ff83fbd0ff2078103e001fb81cfccdc842b88124409049dc72793c5c683ff03ff8ab1e0fee07f7a1fe41d5e078103e001f440fdc27ff26e42283e97ec1ff8a5fe53062aab155b0aad084fe052d938b59c661f252ac0b4c041fcd55f61ffe532c039927cea4d741ff8a6021d7a47fd01cb01d6e078403c281f100f8a07d503fd155b40edc8a0e2a4b87928507c67a83ff03ffc0facd3011ced07fe07ff955841cce0739039f01d02aa7c1ff8a602078503e283f981fec5557442d81db9085d19eaaa11554a0ffc0fff07fdb4c0474341ff81ffe554e297e874183ff14c041ff4072c075b81e100f8807d503f901db98cf489670270138b50ae01d7a6a9c92b7409048d7f4f5906c1a56e9549d1abc06b606c781c1812f486384637a7a010dec8d5f035a821ec112e9dca426b018b8f4441ff81b6c0deb2a89934010b200fd742d48e259700652a0656c8383d0e108641035801ac41b7606ca2936097a8290a2dd90ffc050104ff83d690f6acad8031c231bd0c4ca31e0ffc532c698083fe81ff6072c075b81e100f0a07c403ea81f580fe407fa2a673534515cc05702a78953b909c01e7d29908476aa77319ed889e37ae0a4287fe0f94b52bd0a000f5a4e7c350680d788d7a46bda35f91abc0d5f035801ac80d6806e0037481bb01bd6070a06c381c381ade0dbb06f381c2415dd50f69c0cd30a44ddd31b83ff1530c9c0c91034241235fda9420d5e03ef21af0a97a11da3af4905b46af01af008ecd4baa8d9052143ff0259ea59414850ffc04824360a1ac01bdc467b0f94b525d0a0008ba1eb507fe04b39525c0fbcc6054ebd021980a600a5b2a4d9528420b806bc0379460686bfa1b051abc06b006f70db01b68d4c291abc0deb1b6036a685479517d179e27ba465f834f91a7e86a142840331c0cca0668066b819d4199e1bc4042d823b90ffc54192a36224188904047c4637a18e163e40c5f031701ed57c9c0f5a6a39a26f80f3c893789f307fe2716a7cc50ae044ef29f2113e43cf412091afe86c146af01ac00d78070606f7011d518de863868cf01628f55c1ff8a83c0f5a4282832fca834085b2a2b022e980741af11af48d7b46bf235781abe06b0035901ad01afe06e0037481bb01bd6070a06c381c381ade0dbb06f381c2415dc285042b801209116e05142a18a1128122e85b4083a350850c5c046a0637a45b458b414c9a852848a083a35085112e8a3f0235088e85bb22db9393c85b1062f819210b949ebea33d05b4083a218b82c641398197e05082a02a216ca82a54160f2f5302a9970d7f822e016a4890404765c4b21af11af68d5e035801c281bce0b6e42d88192174680c4718dd07fe07eba14e4a6fc4e2d4f98a15c0a7ce07b54200a23580c62085b023aa1af11afc8d5e03590369c0db006e0037481bb00e1204e405770c7c9720c8b1a4427116da9e387ff110b653c8023aa1af11af48d7b46af0357c0d600d7f06c3836780dfc0dbb29ea014c90a2c416e0a520482443f022d816ec8aaf0cc78245d132cb43542d501750301411aa9df414851374093729c3a6f11085806614331033e910ac216ca75086bc46bd235ed1abc0d5f035801ad01afe0d8706cf035bc1b760482421f022d80a2c08974cc7814c93a98265a08ecd395429494e58a7428d5e06bf9bd6835b01b38112e88b60241271c40d80899646af8269c0d6a223a10fc64b2155e08b60241268fc1afe86c24299235780d640a2e037701bc81c3405ac796104005a2407e313dda533e04a78203910ee045923c704004290a1ff8136c0a5604df026ec0f3c8f47449b8287c6890534d423114d8911ac07b544a7825b919f48cfb43310331c0cc2066a0de21117ca67c203a0ffc531d2985a1485129e051a04b7233e919f68662066381a240d1009ef43140cb0810b60c6e423b21878114e13b20800d33b44a7825b919f48cfb43310331c0cc2066a0de21117c101cd33e298e987682b707cc50a822a7e0ffc07b5699921af11abc0da7036c013900c6227de08ea847444278229d7f6435780d7861e20ffc0fff073381ce41cec073e03a001d051d0c0660028452fda98421b290d6206be22ef06bc59600d7b86af01ad0a62c0475595f8d7b8200a45dd1af6c6400358035bc1bce05b9424501131108c223a11ac1ed60d7806f2224b04014417897b83ff03ffc0eb8d3010e6330f708ed04e202ba4e2d93fb097c2716d48c5a4ac5287697ba9fd84be1342e1ffe52a642960440d09c404de04df813840e600e66039d0389c0e6c8735654981cc9a5b68c4702d4018e11c1c8e0f46af81ac00e1c0de71ea9230982dcd4a84a58006484241235fd0d828d5e035814b45195e653a0a428fff035e01bc80e0c0b6e552c831bd0c708afb0737218a018bc0500049b839bd0a3546d20a428b7647ff81c291c2e8e1a46af01ac00d6406bc0383037b8329c86c2152c818e10c500e6e431281400126e05ca4318039bd0a3430f7a3694e2d42ba02b7ca53e3c7942d48f2f1c4b43ffc0c820c4702d4117180c70870647072383d1abc0d5f0358140f51b0e0dbb0241228bc0a64d288039932a4d5126484d907b045ca0ad0ffe07ff81ca41cfca7ff1626a15c49b90842e0f5a149a50c820c47031c21c191c1e8708656c035780d6006b106db035bc1b7606ca04bd2416d145e05324ee4852085bb21921712c8e0f438421ac00d620dbb070301b2812f6d2580299228fc0cb41c6c42ea06158294870bce1d42f9c21a88deb46f7235780d6006f2070b949304fff3722a48a4e0642dca9fd80b5205a80d23864887ff815b89038515c24d70309c3e5285740f9287cc515be4681630c21cc01ccc0738039d01d081c4e50509fcd511b28b3b47d09c5ad15c290ba2f9c21a88bde0308137211bd686f646f7235781abe06b0036e01c480d820e17029934865145e120a0c90bbed38e50ffe07ff948301cfccdc842b8810c8a26e9e7d023b2243e2e542b7ca26ed1f628fe218b88b8c4ff4032421c291abc06f2024122458121e0b6e42c5047485578653918de86b01e5e2377d3c2c1904145f171e1ffe052c0881a9fd84ffe84e2026f026fc0e600e66039d039fc0e840e27039b21cd5a2d051e0456f816c0faec3ffca2f0861102b9039dda3a651d54320818b818de994f797d518528d686488290a3ffc0e148e174c5da35780d6006bc0383065390c70b1f20314018780c4c0e6f47372146813fc093728da2229c53708d0f434421988198e0661034f033ec3788a92a08ec8474442781188081c4eaa4875a916a8cea35781bd6519e47072383d1abe06b006c38379ca342107416dd05b402412a24e24147a945bb414851ffe06bc037901c1818de863858f90317c0c3c3e4e064d039bd1cdc8b6e44ff024dc0b140475423a2213c114e4eaa48c2a9b885bb235fd0d8286c246af01ac00d64070606f7065391c340638462f9f448faea16c416ecbd8c63610317c7d3e32c219e3817290c709f420623018510c90b9fe0c1d0c2767910fff28b12138809c24a930e654e2d68ae1456917ce4dc864d7468187ff097c0394c14851ffe51364f92815d00ae40adf0398039980e70073a03a10389c1cee8e7a439932a4d0b2009672662a140413fe0e6e4737b42f4a26e8514028a8192118bc194e4637a1ac01bbe468079794f779f59052147ff03ffc0ff00728075701e001efe07d007ed839f99b90cc7943f4a1db112ce05902662a140413fe0f5747b3b2b6018de8638462f018c1f27414851ffc0fff0294829589c5ac81c287981fe00e500729075701e001efe07d007ed839f99b90cc794ee381fa50ae20967021707ad03cfa50f503b621640998a850104ff83d5d1ece8a3e256c019210c4818e208ec88b69e410fff0f92897c03e62857402b902b7c0e600e66039c01ce80e840e27073ba39e9a1acd0e1445b50588290a3ffc0e64ca9342c80259c17ce4cc54280839b9117d3c820a428fff285d01cc99526859004b382f9c998a850104ff839b91cde8a3e285e819210c4806384383238391abc0d5f06d3836b8128ca9220e148d5e038331f28200a2dd9a0ac5058684121904147e0a3e032c01968329c86b006cd0367c1bce0dfe07030130016dc848a2848a35780dc006e90376037ac15dc10d40637a18550e1286b206bf011d908e88420058b2209c151c899605c34d2f8200a1af00dac07050383011d918dc8c6f486a22f781bde8c4f441381ac4829613ba08028fff27fa011d908e8884f282d216a809141074432421ac00e148e16436a036bc1bdc194e46af0357c10be10d4027d01b381b6e1f29441393f001cde84e502902efb509dc099b20bc839b93ff88937227c89ee8fc642db99fd4379a0904c58da0230cb627fa011d908e8c59042c54f318290a3ffc15de503644ff014001cde8e6e422f10884189c423320a206f290a520a3e04efb3fd009f011d21bd6070a086a019210b500c471f440b6e87ff03ffc0b040591434d234d91a6e86620663833380cc20ce7034f035581a8c0cfe0de209ee83c90073668001406d08b8045e0737255d4a0067ff2a02c8529271b84169120d1642a0041a3f0299340350b6316320d82c5c64358037b886a43ffc16dc85a8082da35780db40706211e039b90a30ce4f090505a927fd0b6e83792379d1abc06b006f58383e1fac10050b624ff4023b211d108293fca0d789ba38b9f05b127f421ba91bac8d5e06af81c281b749fca1abe0d87512705b405878afe82cb014209f8e90d4430902f581bd68dee46af01ac00d7806dc03830386c0d820e1727ea33ec4241414c98b70852147ff8729018dc917767b2227f80a000e6f4737228f9f2753e7c8b9e458c67d893eb19f804f649ecb04014290a3ffc13fc05000737a39b939f088b7023a213e009f40c6f441389f70707414851ffe051427c321400737414c9370e86dc46dda1b791abc06b00358837ac1bfe070a07078381e2bb414851ffe4f920737a3178147c1b874637b3e350e0c850006af0f7407374148513fc4f8427bba18b818de87064384a35780d640d7e082da243c9ec811da8b1a8cb6032c13d90329c8c6f435801c251bce06b205b7235f8091011da0a6486dc46dd236ed0dbc8d5e06af81ac00d620deb06ff81c280dfc0e0f070393a9c0c709f42329745cf22ef08ee47ff8213c9d068bcf13dd217a00d3c8d3e469fa1a810d428662066381994199c0668067d0343c19ae068a0355019d41a1c0ccf2786839b9138c4f1b279022418116e047c679e839bd63e488d60384b145023a41485146c4f302798a18a009ec8462023a2317c1afcbe4e03591bb0a744994e87ff819440c5c1b87451f81cd9110e3d8b6743062c85bb235fd0d828d5e035806ebc1bdc68fa09048d7f62e3235788b1a7e260a280a270241235fd0d82c5c646af01ac0375e0dfb038081c181bdc1dfc32970b76427313b3d1abc06bc036701b700e0207060637a18e10c3c4ee8450f13bc19dea105a4483012090d82c5c643580316c375ec02689de44f90ffe218b80a2d171e1ffe0e6f44e3831785dea45c60ffe21458241423b91ffe0532432c1171809048906023e33b780c6239be1ffe44ef227c93aa83ff88736676a063fc77da86009da30b7645ff817580c2a84d4132f08ee45bb23ffc1afe0da7036c037ac1bfe070a024121390120c047c674c839bd89de44f90ffe214589d4eceaa039b228fc0c9085aa030013ac10d600e0f0ca724ba831c42dd91c0c0e1e030aa1941182c7a8e0a4284dc04a784b685bb214c9370e8dbb436f21ac00d620e0f0703818e18a9a0648462d845bcca5c14859d1a8529028b028bc3ff8864844dd024dc18bc04b644a73a5483188fc49329c8a3e035801b1020e8a24e14fe2f11425415fb847722dd91ffe20024b5f87ecd1a36868e434821988198e0668067381a781aac0d46067f879200e6cce4607373393c09048906028b011f19ca68d5e06f581c2821a84e340737a14780a649b8746dd236ed0c600c5e06af81ac00b94864843870383c188c05aa51970fff036e014c90a3d38d61afe86c146af01ac00e02070606f706e9c21a9171a144e4e3a0241235fd0d828d5e035801b701bdc0532486a028fe2e3423b9120c047c47ff90c201cde840e897507fe07ff03ffc1fec8fee42ba074085bb21ff81ffc0fff270321718171c0b8f06470323c0e540e5703ac83ad80f0407c207d303f7c1fec8b8707f721d010cc00494084321c051abc0deb270681e45889431cc1db726ec14ce83b6d1f76c930427f0770a35ec3ff81ffe4de94298814b887e84df403fc83abc0f0207c003e881fb81cfccdc85626a755d092255420ffc0fff024a012480e620e67039c839d80e7c074147432c3aa6d6937219b604db666dd019809ba64dde477781ee48d241e2a1ffe4dd926eb23a7c9ba039da1ffe0e8f26e80e67a34911a110e9337421dfe0f9f23490f1ea68f936f88d02c44a078b935089b64885e9b8f494e9b6b4db026db336e88d028660222503c5c9a844dbc9b6507716225076095122d9ac81b41005102e040c23490e3783ff4db387ff01e066a541e166a4c1de88d241e3216ec85c802e4c6938200a2058080287fe07ff03ffc9b088817021a0120009020714438b01c681c7e0722072781ca51cac0e5a472f8a3390cc006b6435c21ae51abc06b10359037ac0e1406f403820436c251a85940723b342d09fc0a0e23ed0e2f83ff03ffc9ab44d6066b581cc00e620e66073381ce00e72073a073d81cf81cfe074147430389c533a0e77638aa3ffc09fc0a0e23ed073285bb21ff89ac2861c061d017100c840ffb450782f9e378d352e35d43ff80ff2078103e001fb83b8eb1361ffc0fff052f040458fec070a470ba35780d6006b606c7837b8197e078123f50e7ea6a14d46a2fb8f1f83ff03fec0fad19fe533a4c97265201dea643d34f10a120eee03df098a08d241e269a6c877803dc01f384c5046921e2d4d3043a301d300eaa26282349074890cfcd2d855781938603d34a11c7c0e4e131411a4871b5345c8d24079003b801e381e3c078a03a487e2268f4216e317c14858d02c7da427f027fc3cba200a0f1109672689a1dd80efc98a28ec8262847bf04a540eccc818427f11d95314410050ffc0fff040b8120009020714472b8396987e81e29519d0b7643ff03ff81ffe4cf245c70395c1fec8fee43a0219800ae8299d24b88fbb8200a1ff81ffc0fff26721331510360eaf43ae21cc50cc0057414ce92cb43a8c10050ffc0ffe07ff8205c08180438021c81200090207144394a396987e825f00330022690d6c86b8435ca35780d6206b206f581c280de80704086d84a350b2849301c8f05820200a2dd90ffc0ffe07ff932c10a6a053603dc83e7c0fa287d6473b215d009280660265912a743e5416500be9002e0ffc0ffe07ff9328d0f0287854733a15d00928066014ce920603bd43ffe64cc1ff81ffe0a0f26391321498f2cc8a264b932451fcc873e66490fb783ff03ffc0f8a873947bb275e94cec3ffc991acc8726458e7783ff01f79166f320a0ffc0be705f507de824a075e931441ff81ffc0cbe8fcd07fe07ff931e598f60741473ba15c949c412503af51a860ffc0ffe07ff83fbd1cfc87dc4573aa7882dd22dd90ffc0ffe07ff82a3c965a07f607f7a1f000fdc0e7e4ee392535197c2c4d456f12fa495b2042e07b3a7ad0989484292622a14e80a72054c03f4a7234712c85c2438321c21175e0d5e0358837ac0d941c2f0b950ffe245681fa590424aca1eaf040144772148516ec8ffe09c7a1985198c866443332333d0cc40cc70332833380cd0067106770343c1a3606a8034501aa80cea0d0e0350898e497d607e95c4b320840e0c8e0e4707a1c211eae8d5e06af81ac00d620d7f06f5837581c0c06ca04bda25e9126c094e25fea236c118e047c4288013b10c3c4c0545cb017290832082f025082f1c3d1416060b748b7642e121885175e300102e521288ffe414850b7484714f80a229c146c048244f7b2fc916ee05d98d4b04014316219440c908419062382d582c0c23b990d8148611dc852142dd23ff89708cbc0059381fa50a7248ad49c7a10a40cc28cc64332219990cc40cc70332833380ce2067c034501aa80cea0d0e131c9217d08b00456046d8271808f8afff451b013d11774095b43162221c0b5cded2080085ba453f82338976046c0545d0bca06964853a053b014e4970005c244072315cf32423b90b74863949c7a215c085206614663219910ccc8ccf43310331c0cca0cce0334033780ce20d1b0348819e40cf8068a034c819d40d580d0e034b01a844c724ae00238a79910aea0c57062b098540b848640422d214e8169c05fc0483856287ff03d9d95b00b2796ff04668e6f040047ff01fa50a7246b002c1018c40c6c861e25a192d9c913e2d5325b5820390a820a9e468da198819cecb5211dca5a91317aa1cc23e423b90a4286394330a33190cc8866656b421988198e066506670247c0ce20d1b0697019f00d0a0681035601a5811cca19e054f215d808c4048c048d015006286a5eb4257016940c808c0e1301a5c2831ca3ff8109e138f4f63019850cc88666433101994199c0d2e035601a580aec3143457b2169408b0064047aba1944e4dc1ff81ffe4a9d07fd81d700f0a07c503eb03f980ff40741633d2125009c00967240c215b83e628a0f065f92b7495bc884f09c7a10a40cc28cc64332219990cc40cc70332833380ce20d1b033c819f00d140699033a834380d2c263902ca823b90a4287fe256fb2b9c95f20fd7429cc86c9c4b21c191c1c870846af0357c0d620d7f06eb01b2812f684014241216a47978841904178311c2c0c1ff814fe4ae007eba15d4904226141eb5053990b707fe95b5059595b9042e8d3f07fe256881ed563e487064384235780d620deb0365010b8889c1ff80b0448ad07eba10b890420f5a6563a198551f2199295544ab44338a19c919cc866206638333819ce0680034301a241a4c0694069d8355819de0d1f131cc96b820029a8519ce867443310331c1a36068a0ed9327cc917c100111dc869e469fa9c814ef0066203328231c101c8671033a896a423e43ffc0cc0493003988399c0e720e76039f039fc1d0d2a461ffe444a0e6949ad42b707cc515be49ae44b387ce809c20be724e1929d1109e48884249016d809048d7f4360b17191abc06b003208363c0e0207060dd7837b812f69c5032970fff2535234fd0d42a7204332819a00cea0ccf24e8ca1687ff9287d0cc88665033a898e411cc88e742310229c945a0e6f42ca818c494b2994e4249154f8200a2dd90b2a484d43188c7c9329c8706470721c210d600d5e06af81ac40d8206c406d381b600dc006e90376037ac1bac06ca0241328d4082825b5425881729151c0b1b458d216d015dc86250b0304014211010843ec08b1b44bba139113b5271a08028fff04f309a84911e0e6e473d231380b344821611c9051009ca082709e10fff250a876c91a3686620673898e493a208e6640e8e6f87ff927a01cde9e532507098e4903a239a080085ba47ff8339d0ce8866206638346c0d1449f30407229d88d800a9e6456815000b2a0e7a42e12e25917340708646a81ac41cdc86ca246c48218290a16e90a820465054f223990a740a4702e121764176c27be080085ba47ff9274519ce867443310331c1a360cd7020702039106c0541054f214e00a74053902e1239e9175e0bb602cd498e820023ffc4c722ff4073d216680c62194e435801b04938a48be0b68a24e11dca19e4c7b06714339233990cc40cc706670198419ac0ce7034001a180d120d26034a034ec0d3c0d5606778347c271e26399355444a3e53481842970297d810c10010b748fff056302b783b648bcf13dd0440c0e689f3a24a8039bd924a8538029d029d80a72054902e1220391cf48baf05db020d80b34498e1810c8188200a2dd91ffe484d43188e259104c0706470721c211abc0d5f035881b800dd80deb06eb01b28151c05ca52daa189412be0581439b216d0110c0b1b4231083e83ff03ff81ffe0ff647f7324c03a0410010ffc0ffe07ff925540ff40fef43a0b19e909280967240c215b83e629db264922100111dc852142dd218e51ffd24261ffe495022251253992601cd212ce493d929b0ffe8fd70fff065f02f9c92889f312498120610e72073e60430ffe07ff81f000fdc0e7e5626a15c47e343ff8158c0ade0ed922f3c197c4933649801f000fdd24ba1ffe0739039f492e824a015d240c4100111dc852142dd218e51ffc492203fb1242408008a9e42a0922f85bb3244d0924048246bfa1b0540288d5e0358016d81bdc194e62e32316c375e172a080088ee4290a16e90c728ffe240c320700ae848f2429d029d80a9205c24407217600bb2095a023289f2813dc89ef44e321488146e0a36032022d7c08f88b4e02b2a1154156e121a080085ba47ff91b00153cc89f02a0815001cf48595040721709712c8b9705cd01c191c1cb31806af0357c1afe070e02412f8443ff888774bb504004f2992344917c1485115c48b9429288e78200a23b90a4285ba42a081194433c27200473211f1104e0a470673a19d112ee86620663825381a36068a04f7a1545153c85d924a505ba445709a8551a825c10673a13b10cc40d1b02a922a790b985ad6080085ba429c91ac0911e489f0f298b54119ce86754331019941a360695912f040042dd219c519cc8662066701a501a3e057602a922a790a8205400407217090b9898d60a42866156b421988123e08c7033888e68477214851ffe084f09c7a10a40cc28cc64332219990cc40cc70332833380ce20d1b033c819f00d1406750687098e4909685392426839bd90b60595242fa236c08b0045604e3011f15ffe8a360314013d118de894e086787088477211c53e1088c7223708ee4290a16e922e488ce0238a116008ac09c6023e2bffd16b60a3602ecc6bf82ca921198f943ffc1cf4859a24212e2590e0c870846af01ac4f5b4e259907a87065e3d83579eb14e2590e0c8e0e4707a1c211abc0d5f035801ac41afe0db606f581c381b760de70365014c912f48b764241216a416dcbcbc42d88311c0a40bd52425810d5952ca1c210d6206ca3807276311dd0ffe07ff81fd90ae839fe0ffc0ffe07ff9201d0bec0f0607c303e9c0fe007fa47fb81fd91cfe84e20330098a088941e420ffc0ffe23f2a29780a60101143852385d1abc06b0035b0363c1bdc47f623f921f450cc01f5a0ffc0ffe07fda19803fcc3ff81ffe47e8433001e041cfcc7ea22250f1f82170755c883c1ff81ffc0cbf1fdf07fe07ff03ffc8fb40ffb03eb03fd81fde8741633d2138235d43ff81ffe4770222503c780f140749071b81cd10f220f17088183c7d1e4e0771079311f11163c0590078dab73d44f11a5611dcc7724282014180f108f0f63d22213c271e86644332819d48f5888c7023e2165444f033c72361024188d2a10d40617ab73d6b749d6908b00f1b42cd0767c21a83036083aac558200289e03e048ade23cba29fc5e5046c044670a2440aa28a761396c69682dd22abc0b2a33c723610fa7c8d2a05b842dcb188021a80c2f46172a1415b9e0b5a02d2019385d0a860406af03c6d7d34af13029c91ac008b0048a0603aa1dd11348b960331011000b848d2602a00568a38a216559e4413848ec8476c4323475a87ff91d691dde07b907c381ce5141e27cf256b0ffe07ff83bfc1f3e07ee43f883fac0e7c9d804507a7ab8200a3ffc8ea08817020601c511cae0e5f14672283cf14c2dd91ffc0fff239011d050c380c3a0322017100c8407f9474323f69141e059a8d210b7647ff91ce5171c0b8f03a02283c17cf1af617ce0a0f8e6d272d4f950ffe2397a3a7c0fa28f9a42cd119e16e7c100508120ffe07ff91c9c0ff00781161c0e7ea38a2977d1df48d8f42cd035788cf0a1421ffc0fff057791c2c0e620e67073b039f90e800e86050782f9c16ec85951ec631b08678e32c2062f830bd21b018e208028ffe237d2206810360eaf475b03af811f40a0f05f3879740b2a1f814f69abf610b62a31a16ec8a0f05f391bc10c380c3a0322017100c84468e0c6d0ffe2371a1e051e0e25df46c7a1b251abc06b003850379c1c0c0595251b0b7647ff11af50fa287d402e28165465843e9f0637ac7c80c70862e2361030bd3e84864c032421c291c2e8d5e035801b580de407051f4d21b500b728c4f428a0122009ca04a009dd0701630f0e07979431619b628256c27a42dd94c5085fa4bfb07fe07ff839680eb8078503e283f980e82c67f42cac6a2834f234fd0d4286620332819a00ce206750667898e4271ebfd20b748ade0f0a054e8507810b88d3c8bcf3d77110b1379a379d0de886b0035881b240d70441e4f94203a0de49ba35d570f276225119ba31542f9c18dc8e0e4707a1c211abe06b0035881bf81c0c06ca0217111a87ff81cd1889519f28c541d86155e45c20ffc0792633d11966315417c8edfc1ff888941e4a0de48de7437a235780d6006b103850383c1c0e3e8b185d07fe07ff919650c8a0646072f83af80c840ffb4743219800b2c465f496c249e483ad197420b8fa6a24f205b9424501420967c1005081007fe07ff919352022866003ae01f141fcc07414fa0114183ff03ffc8c8e464643e2a7e2039cc16590b941ff81ffe462e039881d058c72c79a0d788d7b46af01ac01afe070a06f3ae8f859d0142021a89e5d100a07ced1bd685b946af01af184b42ce9042c1ff80b2c444b4964875c83ff03ffc0edc8ed703b303b3c1dbe0e2f03a210f3439941ad90d708d5e035881bd142843ffc124e04940e6507fe07ff9183c0edc8edf03b421cc90cc005726cdd07fe07ff918140e828e86073ba19800ae40be663cd1125090507fe0ebd117fc0fbc886602ce20858330046780a1012d702dca216c22ec12d9090507fe07ff03ffc0fec0fef43fc01fe40e500729075703abc0f000f7f03e001f400fa20fdb03f7039f90ed8892622eba29782022870a470d235780d6406bc03610216c0b306f5e1ffc444c42b702b9c0ae207dc47e3315d22db41af11abc0deb06ff81c2a2cd468fc8b70c5990241235fd0d8086c14361235781abe06b0035901c040e0c070006f7065391c3515da8b18c58d0a65059802841164110b6048246bfa1b010d8286c246af0357c0d6006b2035e01b680e0207060380037b81c340476486a065390c70c54d04ed81921329014628b1619220c82105c035e01b680e020706023b26520117414628b18c58d0d1f8532832c1950882e458486bda35f90d6006b2070301c248aea31be0e020706024121b010d8286c246af81ac00d64070006f7065391c3410d403243153431c414851ffc090622a7213f80a0009fe07aba3d9d0a2808b702cc064bc10b61cf8435e235e91af68d7e46af0357c0d6006b206cb837ac1bfe0d8706ef01bf81ade0dbb070301c2421a80532552c9129c0a3d151e10b7150a16ec864c0623018550b948c163c2310d40637a18e13c221f420c2b059807ff112ed179e27ba434f234f91a7e86a04350a14200cc40cc70332833380cd00cfa06878335c0cf20685033a81a040d580d0e06678405537884524225b0f5787ff113f81ece89c7228e81e710a2d144e0a428a1f049b8bbd509d2861e0453818e1324811da0d6435fa0800852147ff0130410fc44d0425f0229c08b807e962750275d13ac893b025a012d40a44080e42210133886103d1a1ffc44ef227c81e710a2d13da0a4289ba050fb03587ff021f889a088a7022e01fa589d513860800893b197b820390a826c660c72861e061f818e10c80870643288357831e463f20a42863942762275d0a4805250288812d90c8089e703288bf9531e40440044ba1ad91abc63f208ec992f035e235e91af68d7e46af0357c0d6006b206cb8361c1bbc0d6f06dd838180e1205326253a31bd0cb064f60a1112e208009b78101d4450224fa73e10a2806bc46bda35f91abc06b0035901c281b7607090299218e118de8624536b0aaf043f0245d112e8b574300107700980d0d61ffc0f5745bb23ff888f49bc44330a198819f4448903f4a117008ec86bc46bf279b51abc06b205c301c280e121982711d053907ff1120818dec47f0317064443ce41c250d640d7e22ef0ffe031c2c7c80c3c12131ecf040047ff06e85889a079c5a2407e312aea9eed0fb9033e919f68cfe480aa1988198e0cce0443834980cd40d37222f01fa50a720a9f42a08203910ee462a1ffc0aef022e0164508ec8a7f05ad879b5153e856645d781568156c0ab724d11ba246af01af08bbc1304cd6c166025d04b620a4287fe07ff03ffc11b4050221f8214c40a5c0a5f21fa110640fec0fee07f7a1fe00ff20728075703abc0f00078107bf81f000fa007d107ed81fb81cfc84910241235fd0d828d5e035801c181bdc201447ff015b815ce057103ee23f1910b4388f03f4a4350164ee25a0ffc0fff024a012480e60073107330399c0e700739039d039d81cf6073e073f81d000e82874207430389c09048d7f4360a35780d60070606f7080510adc05720f98a16d81cee885a1c47839e921a8e25a1ffc0fff038a21250394c10050ffc0ffe07ff90f71102e040c0240012040e288729472b839691cbe25f013fb0a3390cc031e64dd186b683ff03ff81ffe43cb4713a1c540e320e3e0390839380e50872a039621cb809c4066002ba34468290a18e50ffc0ffe07ff9014c0fec0fee07f7a1fe00ff20eae075781e000f020f7f03e001f400fa20fdb03f7039f94ffe412242b702b9c0ae207dc47e3221687d40385f03f4a32f8164e42f345e789ee90bd205e8034f234f91a7e86a04350a1988198e06650667019a00ce20cfa0687834580d500679034281a280d540675034083438199e263921a607ff11374436121be83d5d3768c317050f824dc1ece89c702752f6d9f89410051ffc0c4e02831051084424233211c8a9650a64870647072f7281abc0d5f07a321c281bac436207b3a28f80c90848245ab0118081d284190b0309e67bab0ffe052b814a4712c870646af035fc1b4e06d821ab06f247abc3ff809cc1bb4618b824dc09c80f67425b218c4129c27da098204be21a3a295c0a2cf1e60a42863947ff10c9509cc0c4e02831051084424233152ca27180a64c22d0383238390a320f4646af0357c09b8070a038710ca81ecebd8b44a7818b1194e267a147c064842412180016ac19421ffc0f574dda30c5c1ece85041f89218c4147c43080ca730c1d0d600600323904004477214850c72b7884477828d8118e2cd05c10222b80c58865404072110824741479f89414851ffc0f46426e10bdc1ece85041f89218c4147c194e4c60a1ac010fc0d9a06cfafaa8290ade210a34094f34bf0ffe20fc109101eae9ba1612401e71335a852a052b814101ecec25707a330ab11abc06b606c301b380e020706216e2184a16d50b4d85b0043e1749089785fb81800327c939f0483416685bb30b100b948c5f060b018d50c2a8c4705fb864f9273e0906044ba69dc82f0a24e0a428b9605ff818940c2a86354302018300c5018524c37a62940cc4087e03388343c133489360c26a12e512de851105270e0758fac2dd90d740d7f03630365c0da206ec0378037ac0e1410d40241221f8851a8b8605cb02ffc0c4a4268031aa18a00c5c0648432482d5885008650445381c41122e86b20d8b0b7642e53067118be0c160d3b8136908d805e6058da2d9d0ca20641832d0401613721ac00df442744302013690c2a8966421081c112ad6225e30a498a50331061351a361858756d0d9f0703026690c2a89360302425885bb238391c1e8d5f0358036781c0c06154302030580c1805ca432422e58309c06490c52984d8200223b93ece1f720d35a253c373ea63904778115419f491ef02382198808ca77220a4289ba0fc627dca109431380a0c4144210db0884846642391ee51bca952caebf917bcefb61b4e86d546af01ac40e0c0def827106dc46dda35780d600deb0707c13882412118010fc414a6074a3578094a0d8603830245d75fc8b5677db0d7f4360a35780d60070606f741388290a3ff81e8c84dc0fb9108480f388a27021f420482002d1203dda41f5444382218202aa741106a820393c90849c053b011508efd07f91abc0d7f024121180094903a60d9c0706152ca184821a89994099904400224011260ed4100111dc85ba4f76904dc101ca0d5043b8127014ec1e484819a33e919f6854003310331c0b848680033501a4817f4041142b1212152ed4133109aa185608028ffe04078103867c8c15e07aba10010a428ffe20da03d19111c84dc1528845a8826e06b4435aa20391abc0d5f0330a333d3dda06ce036601bd81c2c0662033401e71335a84c0035101a8414ae16e109990ffe04cd87e300f3899ad42950295c0a080f6760c8a35781b2e0deb03850435083388bff053d81894094c417945d72367d0d601bea16ec85ca462f906500c9086510d19a2fdcdc74311c0c0018e80c6b0d86036701c040e0c417920c1a37b90d6006c1024122418117e091745ab416685bb243500b948c16030aa1800327c8906045f905e048bc2ffcc9842dd977da05ca431aa305815ee061545fb9059c0c908e1646af835d81bb406f1023602d9c2c641944d9cc37b90d600e1703242194434668bf705ff9b3986270141808c2413e04473051082948d5e03830a96575fcbe96086a22f7877da8def428a81ac413be86d509cb0d7f06d3812097b9405141f891d52836b236b91abc0d5f06f58383a09c41ad10d6a8d5e06af81c180dec10d454b305ba431ca56d109500541067d22a7d0cc4053a066b034980d3c0d47035481709107c860602ef211942092865418b50ffe20421015c1ffc40564200a3ff8815840aa42c802c7c0fd28cbe1626a435117bc0deb437b237b91bde8d5e06af81ac00d6206b6036701b580db80701038301ad41b6e06c106cd0385c0daa40e744cd901f81f8c8482443d822fc089c8827207483d5d3f18079c4cd6a4e510a080bf7030003d9d0c908651371d0c4e028a28ab8290a3ff81e8c84dc0fb9098e4819e342c606b2313875fc85061f4b018b877da85150290053287ff03d5d08028482444722418107e4f6e0a42863947ff02b1881680f575a16211000904a8d6048301e71202a95754f7684e4d0a380cfa55b7823180cc406780342034ec091c84d1432a8b5e8200a313875fc85061f4b0efb509ca051572370bcf065f2c4d8de4232f80a0c1e29100a07f20589a90d445ef037ad1bdc8def46af01ac00d6206ce036b01c181b3406d50290a3ff8811c07e959450fa801f8cc07e80c70ffe06270ebf97d2c3bed47b3a14543da005325ee50f4687ff02c7880b0405503ee22c9e03ec1119a16414851ffc0aaf03f4aca287d400fc6465f0b135514a0bcf086a218d01bd686f646f7278a41abc0d5f035801b380dd00d9a06e702ab880b80f46426e056d0291604b954d88a3583ce49fc51834044602c2856c87ff021680fb88cbe05f32c4d83ff03ffc801a8b3b02d081688168c0b4703aa81df81dfe07be03e703e7c0fe007f107f323fa81fd6073e4330015d009c41d804379237990de88d5e06af81ac41b9e0deb06eb01ae01c0e402c442d03edd0b29003e0a428b7642ca9003c1f6e90d40617230bd802c07e842c80fa800fc4a7f1030501e890b9484dc05ff83cdd4b0eb0494f750401600921054104c113a08028afe587b29eb842f040d981041005102d0022154c86e259600dc783ff03ffc7d4c85090286028681436050e03a603a6c0eec0eef03dc03df81f0c0f8703e2a3e3c0f9008fb06430321c0e72a7fa0330015d00b2a3fcf1f4d23ded1abc06d106f58faa41eec885a02c80fa80651407bc5feb04ad50a0c050407a7a1eb97fae0f3f54571b9f860d3f118557836e91b7c8d5f0359037781bd4fa5e0a428b765f88218107f2a884f042d0b0e51eec866146632199154488662066381994177c103646830349c0d020deb437b235781abe06b6037101bc80db20700044da11390b7285b854718110008740b5a03de21839133609ae04bf010f82488053c079722a9d13740a7e02c4015a10ad289fb02ac81eb9131e85126f693f7c45e78fe341e9e90d44283037ad3d804ad617cc10d447bb237ad1abc06b6036701b70256a850403d72fcbc1e7e8c1a03de27e307e6c3cba7e9cbf445fb103cfd183407bc5fba0fc3c7bb4100111dca7ba42f481a791a7c8d3f4350afc480cc40cc70332819a00f5c8671066b819d4199ef81a0a4284dc1f8783dd94f74869e469f234fd7e2406620663819940f5c8cfa034281a040a34094f025b2473c4cf4fc3c1eecbf1203d72fcbc1e7e8c1a060b01ef17e7e0f4f552ca14181c1e96e2256b0b764fc603cb97e6805ca46f5a35780d6c06ce0200a10f8dc2c2ffc185e870246af83679f6ec148509b81f720dcfa1468129e2639067d219f90cc406650330819e00d000684034301a241a760d1704cf212f97e2e8a1f049bbb8687a7a27180a0c3d8b43141b8782821faf822304d99f873ece842f2a249f7d2435117ac0deb437b235781abe06b6036e01bc80d6a0d8e036904ad50b70850402d805a8412cc2fd968590b76461721c050e048e064703a1c111abc0d5f035801ac40d6406b4035d01b440dd80deb06fb036781c1e06f4035c816e50b7085b018f90fb700b948bff0253099785bb2317c0c6a8af71f69011b068588b1a44472179826c410050a8c0b1a42128bce8290a3cb913743ea746af035fc1bd63ea907bb2216821a80c2e47032381d0d6006b1070781bd00b7085b00fc3ac7c854b207ae47a7a287c126e303513dd09f413f18bbea5f4a2237808dc3aad43033a5f842f040d9512437edf52c867df43c1bc80e0205b9430b21938fc242b79c47c37ed0dfc8d5e06af8379942842abc0ddc06f202d605b9831881410637414853738851a04a7833e90cc406840268a22193a9418e118de8c47218710980c7107fe07ff8f985113c0e8e074d03a780eac075a075b01d710ebc0ebe0398a19800ae804e218f322f9821a8875146f5a37b910b40d5e035801bc81c2e3e64113c0f9891d4c859a056f0bee43aa416404f7c1d525fa2a10e0ffc0fff1db981cc01ccc0738039d039ec1cfe074003a0a1d081d0c06601f1e2213c10b40e7742b93e4b85bb218900c4c9dee0b2833c71961040d86d0e8a5b05bb2f6310c70b6d1462f818b81abc05ca43851f4387ff8f621179e05951ed5039dd0bd227ba434f234f91a7e86a04350a1988198e06650667019a00ce20cfa0687834580d500cd7033a83438199e26391ed9a15b83e62b88f073d2f8100e6abe0d1c4b21c191c1c8d5e06af81c3820b685a9028b0f2f1188e45ba080088ee47ff814180a080e6e4737a6f050a94e19e0a428fff04dd0f7e90a0c05040737239bd143e0937606b0b765c4b21c191c1c8e0f46af0357c0d600d7f06d381b601bd6070a06c3836b81bac070e1ee2a31387ac23de0462f818b80b94864845ff3d718200a3ffc7b9e07365ee8a14a47bae8a3e083a3d6487ff839bd09ca094f04ef224d825b46e1d0a28416e7b941b87428a819210c18f2fa0a52051e02412139408c0277e0a42863947ff839b909c80a1f049b812d9606a094e0737a271c0c6209f64275214640c42864a0a510fff18bbacb0814b609bf1c4b01cd51cf485906093052145bb23ffc0ae4317759e3826d814b604de04df81cd90e6abd0d1961839e91cde894f1ec62317c0b94b2c2031c218780c4c0e6e450f824dc08b004b648c284ec99610c6f8290a1468129e13d61ffe3d280737216541ffe3d5142b7015c83e628e775c47839e9189c3d70486a22f780c240deb46af01c181c363afe5df6a1455ea94100554b287064707235781abe0d7f06c3837587ac485a8028a8120908c0c0e251e6f2f214ac052c061381844184c2a594383238391abc0d5f038501c387aa4064843173cbe82d4065099e3810010a428fff1a232435009bc09bf039b21cd53dda1f70131c8cb0c1cde851a04a786e7d19f48cfb43310331c0d0006860344819a819de0d0704e3013d1118e0465082d220394e820512022a012703b308411455daffd87ff8f4301cee857207ff81650678e10361b43a296c09bc09bf039b21cd53ece15754f76833ed3ee00cc706778f4447a1a39ea08b02fec5668210f17ef4d785c4b4148516ec8fff1ddb8eee5158c0ade1c47839e90b2a34465df4a279878d0891f04638f2b879c08b9605ef0189479d23cbc031aa18b80c90870a5cf9a3578161c06ea057fa15f9114e0ba7785905b402d48e7cc0904864846bfa18b81abc07060c6b3bed1e578f3310b6805a91cf98120920b68648436021b051abc0d5f035801c040e0c071206f706785183e32de16ec8fff1dfaaf2d80b948baf1d2f8e9700e6c9ffc460b0f2f91abc0d864f3d070a03889c7383832383d1abc06b003850379de58437ad1bdc8d5e035801bc81c2e128616dd052a78930c4702d40f21479263ca7452b828bcca84f2800c6a90d44309037ad0ca08d5e1c370b7647ff81c191c1c8d5e06af837ac0e1c05ca432822ebc0c003a5c0e6b0b76462f817291bd68dee46af01ac00dd406f2036082db909048b0e045f8aff85cb02f7817fc3c7b032821c391abe0e0e031aa18a1e3c4295c145e18a6712d070e470f2357c0d600de603810375c16dc861545870181015fe98524453819880ce211c23de8baad1df507ff178ac8c4702d4028b80c000650470da1c411abc06b206bf81b1409048906760b3c4242950f125172c0bde031282ffc785839264ca7224180d6006c4760b3bed0c5d865390c9086b002d881b05d01cf0dd17bc10d443080efb40dec8dee46af81ac00e240e1738e73c1c45cb0189417fe3c2c031aae4991c1c890606af8361dd82c18a00c5c06484385235780df00701030aa181030a48662067d0346c30b03ab61900b2208200aefb4781a85b402d48e49909048af703602357c1aec0dda058b21631084c11b21ffe3bf544830416919ce867543310199419f40664069f879200e6cbbf80324216c40c180b6e465ba1bc91abc1c460e148d5e06c33b05882da12091abc06c2437901ac816dc8e1a250d0b76462f818b93bdce288fc643ffc1cde86310282065390d6006c106dd8379c1c2e0e1e1de88ef680c9085b173db0fff0623816a009048a2f032822fdc0c002cc60e6b052147ff8247c090485a905b722d680b6206484623828bc0a649fb00328214640e6c8600044381cd540c2957557f6233e908dc97121ffe1f31512904004290a18e51ffc0fff04db01378137e0736439aaa9443ece0a1f0abaa24dc3dda0cfa467da19f93ee006620663819944c720cd6033c01a000d080d3b06838345c770c2fec422a822b820b4a62644072c020163e046e025401104107c85284268a12390a820ca616bd04004290a18e51ffc051a04a787b450a50b220458f822b808dc3aad44072a45908821b78032902d7824741ff86e0e856e0573075e93e4a05700f98a15d010b40ffa07fd83adc0f0807c403ea81fe81fec0595065f8e23c1faeb93d45e78e88d16b405b102da0e8d075f806484385238591c2e8e1a46af0357c0d6006b2035b036180d9c06ea037e01c180d6a06d2036c81b500d84048244830ebf81eb484e41d97226d80a5809be04dd811280f3c8f47448ba96483dda08a70fb80b3417f642dd90ffc3b1943128319c73228baf02f08ec780f6ab37904fb2de340a52087b144988978290aec15123e08c71d2e3aff8290a2dd90ffc0c6e4295014100f6abb05448f8231c74d6399142e882e7c0ba4058144538243808e0939474d908ee423e2339d0cc40cfa0aba89e78ffe41418189c31ba0ffc0aaf03248311c75c83ae507ad214180a2a0c6e4383238391abc0d5f06bf8361c0dfc070e0241219413d7c046018fb0c0682733ad98557814b014b609be0637238391abe06fe0387019413d7c301a155e3acb46af035fc751484824294814a818dc8e0e46af8361c0dfc070e7429040043ff01ad80dd40706070d831b914ae0504032827af80f6a8bf71cc8a2ebc75541ef45d568ead8644084aa6405040042dd21278127605c24350ab8210cd0046520bd046e1493a12a9d014100511dc852144778247c146c08c71d4ea229c0b02882e020a0e98044bc16e91ffc2e080238217090ce286724673214e80cc40cc70667019e00d240d3a068f81239169e2725153f052145bb21ff81afe06d106d381b60090484e40483028bc74a6891f1d358e6450ba20b9f0f5f27ded1c3c8504035801ed51bae08c702c0a229c121c04705d1d87d9dbc4c2dd90ffc0baf05df0178474a807b544638e97c1e8e84da422037cb8290a13703ecee9620a4289ba12c907e3108e0894f0443822b8920414104fb4100111dc85ba423e2339d0cea86620332833e81a360d3f0aba87ff110fc3a3b1cc8a2ebc0b84849e029d0103812de8a9f420f101f85bb22e7c0ba41ebe44cd2387d0d621b4216ec8c5f031902c38732285d102bf21ba91bae8d5e0358035fc0e140e1e024121921145e7afa74228c4702d402db90de48de646af0357c1afe0d87037f01c3809048aaf0517819413d7c279e180d07fe1cfe03d690a0c0c4e1cf9819210c5c0c6e43832383d1abc06b006bf8379dcf6c23b90a4284551c92847c870b2357c38042dd9735e85d002e882e7c0ba439ec4317019210e148e1a46af01ac80de406c210310b6e9cdc8e74d1abc06ce037901c1816dc8c6e42d4814a814ae0482436021b091abe06b2038001c481c340648465ba7ae113361f8c0ab51ffc83ff035fc1bfe070a0388812090c9085a905b7237991bce8d5f0358036781bac0e0f02c0a31b9121e090e029502668196e879e4f5c2266cfc64295814b609bb063721c191abc0dff038501c443d7074ae0800852142dd22dd90ffc399145d782efc731889b604df026ec0f3c8f475a24055d5126e0a1f0f76833e919f68662066381a781a0e05c245fd014e80992ae29153f0b7642e522fad1bd68d5e0df90b765ca82e5dd1abc06f2037e01c1816dc8beb42d482bdc177c0482463721b010d84852a06af81ac80e240e1a3a5704004200a148516ec87fe035d035fc0dd80deb038501c44090485ca4324216a4175e05e005df02db916368cb7437a228fc147c06b107a3a1ed508d886b8026e0253c106c04200423048e0101c88974457010e88f1c2dd9728e8d5e037001bb01bd60b1642e5215188b6c2dd90de406fc05b722fad0b5205e0024122c594bd81b0216ecb91942da016a40b50048246bfa1b010d8286c246af0357c0d6006b20383037680e240dee070d0e2590c90852a0317388c8c5306358673a19d10cc40cc7067d01a280970896f45230273827a42779105e277e720a870647072383d1abc0d5f0358035fc0e140d8706f382db90b6206484241228bc5126385e4225279b828204fc8200a1ff854b231f207ad21ed570fc3896452d814a814ae389f1c758e3bc0c6a922e05b722c3809048d7f46af01ba9a034311c0c9085b109170b6e85bb2241870063805443d8e34918cc0c470312819210b620b6e4379237991abc0d5f0376037ac0e220d8702e5232dd122e8bc602be0b1685bb218d518be062e03242e30016dcb8b64587035fd0d828d5e035801ba81c360dee02bf24e2432842dd90ffc06f246f3235781abe0deb06c381c387152172a16ec87fe05b722c3871408d5e06f581729712e8dd7435801b101c3c091743282229c17ee060103cf260a1126e094f644106ea710d070a470d235780d640d8603610e1795126120a61ec15fa16ec8c6f431c2317c0c5c0c470312a77b82c82fb983242311c31c432dd0c6a8625057b81729178c2c5a16dcb85e42d881921188e0635587b02c382bf4100111dc87fe02f489ee90d3c8d3e469fa1a850cc40cc70332819a00ce20cd7033a8333c3782859002a503f5d54b20f5a5bc4223bc118e2cd04457047f0101c8442107d0b1f5f5d05820200223b90a42863943ff0ddd5090489061c018e0150bd205e813dd215280d3c8d3e469fa1a810d428662066381994199c06680338819e40d140d270355019d40d580d0e0667898e408f8b81c03daab341146c08c704538e0810c58865402472110008840897440721224115c0f5a42830a965189c07064707235781abe0da706d71d52827b227bd138c88ae23f9063943ff0141063e487064707a35780d60070a06dd8379c16dc8b5a02d8819210c920a2f0320214c90a3c0f474443830382b4421ec6fd2225e16ec86b646b7235bd0d708d5e06af81ac00d620deb0385037580e1c0e0f037a02db90b6206484623828bc0ca08635462f82c380b948ba70afd07fe02200dea016dc8b5a02d88df2c0f6a850418f9218c40e0c8e0e4707a35781abe06b0035a0369c0db0070a06c3836ec0c908a2f048ba14c908c0051e027236de8200223b90a42b7b40eff210080a8204aa0232820f934708cd7433621988198e0665067d019d00cf404b8531c811f1148c123a11dc8521466321991198e0665033c819d44c72047c451b0231c247410010a4287fe0379237991bce8d5e06af81ac00d680d8707078c7c854b207b547ad2de35106c044507a3a13703ece094f028d047683ee036ef101d07fe044729e7813361f8c0f3d0400447729ee9152e069e469fa1a850cc406650334019a40cea0ccf023e211545c1084650407221d97ed4dc511abc070a024121ff8120c375a0324216c40c5c0b6e46f3a1bd10d6006b1070781ae063e40c6f43daa295c5f80372813900225d4f74043e400507fe03248311c145e37281ba189ee84004a7a70b5f821f838e08897468da347d1ade8662066701ac019ce0ce6070786f05aa2c10010ffc069e469fa1a854e4086620332819a05f800cde0338819d4199e07b5531c8c7c911ce8e0e563c011690820081e06af897450e1c0bf70ca107fe02240dc554f74869e469fa9c810cc4066517e0019c40cea07b5531c8c7c911ce8e0e44538357cea9c10399f241ff81b0c070618f90a9640f6a8f5a57e009c804f7427a70b5f8c7c0e38432fc16ec87fe1a9d0dbb86dd08b1e1b7d2187018740ffb47dfa1389b3f41ff86dea07de47dd81389a2341ff86de28ff645f336b79b6082179b69c22b966841ff80f04078443c301de509c4d9ba16ec87fe1b5b2213c6db4861c061d03fed1f7e84e26d0704014ee502239108c13f20ffc05951b5d01ff86d9c36b703ef2da9914b69bd616ec86e2038336ac83ff0db200fbc8fbb02710767c86a41ff86d7a0ff66d830521428e01190110e123a678e0b7645ed017c42e5413883b3e29ad6d0f0ff647dda13894d6c1389b4841ff86d1c8bcf1b4da296c09c40ffb07fb01f790b28da9a0aaa8556431c231bd0baa05e40b95085e180b016e10b7285b1083a2cb080d600c6f46e3816202aac1ff86d2a0ffb07fb01f79166e9bda16ecb690430e030e86cfc3efe63ccb66f1f77366a42710d9c56d0c085e14d68d9ac206cc79a16ec861c061d367e85f302cdc243a0635488f8e0f85f302cdc0c6a87064707a35780d600d6f06f3821780b72844e4245105b87df83eeda23421794d6cc799206c885e02ca1d9f83ff03fe81ff60eb703e201f540fe407fa07fb01f7916ec87fe059b8d92517b405f102e5237ad1bdc8d5e035801bc80d822928042f03f5d3b3eb28a04db026ec6a8884b842540f47820021ff86b20a8f01b138d8d5119c07b542820d8f41faeb437245f0b765af0818e118de8c470312831780c609dee0800b56a02002148511cc84724fb50293809202639480fa339d103e06625fe3040043ff0100808cc272d1aee03f5d0aea35e1152c83d695106361507a3a26ec6bf035f21b0987b58fb387dc138d416e96c0e8c5702e12127812de8cfa467f21988199c0ce7067326a18290ad7f50ce28ce64331033380d120cfe04f7a291825c49f6c4d428b07433a2331c34cc2dd90a08051e031c231bd0c4ad7920b748b7643ff012a00954095707a3a1ed50b848504028f02e580c708c6f462f018c03d10172a0e0c8e0f46af01ac01bcea3d60a4287fe1945056d01e8e89bb1ae40239908e48a4e131ca11600970a5a707ad212a80f3c8506051389cb83dac1ff80ce2867243310331c0d0c0689034c0351c1aac06881ad7a12a85fe087b544e386f540a08079e539722878144e0f5a422c01278274c14850ffc04b844b7a26e8148c052403cf2d6540f6a89c702820d6801eb48a274e5d05ba431ca9cc5093c0c3f02e121901150c062902c2219542ef416e909e889ef44e32315c918414850b74863943ff0d4ec1faeb28a1ab62cb0c0f6a8465025509cb44e40272b025c225bd0aec0a4e0523023990ce28662034301a241aac09ef427a22719139e0458024f015e90b8485a50315064082002d5a54ef219c608008521431cad52919ce8674433aa1988198e0665069701aa00ce00664034a820395aa60576053b822bc15ec88e74239215e5149c0469464b012e50970b2f7049f062283ff098e45fe888e65962ad6898f907b583ff026d8137c09bb025ca12e10f3c8f474254a9b1842f3017820021ff8151e085a1a62226d814b609be04dd813881ff40ffb075b81e100f8807d503f901fe81fec079e47a3ad43c6a2a1f670f7687b443ee0263917fa0239d1fae859213f6acb08433c080e44571f3783ff02f3c4f74859518248c9f07ebc1ff8163c059007ebab73d0de48de746af01ac01bd6070a07078d3f9179e0c6f431c218b8e5441ff83dda1f701a6ea56d109500cfa4331033580d1234ea5a7581f95110c0541041f211b808ca2fec3e6f05b069c7052143ff0c7c818de87b54314011950bd42dd969be8b8602e8a79a85bb249d4dcb4100111dc852144072835414ec0877024e0792119f48cfb43310331c0d0c068903350104508dc04540457011f13e6e89c6028e0253c27a41ff8697e878203c221e19a234cf0169768fa607d7b4469a5c218600ff8d11a696a85f607fbb4469a58a1d641d76d11a15bc8c1216ecb44b45e789ee90d3c8d3f4350a19880cca066803388346c0cea0ccf1a4b22c780b2034621806a187018740c3b07ed218d50e0cb40f06af28f48200223b90a428b765a3c0203914ec25a91a26a23d811ee091f16a989c81378208e75a2ba11885fcc2594056f02a7914fc34621806a1870187406365300abf7c3834100111dc852150cf0d13508f2047a02480794c4c44272057fa0239d4b28083b04538d15d15bc0a9e429c0d18063cc8fd642cd33d185bb2187018740c3b07ed2166818de8580484a8e0e85bb2a108601a861c061d83f691f9c859a02d80d03c2dc442242074c036688a87c207c734468290a26e9073416559e4c23b90c72b438459f016801fbe07f4047b818f068748b1e67932279456f1f1f82cab4348330aa2056b441458e36c1038680089e61a16acf450b2033e45085342b679320030803040145bb2187018740c3b1a02216401fb4b40f02dca16e10b5205b00241235fd0d808d5e06af81c041aec06e106ed0801d682288460212260188ee811b1300c10050de48de646af0357c1afe0dd60241216a40afc841815ff33e40f6883f3965421e9616ecb3e119f20a108512c8c3a061d819081f9c85b002dc21bc91bcc86f446af0357c0d620d7f06cb81bb01b3c06fe035c0381c162cb29f546b015a8fc2c100115bc27a73491059005bb2cf446792861c061d03f691edc8504063721c191c1e8d5e0358035fc1bce818e210c8fd64380a381d1abc06b106bf81bd1031cc79921a88deb46f7235780d6006f203608385d42742dd90ffc0ffa07fd83adc0f8807d503f901fe81fec05951991a2f3c667c859007ebab73d0de48de646f3a35781abe06b0035d035fc0dd206ec038501c441b0e0dfa07078103866d8b39203daa14100c620c6e42e80311c17d6864845df016c4147c32de0a4287fe04f3011944f3e04aa03cf226e83738a5a712c9033e94c720662023821a180d12337a07ad227180a0c0c4e04f7218a0637424dd92dc2dd90ffc07b54282018c411ae1f374637213980ba004e405f5a178427e41001101c8661433221999199e86620332833380cd00671067d0343c0cea0d0e03508cd694c78cd3a0a4287fe03daa271c669405040318812e53e6e8c6e42920187827541ff837382cd058fd079e82dd22dd90ffc07b54282018c43e6e8c6e424f017400b848baf17d7040043ff0cc94081c080e599b01f9515bc5afe0ffc05b0194fa16e1088c06f246f321bd11e8e8d5e06af81ac43dda0d7f06cb836780d70ca7a08008402507b040043ff0cbd56618331953dd29c8164f8083a13db8fd782073317843b25ce941e81001101c86614332219880cca0671033a898e4658e239a0ffc059007ebab73d0de48de646f3a1bd11abc0d5f035801ac41afe0d87070781ae063e42a5903daa3d696422893b024f11fc83ff0ca7565c6859007ebab73d0de48de646f3a35781abe06b006bf8361c1c1e2a5907ad224dd8f3c1ff8657a86620338833e865a6a7ba469fa1a8564f80665033403f5d0cea0ccf131caff482002148509708a4e04732239d103e283d0407219910cca067503ff09fb5118e07b558f921c191c1e8d5e03580379d42841ff80cc20ce7034f098e44f7432ad07ebab73d1bce86b007078c7c80f6a9fc513d2879e83ff014e465142ff44f24033991e8e8cce068f8154915bc07e54223016c03fba16e251ac1e7a0ffc329a19440fd78290a1640651404b644b7a29384f74869e469fa1a850cc406650334019c40cea0ccf5fe90cfa534b2ffb83ff0c9b064f827ba04b7a33e919fc866206670198419ce0ce664e507fe034f234fd0d4286620332819a00ce2067506678b73d37820de743daa1ac01c1ec7ca0ffc2dcf43792379d1abc06b0035d01ba40dd80e0f152c8c7c81eb487b5592d8c881152ec8ca080088ee4290a1ff8115c046e022a8c8f812de8cfa43310198419ac0ce703448203908f888360dbc028d808d81fdd43f2a27bd088005b00314020f914fc721e0800854a13dd234f90d428cc703340335c199e080e441f21100feec100111dcb22053dd21a791a7e86a15704219880cca066802328231c0cd2067506678203923e011f2080088ee44b7a33e919fc866206670198419ce0ce6131c8b34108e088ef023291f18200a1ff80954094f07a3ac8200fcaa1f742231f38820021ff863e61f8c03cf2c7e84ef205214338833e81a1e04b94527014918fac229c090485a9028b021f848bc11c113ce13a60bd261de0a08063118df07fe068da1a410cc40668034f033fc4f74157513cf879e8200216e91ffe31ad18bba1254125e0718038d01d141d1c0775077d83999092826f703bcac73c63968b1e18e4a16405dba1df20a428502075fa2ce896fc1654639012df1d7f0521442d089e0606c05b956e781df150a08d5e036b037ec0e020c2f46172bf615224891602440bc4c0ee49f4218128a2ac1dce8458050f8a350274c10010b748fff05330299c0a680720039101d381d3c0f6f07cd81ce9092826f703e4ac5f863300595181b0bfc98ca4148509fc050213758ece84772c5e110b4227807cb22b78153c8d1b43472347d0cc40cc706670339c1a4c06920673098e446ea0abf4473a241c23e42c78606c317a096f8ece82c80b73c3e644b247674100111dc8fff18afa10d0086a04360713a1c54092826f7072321654606c05b942dc2169016b42dcf113c048154f58a14215bc0a7f153d05ba431ca3ffc62828619061b039781d74075e03a1212504dee0fbe42ca8c509629a8590176e87ec93ae089e05d5607e642dca2b780b481f2118a18b73c3f6414e42bc44b7c76f414851ffe300d039801cc40e700e7b073f81c50625a84fe028101cc9124e0b3a0f2e880503e769294184b05b987ff8c4000e6aaa74176d8c4990924120a0b2ac4920b2c1cca1ffe129402dca16e162020732588cac4601cee8590176e8e7a988bac449491c3ffc1cee885a144a23ffd881c100516ec85b11428241d11abc06b0037101c041bdc0c2f45ff817290a880414154d0ade17dcb0ee828430968290a1304137430ba448f0149461d88b1e094a30f5822e0482820a040187ff8c0d80b7285b8587681cc961582dcf1cf50508612f0fff02ca8c0d80b7285a4186a839dd517e869e469fa1a810cc406650667034b80cea0696131c81cc90a1030d610328e7a829cb07987ff8c2ec0e64a6394673a19d50cc406650338833e81a1e0664161c8b73c1cf4b04f47ff814180a080e6e4737a24dc08b004b64274a279c239410c181d43ffc60480e7a42ca8c0881ffe129418230c23d606c05b942dc2c13d3de48b7647ff82abc0b200e7742d88a1414b560d5e024121b881bf607010383016a8185e9f420603a2e9c0c6a8588154d201402d88120920e884880358011d10b14653a1ffe307303992c2200a1030360892ac3a87ff810c01ceea8bf429c81a790d40866206670c0d80a100d2e034b016e50b48058202bb015e150a0861e06af18cd97fd8c124517eb039581b016e91ffe0aaf02dca16e1609e8a5702d88a1414b56107446af012090d6006d606fd81c040b540488036a030bd3e840c0758128a920172c0e6e42e1224dc2aea8bb6096d285046af037ec0e02070616ab0c2f869fa9c810ccaba4e109e303f181c83ffc1ceea8bf48479bc487ff8c0d852460e7742c82098828428fd980b2923848ba20b82c0ca381755c10010d3c8d3f4350a19880cca0668067d034180d020ccf025b2253c0954097e139a080e8413840182cd0bb750a5c0492587506f246f3a1bd11abc06b00358837ac1b8e0e0752312dcf43792379d1abc06b006f58371c0aaaa9540aad050508ed0401424a0bea40812be421bdc172a0a428639451d814700c80897e05fd84c6821e02d3824341485146c13da0a428512090d0cfa467f21988199c066106738339811ce84565aa105a40b730cfa0973040042dd219840d3c96260a429575449b8287c19f494ff19f7046e58f10521431ca14880a22048e42d7064086af06ec8290a98e459a085104ea7093b082304d8111d0aaf0617a30b90c9c2f9342d62b5a43854148510b40ade17d70bee40ea8afbe074babf004e4027ba0b5f87a853c2a891f068fa70c04734231c08caa9ae0a0806310f2e8653930ea9efa0a722fb242f4017a44f749bc242a0a7b78b5f87a850aa49c395aa728f01794029fc4f74154609801332519c86b646b7235bd0d72a8db13a3035781abe06b00359037ac1bfe070a037f0383c0e080c2f461727d0827181e115f2305b9483705b882ca86358290a9bdc5ef48b1e17c0a14085de8aedf02c80be085f062e99576e8f7a976e87ea976e8ea797bfa4b7c743c148525be2f76427f027f97b7cbdb45edc2f730fc401d941db40ed65d330521427f027f84dd620150ec91f881d0f04004477214850b7488da02810bbd110b4227817ab2227c08a0075803a9211c915bc0671467321988199c069e068f89ee8b5c416e90c72af2045f7017e00c7c0c7e07e3a2b785e8c2f4302ca816e521060c2f57428c2e978a83ce95e7a86f443588381c185e8c2e42caaddb979781fa90a7228bc179b02af90b487e020d22869243310331c0cc20ce703392d5082cd016e50b52105b46af01c045ca230ba1a368d1f4331033380cc20ce70673098e569dc23b90c72aef0428502858142e0c7707bba2b785e20a955576d8165450a0a87f5aab2e84080104004290a1e594b8c89ba13dd217a00bd2069e4350a19880cd00d06068781aa0199e27340407215043784853907bd218840b342ef507a721419032c24dc27541ee80ea00fb607dd2e998477218e55d32859e059f02cfc0b40047a047b831d80c782ee30fc40ed6976b22c785dbe26f71f6d059007e7a89e05d56b73e0de486f446af01ac41c0eacfa0ffc0fff17602130452aa885e07db289e00fc28ade0f8fa9ee90bd2069e4331033680d2206a602ff02af90ac08a7610f50521479b226e84dee0fb6526029ee90bd2069e4350a19880cd022780687834b80d500ccf02ca8ba741f9e86215d4d06f443588381c185eaddb185d040056e7a8195509a8506041b03d59101c88ae5371053902bc215e508b0188a5d1687014703a35780d6206f45d19067558a1040142090209c4cd416e50b7085b22079059550a10c2f461722fdc0c081f8817082e80903f291293dd217a40d42a7cc378504004477214855cb6a8db1523230684f042d85442f03b190ec48b1e03b4213704550a7ba469f234fd0d42a8a50663819940cd004824342819d4199e0906023e214705cb8089a422001345095048be082410060b2a2e2517142b94510bc052143b42b5540ec489ba5ca12e110803040156eb01005155e05b942dc21938091406590324241d150a08e164358035781abe0e0f035b037ec0d6a089a4fa10301d107e088e431c22e58133605040283010380ec88ec748fe024dc305084b653dd2466067d415052ff4a5544c2e2dad5225052144278a5544dee076243b4226e808581bc44330a1991199e86620332819a019f40d06034081a844f7481e2101ea8e65a64884f137b8b611163c2ddc16a28b615700c1a791a7e86620332819c40cea263908e1040156aa81e615bac05214557816e50b70864e032c8192120e8870a56e781ac01abc07da56b72383c1bf609060fa10301d0c708b960282014180f6087a94207024dc143e045808fe0b184096c91e859a105905bb106f256d6a357959f4b6145aaab7320de48d5e035a037ac0e14138c0407a5b682dca9ef90b525f2e5b5a05b942dc2a1410c9c0b5a032c835780c9086b606fd81c181c349f420359018e10d84050602412b67d0b52048a13dd21528153407e0444d234f908800cc7069385688379237991bce8d5e06af81ac01bd60dff038501bf81c1e138c0fa10784431ac2dd9155e05b942dc2a1410c9c065906af019211bf60e16470d2301d1abe06b205c302e580e0006c2030721209133605a903d521e6931101f8251c040f65ae0a27816aa881854f74869e469fa1a850cc406650334033780ce2067506678b5284c722d500473ab1e16a3416545a8ab57e155e05b94327016b120b68d5e0ddd08ee4330a19910cc406650338819d44c721e8b08f9227816aa81e6158e21e5d1428235781bf607060fa1063893a30a9d169d410010a42891f5a9904004477298e408f888e750cf25b78200224184b522d335473040e08b5052145bb226e809b8079843d0a180017fe060c060b277b947904008200a120910fc0516044d220fc104ead22106c203a0a42a955152309bdc59d0885a02140b0e50fb287984330a33190cc889ba03310331c0cca06710677034180d0a0675034081ab04c722d0b02ca823b958aa8906130b811f10fb4ac534282014180f6087a944639cb28290a2c7811be2cfd5629a14100a0c07b043d4a24dc143e04c644bf2221d512c23b90a42863953a0811f10a24098f4264a121912fca9b142d202d3813360baf02dca19010de4865106af037fc3074b225163c2ce203cc216404c2e1e6a0a4289ba16660148558aa89061629a14100a0c07b043d4a24dc143e2c61130b81f6908b02c680477298e408f888c708e105901629a14100a0c2c9813dd2cb6847721485126e0a1f0abaa60a119f48cfb4f7687dc00cc40cc7023e21a001a0e043c3b31040044772148558aa8906164ca24dc143e15754c14233e919f69eed0fb801988198e047c43400341c3b30843a043b81139101ca60c0463011040f649a380fc126170f55069e4331033e81a0c2c910dce055d52ca417a44c2e07b243d5224dc536484b6443b91fc963b281854f74869e469fa1a850cc406650334019c40cea0ccf131c86f0411ceac7812ca2762820029de1487c14850f3089ba02ca8b14d0a428504028301ec10f528937050f8b1844d428ce7433b21988199c0cfa068301a0962c419c50ce48ce643310331c199c06800683833f8098c84b644a7897e8200a203d52bc78a440281e5d20a108ee545e0a3853dbc1ff81ffc0fff03fb03fb81fde87f8039401ca41d5c0eaf03c003dfc0fa00fdb073f2b0e10a5c0491100a0482937884008290a3ff854ec89061614a13f8585e076c42812a7987ff023684dd80f1f551b0b098973c3ff858462c250ed91e295369050802cc12e787ff0236855762acc45478a9e5580a2955160ca44d5523410051ffc0fc6456f0b019163c080f043d8a569089c86b646b7a1ae51abc06b003590383c0e082b0c185f2bed5765040147ff0aeb85764851415e703f1915bc2bed53a3021f81134883f04138ad210e028e0746af01ac40d6806de044729da40a0c14ca08008ffe03ce281854f7485e8034f234fd0d4286620332819a00a0c0671033a8333c4c721bc10a038239d1ecea7b714d8820390820063103f4a21dc164e25cc48da194e95dea1c050e048d5e06af8369c1b0e0dae06ef01005155e082704130a24d54908c9a06270b578617a9e084f088d5e036b037ec3e8405060200a209c104c13ca1ffc0f574dcf255853dd423b90a428ffe058f016400fd2ab68546d8ae24185e8c2e53c109e111834079c46af03d1913740dfb038307d0854b2063547aba18a00c62093707b3a253c0a3404b6467d2198819ce0689023e2231c4f7c14851ffc07014381238191abc0d5f03580365c1b3c0e0f144e0a9640f388f5744dd024dc26f6a7ba434f21a850cc40668067d0333c096c840047ff0103810f6080e444d212a0b21c10051ffc0fc6456f0acf109822746043f014581134883f02070209c5690870247032357c0d600d8706cf0383c3efe9394552c8169017ee0f5749bda9ee9152e069e433112e686172acf91abc06ce04cb21354111c84c0435aa357c366437ac0e14a96e0802852147ff01e711374080f0207021ec082808261580830bd185c8604159221c191c1e8d5e035801ad01bd6070a06b784e312d443ff8155e2a5907aba24dc56188d5e0375037ec3e842a3a431aa19380c5006310603a3d9d172c11fc025b233e90cc4069e13dd1852835d01b800dd806f006f5837fc0e1411dd086baab390a0811b20a428ffe0380a1c091c0c870446af0357c0d6006b2035a01ae81b2e06ec06f5837d80e14071106c3836781c1e06b9152c822691eae888e449b8287c26a2899b13dd217a40d3c8d3f4350219880cca0cce067d034181a1e06a8034083438096c897e08fe01319138e0bfb031084ea861724e314ddc3ff80fb8885e043d8a569089c86b646b7a1ae51abc06b00359037ac1b8e07040617a2cb89c541001080288ee4290a16e916ec8ffe05578213c54f607dc553c03c7d0850085614aa821ec101ca95a43ce21139198c86644667a1810137406b646b7235bd0d72a8db0663819940cd00d5e06af81ac00d640fc64342819d40d420deb038501bf81b8e0704023e24e30185e8f46428e0221c09a284a902e122e583bf805ca4603a2f180c9c0554420c10f487ff021684c503c7e1ffc299d0fb904014407aa5286bfa1b050d848d5e035801ac80e020dee070d2a5b8f7a29ee90d3c8d3e469fa1a854e4086620663819940cd006710338019d4199e1bc108d30c2f54870c2e82830313831c4a56909048d7f46af01c055214a924ab3435590d5886620332833e80cc80d3f13dd1e48882eaa3b8278aa7902794a36c3bf410374b371191824121b09547286b2146d877e81c344646546ea8e61ffca8ca0904aa30400f28a50905052147ff0140810b61db2163c059025c30482436021b050d848d5f035801ac80d6a0dee070d04e304474470c290c100553eaa9ff0617a9bdd11f60c861505a16640a78125102ab211391b8c8dc7420a810f81abe06b006eb01bf81bce1f4202dc216182c041005155e059408de016e524a205ac422723779105c0d5f06e305568200a38190e0886b003590371c0d72044e4417016502ab4100553d40c2f470321c110d6006b206e381ae40aa8882e089d29d114f1a35bd0d600dc702ca0555850304e58200a113910f6082e02aa21b891b8c8dc746af0357c0d600d7f06ef0379c09048aaf0643016b0e76c10050b32053c02aaa37191b8e86e446af81ac00d620dd6037f035bc1bce07080227216e1082a043e0fa101601161c18d63c220b1b432c8b678290a24dc143e13b20cb019221ffc11870ed913bb0a43040042dd224e8093842461ffc0c8e064783ad81fdc9086424a01c051c0e870446af01ac40d640d7f037a01ae52ce42dd91ffc0fff02fa0a64117ec0c8e064783ad81fdc8740424a0219d4ad410051ffc0fff14b78a59d0f8088fb064301ce50928086704078165024a2044e444da1058105c055643712371d0dca8d5e035801ac80d680de707030365851c60c2e425e226b844743ff81ffe0eff03f721cf90928086714869d8087ff03ffc52a20eaf03c0839f910ce262842970124409048d7f549e86c1861721c051abc0d7f0b21048293a3102085bb2151014f4172a08028b7647ff8a4fd0930049907478399d09280867025e2363d0d928d5e0358035fc1ade0de74b3904014204a93886af01ac01b1e070106f729299495a12480a5c048246bfa1b051abc06b006c781c041bdc0c2f4218a90282188a435491ca408617c1665031c100111dc84550457101982ca016e50b7085b11428241d11abc06b0037101c041bdc0c2f49c50c2e8200219840d1211a7101d05b942dc21939399422b84074471c5bb41bc91bce86f446af01ac00d620deb06e38381c185ea588185d0b7644bd225ed4b6205d40b95059c094a011d5224a48b20cc406650338819d5350c16640b7285a920b708e653e71e41820021a791a7e86a15390219880cca06680233019c40cea0ccf13e7080e82d8016502dc4231823e41bc90de88d5e03588381d3c241ad90d728d5e035901c113c241209513840de1a1e868843310331c19ce06724e6b0401421c010e444d42dd90ca0863645ff018c02e541c051c0c8d5e035801c281c1e1e8c0c910fff073baa2b1154414850a249d2a0a42869e469fa1a85515486620332819a009200671033a8333d3e9c9ee94ef09ede4eb89eea0a0c13ca11dc8d3f53902199408c8465e1afe86c14361235780d6006b20380837b81c3485a608028516043f02269088c04c037090fff143f089e039e4100508247df611dc86614332219880cca0671033a87da84c72047c4473a239908aa08ce4b2906614f80a19880ce27daa1abc1c060b2a2628113b83c6940c2a7a90b50a8718338834b84d428579433aa78482bb4100516ec8aaf02ca898a044ee0f1a5030aa1340b7085b942d8841d10d600dee086a010f84e8c044e44138a1411abc06ee0380830b9185e860005ff816b10c9085ca428b030593b7c35fc0e1425ae090506f2437a27f751abc06b1035a037ac0e140e070f7b088e913c0ea6884321f911c0e859502d827718290a1ff81ffe0ffb072d01d700f8a0fe607fb01d050b2a281b07ebaa09c0fca85b013f8016e10f24a7a503cf226e918d423b915bc05410e422154511de0d1b468fa1988199c0ce7067327ed8290a1ff80a72280f03f2a2b78390885524248011581a3e9c3011cf040143ff016c04fe005b843c921bd143ee86b1035c010481134844607a3a56d123d09e260ffc0ffe07ff83fbd09c439fa0ffc0fff03e2a138839cc1ff81ffe071442710e5a8fbe064882231ed682d8016e1085c87de11dc87fe131c841e511ce89060483812104e92048247eba35fd0d848d5e035901bc81c349efa4b2c13ba08008521441d8107811cc8a4e131ca47a025c410014f9c110d101d25c61e5d042e235308ee52d4a59a8334029d882f414e80a721bdd53a8215d40cc42723433881a65221a8cc7033a263982c9016e50b7085a8250d05ba42f4017a42e1410010d3c8d3f4350a19880cca06680338819d4199e26394b710d5e4ec906f252fa8de782c909e94ff042b782d7e9e3a0de48de646af0357c1afe0d870241216a40a2c087f045f891785bb21bc91bcc8d5e06af835fc1bd60dd6024121729117e05a922d70ade0f0aa7bd11a3e9c30433d0521426e0901022d41542122c16b21bd6070a23230b764617a30b90c000bff060b818280c909ed70b95040e2fd1069e469fa19880cca0671033a898e531141ac40de816e20e14870c46af01ac40d9c0d9b21d509af04d3830b9132c9f820e0507014ebb1e534d391e5d100a078a4089c8595209f0604185d05ba45bfa7178290a4e3d0cc29f0143310247c0ce211c60b4c121a08008661245f05ba434a01a600d3c05c242baa723821e01485092004564e7b0b76435b21ae51abc06b24e7104004477221dc087840660b4c08e74243219c9198e33be1bd6070a038211c9931c88e7824e021dc262c19648464116008e492ed13ad051e4e330694538f06958697234bd0cc40cc70673819c938d42b1c0ac82afa0b7485d902ed0b07834f234fd0cc406650338819d44c72239a0a64885e204705ba431ca1ff81ffc0fff02e0018600c32061a061b030dc18f40c7b072d839780ebc0f0e07c781f601fd407fc05bd02dec1ff487f843a121980092804e202ba09bbc1f7c8594042f04874237805b8483305b9842b010a040749b981dbc85084dd70432233f0b3a0f2e84a50259a885b224b05215371214084c503c9a4d688ade054d82a580fcca6cd433923399198e0cce069781a944d9e87fe0283014100bd48f5b534a87b6917a899843f649b2c0b607b4e080087fe135c2339d0ce8867543310331c0cca06a40345019900bd48504028301ed91eb6a689134d880e8282014180f6ca6a11eb70400531403c9910b426874282014180f6c8f5b534a89a6c4d428674433aa331c0cca068a033209a24407423b94c7208e7447321154118e11f2127608ae04eba239d1a1e91964c7304004338a19c90cc40cc7033081a240d1026890407224ec115c275e08ca04aa13dd20140f2e898dc4cbe8ac6117a81fb10a722664133ca98e519ce8662069726618200223b911ce88e6422b09998101c86614663219910cc40cc703328346c1a340675054f211f13ed42a1e08ca25950f6d06724663834bc0af085a43f03040043f3299450ce28ce64331033380cc20d1f0407215044c3c0a9e429ca3bc820029910101c85411323298e519ce8662068d82a790a72901611cc84654c7508ee4332219940cea26390473298ec08f88906090508c7100507b6847728364290c29d8480a88af057b234bd198e067212d4823b90a4288af0473a2bd9123e1c311a5d0a0f02171e4082002198419ce080e44772867811ce845508f90400440724e3c0a820a9e429c816483f6498304c22113a14fe08ce058322d6cf80c164840fc86f246af035fc81941ad90d708d5e0358835fc0de8048242d4816482dcc1485136e75ae16ec8c3b12ed8fda843b880e8617a38190e0886b0035901b240d72042e220f0d5e0358037ac0d92042e222d07fe07ff81c510ae8396a1abe376a1ffc0fff073f23d191ece895f028f027e90db08d5e06c7810b84bd4100516ec8498024c897782c90b1a8290a3ff80cd40d070349034e808229d9852e8056287ff1d688457828985a7c11503dde96a60a428ffe034f26fc10cc40a263ad1052144dd258782472198833c412f8269414850d3c8d3f4331019940ce206750473a247c82d4239d115e203a111c7f76080290db0889a209c4bbc2dd90bc20bc7185d05b842dca16c4839435fd1abc96663f141486111c226a080085ba4673a19d50cc40665067d019901a7e04b84deaa589822721650827c7da823e41bc80e0212250b730d5f1b5d05b03dc90506028207a68200216e90ce28ce64331033380cc2069e067f1fb8884505c282ca138a92bf895e50eaa077e03df01f380fe00fea4551050903a601dd80f700f8607c7a2a88200223b90b74a3eb45630955d080a0406044f0227c08a0075803ac83ae808e48671467321988199c069e067f0347c097095750dea81d290b84895605dd83a590aa08a06029c88bd4753c10010b74a4f445330299c0a6805c1074f03dbc1f3607d207d303eb8080805be02a82346d0d1c8d1e468fa1a410cc40cc70332833380cd00ce7067b81a000d080d4e06ab0341c0d240d170673033fc097084b94aba81ea14a4e84c204c3025f90ac29b9f02d224f68477214850ffc25181280210f0130e047c448f8942c11cc8c0f02460231c1234940611dc8521431ca2fec098806405285811f1092008e7422b01f310a0c8bd611dc8521431ca247c147608e642942231c09180ca60268095e847721485131e85614292814480b4808e6423e2231c1ebc8a063f0304004477216e9487e24d0424a824b80eea0efb040382df809728cfa467da33f919fe86620663833380cd00ce703460341c19cc06901269811f13ed40a8702a8a15410ab80aba131d0521421e01448262c23b90b748639522f89300497a8877024e012e519f68cc7068382639098a8bee028522a8831ca31fc1fbc8aa2080088ee431ca92690a1407c1023c823d841cc20cb5252015410a74053902ae02ae848d0a2f40331012e10cc20ce7034f0203912ae411e494204b84deaa45a867d233ed0cc40cc70f71a341c17f441a2080085ba431ca8aa10bec0bee03ad016f04914a45a025c233e90cc406610673890104074100148d0866203308339c101ca47646732333819fc0d1f025c255d40aa084aa03d6214e40f688a06117a87ea8200223b90a42a19e023e210f00a24049004c7a23991a0e883a0663833ec25c433780ce20d06068d815450aa08aba029c88e784c7c23b90b748639450b817e51544100111dc852142dd218e51776041e106a820390b8490410330a33190cc88bee02fc81988198e06650338834181a3406750543a7da808f8843c41ad05ba431ca3ffc0b800c7a063d81d780ff8074251fd090a50cc40cfa025ca55d4126c0f5b4283080503f901e5d02caa30382002198419ce080e520209040097095750ada0253809540f5b43d221ed9140c0c1a02230147809b486d146af01b701bf607010f6d8532867f233fd199c0668067301a403782055043db214e40a0822f50fd904004477214851076041e025c233f9199c0ce610cf23cb853b012703dbc04b943f6233e919fc866206670198419ce0ce60de081ed90a088bd60b74863951dda2dfc0b800c7a063d83ae80ebc07fc03f322b7847b691ce4f07247e068dc100111dc852151e4815451a368d1f434821988199c066803308339c19cc0cff106e080e823e21240473410010a82080e4330a19880b2a0cfa068d855d40aa48f5b429c8141840ca1fb2080085ba519808e4447328cfa467da33f919fe86620663833380cd00661066f8341c19cc069011cd22b783f66855248e701254125c053911cf013190abc13160a428525050f8144915743bd91a1410010b7484b8425ca55d437aa0496024e236f8200223b90a4285ba45330299c0a680f6f07cd83e590aa08ade068da1a391a3e866206638333819ce0d2603490339846ea047c421e01240157e848511cf08ee4290a247c11cc848c048d85668200214850b74863951a122b783f869e0905f702fbc0bf005f9031f018e84694841e0407219850cc886620332833780ce20d06068d81a700cea0552429c88d3d087820d8209b052147ff08cfd131e8512169f040042a8a346d0cc4066106930203908382b3a1eee0fc703f0a02e8200216e90c728bbb020f0203941aa066142e12198817dc05f807e3a1a4415bc1582080088ee42dd21014080c089f022801d600ea48472456f019c519cc8662066701a7819fc0d1f025c26f540aa28bbb0b850400447721ff81ffe22a8421a810d810dc086f0713a1c540e320e3e0390839380e54072c4403011e04552885a1156a2ec853f855182dc216e50b641074424121ac009100514036a036bc329c85324277213e4272c1669032c148519f68cfe46638333819be0d07067322d48290a16e90b2a22bd433101a100d3c05c2516588b4519f68cfe467fa331c199c0668066f8341c19cc069002a8215450a72055c04c7a1494143e8aba0970957504ab038ed0e3c8506402b05ba453f02eec0a800bb703922267c0b600e3a42dc23068088c06f24f9c8adb867d01a442aea0e3b428307e053cba05a402dc216c040ca0724439322b780a722afe08b4239e17f4093a0deaa462c4c747e20717482fc41cc22a4020722818200214850d3c8d3e469fa83550cc40cc70332810a80ce20cfa068301a280d0204b84ada010781074097e02a8215450a72055c055d0263d0a4a08e610f808a14433a80ba0ffc0fff077f03e79051c1ff844dc8b3b077f03df81f3c0fdf03f921f850b2a05b002dc21bc90de88d5e0358837ac0e140e0742d3040151298832c44ba884f1132210280b2a211d1052220c87ff83b5c0ecc073243a201da50b2a89520b74855242a8a14e80b849ee345dd8198819f412e243ee40f60ffc0fff10f8a213c10b41bc44330a19910cc40665067d034180d022212457781654423a2231076b81d801d9e0edb03b721cc90e880769503887974402805b842dca12090b6405aa2511219f105201ff81ffe211f10b9088094440074003a0a14203cba20140f9da16e5090485b2412107fe096483fd80a1012d708bb016e10b72848242d9016a88464484d12dc862023f921e20200a847443fca0a402050847c42e42202481f21bc90de88d5e0358835fc0d7083a60ffc0fff039e24b243f2c3ffc1dae0edb039921d100ed4a07e437921bd11abc06b106bf81ae081bc87b901742ce80b341daa0800a167467d233f90cc40cce03308339c0d120ce60407216550efc87800b241daa166c464e080088ee4290a16e9433a9fc510cf011f1120c049004732239d08c4083b04538115808aa0550429c014e80b848baf10cf8100516ec85b002dc21bc91bcc86f446f5235781abe06b10359035fc0dd80deb0385037581c0e0dbe10d1086944360853605378b1782412100516ec87fe045303ad80eb8875442c0217290ba046461e9e92b5450307ae82d082d1815fc1fa20814100625e814860802a11d02d8016e10de486f446af01ac41afe0dcf0376037ac0e1406b8070388630081485e60802852145bb23ffc0a6c0a6e0537839d91d9e8ad7458b22c5d41f08446031401188095407a0428d09ef83ff0847c42e60ed7076d885a43b7485b90ffc0fff07f324b2439f41ff81ffe216803a001d0521a8464610b640de0800852142dd218e52aea1bd5025c212e5373805c24254824d81776095705dd017700aa0880e429c014e40ab80aba0330a33190cc8866206638199419bc0671068301ab80d0206ac04bf0263d0a4a0526029101448144c045a03202239c0ca2065645ad016540b7086f246f321bd11abc0d5f0358835fc0dd8070a06d701ae0423a040147ff88484424a881b423d0fff108b21cf925bc3b5e1d1e0eff422d0fff1040873183ff03ffc1dde07b903e2a1ce525921d9a08028b764241283c94210849a078381d811df4850803ba21921188e045c09e107fe108083b6c0edc8ecf03b5281c4f6ac1ff81ffe20f8042d81d000e828e7a4737a1410f6ac100516ec8536053783d7d11ac2c5e1ffe20ed1074a39d921723b3e1ffe0e6743b02142087141ff81ffe10374135040042dd2346d0d2086620334019840d3c0cff0de21fb8825c220e811cc891f41af045a26f9049008f90512131f0400434f21a850cc40668067d0333c3788080e424e04b98200216e910b4055242a8a14e83dc68662067d012e11776041e3bfb07fe07ff87f0d109e085a021606f110cc2866443310199419f40d0603408829d0b2c0ed703b303b6c0edc873243a201d801d9e81e20802a0a4020520a0840b040183f9239ed25923b5a0ffc0fff104701cc40e72073e03a001d053de607324fc0a7ced40281e5d02d88120920e890d2224b07fe1040882251fcc92c91daf07fe104201f140edc850822fb12c903b303b6d03c41ff80eb892c90e8905b842d8816e10b7285a80fe9906682ca84b2440e21e5d100a07e0520cc16e20a428504028301d911d8e8937050f825b9129e11fc44bf02fe826347974402805b942d484828200223b90a4285ba43ff03ff81ffe2002101703cbc1dcc071c03ce21cd50f3c8f3e03cca125009c40660056f05afc3f668d1b468fa1a410cc40cce03340339c19ee0d26034f0339819fe1e480fc6a6f043de8891f04732239d118c091b024602039103e096f44af22eec0bb815a20a4287fe07ff03ffc13741fc3039283a981dee0f9707e701f880f780fc643f201cf10fca84940271019803fec8a570fe227f140f629e5d40150d7f4360a1b091abc06b0035901c040e0c0dee070d118082ca87b910b627f3208028d7f46af01ad83e70226e0a428ffe0ffe226e83f861f311f8d07fe07ff03ffc0f38873542ba079e8ffa01c70fd7414850ffc0ffe07ff826e83f860725075303bdc1f2e0fce03f101ef01f8c87e4039e21f953f889fc50fe907b182dc216e50b627f5a0de486f446af01ac41afe06b8097b848282d4816a03f0e966e0c9105040f2e87f200a648a3e02ca816e520e886b00318994e836e236ed3cb41b7a3d9e6e723f101da6080085ba456f05afc3f668d1b4348219880cd0069e067f86f54097084b942e12127084541001272a11ce101d051e03189b8783ff03ff81ffe0f2f077301e710e6a879e479f01e651e760ade0b5f87e353c2a8d1b468fa1a410cc40cce03340339c0d3c0ce6067f86f043c90079543ca214100c620595028f1b878fc407628c1422fe8c444124088741b7029941658964c1f880f78120a210c0b764557909486af8d9e8f2e816542dcc1005111e0826122f0a2f0a650532436e236e91abc0d5f06bf81c38090485aa0ca106754cf50339d0cea86620332833e81a7e79220a42891f023208e68338a33990cc40cce033081a7819fc792208028421021004fc85bb22ce80b7086f246f32379d0de88d5e06af81ac00d620deb06ff81c280dfc0e0f0ca72381c21a806384fa1018513c2285e2060b81729188c192216ec8aaf21a307fe07ff819800e82885b0edd0b3a3da909673de30d5e1b9f0412113507fe07ad21ed51fae863106271ca083ff03ffc3e580741456f873c83ff015d00ae01f960ffc0fff039a215d03c941ff81ffe07f242ba0e7b8697276d8697c1ff81ffe085a0b5f878551a368d1f434821988199c06680337034980d3c0d4e0673033fc3c901e1f022201599159e85400c110661433321988199c0d2e034b1b8885078f1a8477214850cc286644331019940ce20675023e2124008aa11c621a8138c185d0ade3d430fff0284073287ff8283c39a4104523bc19ca0b7486614667a19880cd00cfa03508522c37aa170a0b2a78d2080085ba433081a7823fa203a115e0877024e11c085bb230b90c2c8b9f3bf911ca1c2f0c1a15b5059a0f2e85b88f2e816542dc42168373e8cfa467f21988199c0661067383398de0c35781b1e700e0e148e1746af01ac01b1e0dee22270d5e0db905960edd0b7642e802e7c328417c83ae605f23bf30b7645df0c1b86f581b28889c1c291c2e8d5e03580363c0e0c0dee0637a7a0031c42abc0d7806ee0379011d93d442dba0c7098b2062305ca857d85ac8200223b90a42885a028105afc3c2a8d1b43472347d0d2086620663833380cd00ce7067b01a4819cc0cff0f28847c864d0638822b08e7830aa1938de9437ad1bdc8d5e035801b701c2e0532464d864885bb225ed3cde25ea16ec86bc435f235f91abc06b10359037ac0d94070904bda25e918de863842f2817582e542dd90d788d7e46af01ac81bd6070902e52189431c433190ccc8cc7066701a640d2c6ea220b81af20de48de7437a235780d6006b106f581c281c1e0e072301052144ff9bbb82480239911ce8454022a81214120e080e441d1e318200214850b7495b40a45813703c2e203a08cc203a17ce11600884a35781bd611164364a1b290d6006b1070301c208c0418c40b709097329d052142dd212e112de89ba049fa14e81736158a0d6c8d6f435ca35780d6006b206f581c281c1e0704230104004290a15040acc841c041b812e1149c239a0972893e0b8511cc38e1054002a09dfd8332869585bb232b80bc4183a08008402024e071c1232a12e60800869e4350a19880cd00d1b066782039239805410ecb8761891784008e4685c2855783278603c15c488f41ff81ffc1d964547877153b848deb437b237b91abc0d5f0358035980d6c0d8f036e036fc0de406b503608385c12ec9011095a877790fdc85741fcd07fe0ee3a15c00ae80ff60557812093b969dc90299221ec121e09160517810690c90853e42cd016c45b7470ed3af6100609ac70ee0cc2203a0ffc0ffe3a591dbe4ed8076a80ffc1dbf45f38ff68e3a0b7683ff03ff81fdc0fef43e001fb83aae915b223d06620663819840d1c138f08e59c7083ff03f993aa2866006f5a4704ec0437ad1bdc8d5e035801ad80db806c1070b81139202212b520650deb46f7235780d6006f2070b8404482b46f80290c4e3c2a8c75dd3af41d7e0ec2a37ad1bdc8d5e035801ad80db806f203608385c089c9011095a8760081942dd90ffc05ca486d817b83ef416840b442dbe0ffc0ff642fa0fbb8423888e83ff015d015cc1f7a0ffc0ffe07f7a17d03ee4100516ec84ba0eaea17e83aca861208ad9030833e01a14095c13460d22069c05a7856285bb22abc17b605ca46f5a35781bf604a1180d1d3c46af037ac0e1410110ea701ff81ffc0fee086d8fef86c38917827289df83ff01fc421b63f9a16ec9d4638e904014407820bc111c8917451f90748200a2dd90ffc0bf607fb215d00c2c8704435901ae481841ff81ffc06b6035e036180db806f2038081c140e0c0e1b0e9523fd91fdc866002ba108685f38fef865b86488200a2dd90ffc0ffe05f381cb01d6e078403e281f541fcc0fef4e3ca241839ee07de4e7622c78197e0bdb0e7fa17290a520516024482458145e06f646f724159112e8b6e46af81ac00ae0080f035a81b481b340e170447225fc21d819220ffc1c9f0e4701db93952859002d48fd7845b847685bb22b980bdc044e42e5212281bdc86b0070b840440b2816e6080084014290a2dd90ffc0cbf05ed817290dec8dee46f7a357c0d6006b1035a81b480db20d9a070b81b54391c076e4e4d0727c112e844e42b7015c00fca9c840e58814c90a280516048b028bc1eb484e404bf81921101e040e044722039203e84d84330a247c195c06590331027d816dc867103daa1668118e0fd7422c0471829487290128c1ca70637272a50b520c9a189f1ca508030c470c91040142da820bc48bc19600c6410740328064882ca8c6e820b040185b7231b9196c06240c91052143ff0140413fe0f5a43daa14500a648a3e083a019210c481942167471c60d3c86a14331019a01a360ccf38e10b1b42c721648577414850a82042902a8a346d1a3e866206670339c19cc12f420f30b76424121b050d600dee05ed85ca8324216c465bc63f4200c1001101c938f2cf5087e09991c4c030aa717812f68d8f4364270091abc0d5f06bf8365c1b3c0482426012e08200a2abc38a0048244078128410f60c0746fda1bf91abc0d5f035a035b8e1942abc1afe8d5e06fd911785bb21c051c0c870446af01ac00d6406b406bf837ac0d9206b902412172912f484b20447021ec44bc70dce1643399199c347e385a0532428b070b920b8363e111c225e0cc446f6199c339a128e25ee094225ee09426fde08028b76455787008085c097b44bd270511abc06b406f581729101e04160304812c0111c089746b721ae51abe06b2037f01c10de5c100516ec8aaf035b037ec0e020c070407810580c2a8897430601824111c85ca435aa357c37b425184bdc2dd9155e0d8f436421b251abc0d5f0358037ac0dfc0e0637e70dbb435801b24085c25ee180e05ca430486158200214850d3c8d3f4350a19880cca066806830346c0d020ccf054f21504101c88770264a1321136e25fa0b7487fe02e1217a90d3c86620d490476445b04828290a26e8127412e6155e0e0e4707a357c0d6006fe07030301c30ac14c90a28120a0a428ffe07aba1400dd0c10010858425a233616ea11dc8521442d06eec08f888c725e704004290a124011cc88e7423281150407414852ac28490022a88e78384863885bb21c040e0c0c6f431c232b8174c18560aea2c1e0d8297730358037b8ca5c35781bd643521ffc17a11eaf18b10a430ffe0ad68f578290a26e8097284b8449d012708fe42dd9155e06e606e7837ac155c0ad642a285ca827306979120c05160dbb215d0dc1c15d82bcc14c92dc4653a089c8827132d1a4045bb21bc90de88d5e0358837ac1c0e05ca486a0182461741108119e68e208008401447723ff81efe0fdb0bd0a66b50a541b39097401db126f6059009eda1fa50c5c1b3e06172319c21a88deb437b235781abe06b6037501c4811348cb7422002d6816cc0fc6420701050104c0ade0d35816050b481a3c44ab06d21118e0465203305214d1c219880ce20cfa0d5ca12e112de84e80527047087ff01830182e0f464d358fc68200216e916ec8ffe02b7015c4183e061207e3269ac361c8d5e06f581c280b9497b405d781038362e080e42a0812a812de849e02e1234f91a7e8cc703328335c0cea101542210233c41f419850cc88ccf4331019940cd006a2035601a84bb4c35980d6c0d86037701c140e0c1ace0d77010011ffc040e0407219850cc886620332819d4202a850803b621640118e07e9445f818b8122e863542d20187825cc9ab9429d11fc8200220d8080404aa0d6e8225d1ffc050803b62164008ca07e9445f818b8122e9aa9457d06358200a2abc10b60826048ba2d5d0c5c0cb7431aa389915ee06b006bb8376c08d8163208008ffe05ad032bc0c6a861e0627a6a890a100402025501db108ca08bf048ba1690357286620673868e1088440560a4286394338833e81ab404b844b7a2938149e0a460292011c1192e09ce0320249ec27a4110008921a38420d21988126c0cfa12df0400430f0313d351e8440022481038117e080e448ba19850b480afa0331068f108348cfa04ab024d84b7c100108028521431ca225d081c082604072245d0cc2866442d2019880cca12e6467d035680d58053a0320247f00a2204b845278c978200a2dd908420422026d21b491b4c8d5f035801bd81bee0bce0b950521426e0253c0a3404b8467d2198819ce0680034204055097c0887099d052147ff0693034940fdb0bd0a64f81e8c84dc04a7812e119f48cfb43310331c0d3c0d5606a3177587ff03dfd0ae81a4220b716bf101d105b46af01bc80b708caf32a10d5e0379016c42dc4417036e4653918b6172a0b74925f0cfd25f9c918410010cc20cd6040721504869c100108028ffe0284014100ed88f6742c801fa50c5c19db46af01ad81b0c06ce038081c1833c286f646f72357c0d600712036083668087c04cc44cd21301126c099b0306032dd0c2c8b5a05b3015b81f8c848242070209c105e0906048ba225d0b4804400cfd2150012ac096f467d219880cc20cd604072119441f410010b748639492f85f9c0b8499e94331033e825cc896f42fe012a80c80880e435621994332410010ffc0661069303538101c860802a0856885bb243500c2a86354304818942e5435fc1b2e0deb06fb01c4421a8043e0ce7a1ac01b3e0e060cc884cc8200a2dd90ffc0ffe0707818d50c4a05ca45d7818240c2a8cb7438121c1116b40b6606af81ac81f8c848246cf01ae415bc1394426621301104e099b044ba1100134c125f05e7229f8991c64ad0ca219514483021f80a2c19840cce235781b2e19a04358018b8ca74367c1b7604cc4cc18532836701b700e0207060266214c932968a3f06f7213010d60366a0c2a860c0981047648bd01af11af6889746af01ac01b2e0dbb02602269c29942ffccbcc28fc26042dd90d788d7e46af01ac81bd6070902e52316c637c14850c728ffe0317062ec329c86b006cd0367c1b760532428c828fc147c0f46426003d9d09b8099644a7824d809708cfa4bda219881bd68ce7034001a101aac0d5e080aa12f8099c8640435e011040a2218ff09b3076c83170553cca743578383437b81c1e10d418df10d40637a32b830ac2dd9090486c14358037b821a80c6f46570316c22de1856133660fe10fc0516022e0216c08ec86bc46bd235781abe070a06c38245d16ac1922094c266a1b3c8d5f06bd1900889c848287ff063600ed899110c8da2f7820b8648a1afc86b20e1307060c3a218e11bdc8c4603580385c324462ec0c908a2e0300064511abc043e31f906bc0367063fcab5421f80a2c12e84c79063f11abc06bc036701c140e0c18ff09ca218000c2406384627a117010b611da080288270417847685bb2365c1bd6070a042d843500b9486484300063a0c5942ffc17bc18dd46af0365c0e14085b0324231180c708e0e4707a357c0d600d9e06b78381809988897430aa135426042dd90d9c070609ca2175831c43ff80b2007e94c60a14583198870a4c5da357817bc062503830638832421800188e0b5603282386d0e1c8d5e06af837ac1c1c4bca315e18bb03242311c314e955021a90b7643852385d1abc06b00383037b821a805ca462f8c6f826e0253c25c42f780c4a06384383235780e1406484623018e120b81c1a080085ba47ff033e919fe86620334019840d3c0d470348017090a800a9f429c029d80a72080e43f4a255c0bbc8628086a018940c6a8e0e46af81be4094c2eba0a4285ba450f826e8126e15754c14247dd19fe887702af019a02fce069002e121500819c22ec23b410388fe4216c23ac1ac070bc43500a100638462305f2c32443ff80b2007e9486a018940c708635452b814100c500f674c292198819f4157503ce212090d8486b2070d061380c908649309b054004ab02a7d12de8538049b0bae82dd21a781a8e12740b8509362ad5052142dd212e512de852408fe22558115c05c2434f219881a1e06a8031084ec85bb23ff817ee182803ce22ffc0c0018274297012091afe86c14361235780d6006b20383037b81c3410d40637a172918b6192224e6148617fe06000aa8016e916ec8ffe02e522ebc182c043e0bef21100088c0482420703f191afe86c0436122b781abc0d5f035901b700e0c06d20389038680c9097b40328828fc2ff60532426501361129c05e504b7a32dd093c0b5a02e12497cbf3c10010b748ffe086a0316c0c6a8504065ba18781ece8b5a092f85f9c0b84849e04b7a2e79095406a248fc080e820021a790d42866203340346c199e103342a0880e87ff05f600ed8905b46af01ad8bba42c7c21a80c5f0be5819212f948a3f052b8132818de84d9438323578368c44fc70d410010b748ffe032421944147e17b40241235fd0d808d5e06af81b700da40532426d21410129c0f674bd6a25bd08ca4ffe19f48cfb43310331c0d3c0d5606a316e18290a16e912de84b8424f029180b848d3e466381a280d54062c13df0ffe0ad681db1124c16ae42b7015c415ce0fc643ee25ad02aea079c4b5f855f11a36868e43310331c19ce0d26034f035581ab60cdb0349035182eac176d07a3210f82eea0cbe0aa805d9d145c105c0380812090d8486b2070d019210c185b022ee6120a10b6225e0d8286c2435801ac81bdc0e1a2dc30521426e012e5127645aa1bd6070a2dc3085b0bb224170367414851ffc099a4266224d8097284dc07a3241700d6c0701044ba13542aa05b0211dc8906043f0145808f8885b0290a16e90c728ffe065f05c902dfe8604060f852dc0b84948b02a003d190c18172e044ba1ad91adc8d5e06af81c281b3c064844cd21924126c0640425ca25bd0b5c0a3b052782ee832b418e5088004d502b4213310b5c06ce4320235780c92412a080085ba47ff837ad0dec8d5e06af835980d6c0d86036701b700d6a089742070203910f408360447222d8122e85a40b82a2fdc0ac48538029d010690b84893604ab896f87ff026690998893604d385b944b7c10011ffc16e44380a1c091c0e870446af0357c0d6206b206cb81c281b3c06de035c85b84133484cc444ba24d80980840e04b7a269c101c84aa2cd916d20b7096c083580dbb82dd22dd90c728bf705ff818000b94864845d7819440b848640424f014e8187c2e7a0b748b7647ff81c291abc0d860207021e8116c091742d205b0117ee0bff02b1217290a740baf0b8510d40c2b05ba4330a333d0cc40668068d81a840aa48551429d015002e1433e919fe86620334019840d2055f22cd416794b54a404510b6448e25d095f00b500510d0e0886b2035c8216c8c3c203c200c216c226a0b7647ff059f4089c86b646b7235781abe070a06cf05a300f3891c845bb22ef8183c05ca42e91394820021485143e09ba049b855d519f48cfb43310331c0cc20d070407221dc2cf81326273e8bf7086a0c2f853b0552882da35780d6c040047ff056c8081c079c4407255d521d619861c3486b20d850f67450385328b1e8592010b6052142dd218e51ffc105b46af01ad8089c843a0ad901e71143e09ba049b855d519f48cfb48fba1988198e04a8034201a781aac0d070ae2a132517f60bfa0320218142e1457c010b6112146af04350b21411187a341c282022087b061724858227416e91ffc06040af7224182be0161e0aba856d0296e079c47a3221f818340fc6486a0535c0b84869e43310346c272a07dc4433011390d6c86b946af01ac80e140704298d08ee45bb233e919fe866203340339c0d080690023e257e80b948b7647ff0216c10f608b6022721ad91adc86b946af0357c0d64070a06b381c10202212e84afe03f19232285d102e9041a89ca919d8234083e8290a3ff8182c060a07a323f1909b804a8044301470268c37ad1abc4b8a0a428ffe0adba33e919f6866206638339c0d000684034f035581a0e15b103ce2287c137409370aa8023b90a4285ba45bb23ff82b8e05c245cb02fe80b9484c64264a182812fc843c07e3212a0110c04d1428e047c84ab8216c0a428639482da35780d6c089b422721100087411f74264a134517f60a3a0c810ffe0aba856c43ce4148509b8458610b6408210b6043e02272417035b410010a4285ba47ff023682a661572428801154092008e74338a19c919cc86620663833380cc2069e033501a2019fc0d1f0aba81e712af815694ac1820392aa014b702e122ebc2916095707a3225bd183409360aa683f19272a1f720b74893b0a85021d809d885c242e70411820023ff80adc0571057383f1924ac1f720a4289ba049b84b987ff04f9828e014fa03ce255842aca55a60d641ae6087c266a2aa00cbe086a04174617416e92aba05c24aa814b78477214851a7e94da29e70ffe05d78522c1e8c8c1a07e32550512ae096f449b0554429701f722a9a8dee435801b0424142dd90b94903605ff810f820ba0c2f452d040451334870a46af06ce87ff052a00fb8848246bfa1b050d848d5e035801ac80e020dee070d040d8a63410010a4285ba45bb23ff8120c049109f301e7110fc05160a380519d295214c503ee240d829c814f30a7d052dc0b848baf02e522ffc2a14080e4330a19910cc406650338819d4202a891f0473a11600fd28b26065f04dec617c1485127608ae025ca25bd149c052404ab0239d0ce2867243310331c0d0c068804e384e98290a33e919fc93e8433103338115c4dfe08008521434f234fd0d4286620332819a00ce20675066784055101c891f045708e78200223b90a4285ba420104fa0296e14d702e1234fd280e8665048f919785bb23ff8175e09570a458172912de8f4645ff824d8272886ce46cf235781abe070a0381040449c6410010a428ffe0a572100827d014b709f9812e109b80f46460d03f1915bc502e0a428b7647ff02e58093c05ca425ca305809b83d1a16ec94750a5401729172c5222284a4e220800852147ff052510cc40661067382039202a88ae09c3a247c15bc08e747e32339918340cce07a3233f8a45c3ff819f40d1b0a4583d1918340fc6456f015002a8c148509b804a9097104004290a16e91ffc13fd42e122b780d3c86a147e3219880cd00c1a067d0333c1e8c880e426e024ec25cc3ff8175e060a09fea2b787e3410011ffc056e02b882b9c1f8c87dc4a0584e1ca084100516ec8ffe0a24a40450e148e174386235780d6006b1035b01b381bdc0d9b02272226910bc07dc441384e51132c8bff026021729088c0baf07e322b7828164ff628841388022721ae50d640704086a0c2e8200a3ff8284a10d4061721c050e04870446af0357c0d640d9706fb01c280e220d8706cf01ae410bc089a43ee21100081c082604138245d132c84c044d393228200210051ffc0deb46f7235780d6006b60367036681134885e03ee21038104e09964260211181f8c8ade0a0584ff5101c85400330a419c2a8c148523988d1b49ef8d1f834f234fd0cc406650338819d411cc88c6202b093b024f10918200216e9270e080e4330a333d0cc40668068d81a84929c16e91ffc09570254017091e8c869e460d019881f8c8d1b272b0400498d05218290a26e8126e1393425ca33e919fc866206670339c19cc4bd60800852147ff04e2021a80c2e4617a181017ee13ba442d02158085007dc440724e290cc286e246e3a19881abc06b0068301c281ade138c022723d190874087e026e01e71143e4e5a0a428ffe09cf811390d6c8d6f46af01ac00e140e0f08c884e3023008fc647a32141009b80f67428d0253c09708cfa43310339c0d081015444384d18290a3ff80874087e03ce2287c1374093708c604b9849b84c9856f11cc828b099a8290a287c1374093726cd040042148215c4074479c0c181922217c2dda174e172a224437ae0a4288ae053b015491a368d1f43310333819ce0ce6080aa247c473c1c050e048e064382235781abe06b0035901ad00d740d970376037ac1bec070a03888361c1b3c0e0f035c84d4485d410010a4284b9467d233ed19fc86620663833380cc20ce7034301a2019cc080e480aa22b8123e04e942382231c4e3c3ff8109e042e078fa21780fb890d40979214a814ae05040200a2dd90ffc0ffe040781038082408260413811b0122e889a422004c890b2007e945ab019210ca2062e031aa2bdc0c4a0b1a42c62172914fc0b5a05b302ebc1f8c888e456f0266c24be12fb206704004290a3ff82626079c44dd024dc09728cfa467f21988199c066106738339897b42dd90ffc0ffe04cb22669098089a6026a8193817fe099b0223019210b948fc6432882ebc18b60bce456f032dd14fc0b5a02a8a346d0cc40d2606a71069843d889a840724055118c091f11cd10d4031c231bd25d6062e0c9106724663868885bb2311818be172a0a10085b22f70fff066d01a4410f4158a0d6c49da0b021fa610fc265a10b64b6a0b420f6642dca281c96bc4a1496c4122896741420966c10051bce86f4435801ac41af606b8042d909b842d84418892c216c22ec120a193e0c9a13bf0401495b2114408a408fe047f83ad80a100474435e235ed1afc8d5e035801ac81bd6070a070301c248c04216c959c1430143414ca253e850c050d03e1c0a100532436e236ed1b7c8d5e035801ac81bd60d7b0707837a821a804754637a16282dc44a7508fc4a160802850808bb012090b4205b946f3a4a3037a410c88d8c1af11af68d5e035801c281bce0e06083885b8835801ac41af606b8213710830843108c82d88648893c816e10b7285aa02d48420c20fc908606af035fc83341a29198e355e0de886b1035c0216c85d42ef82e541500916c287c13740937025ca33e919f68662066381a001a0e097e098d05ba467d233ed0cc40cc7034f01a480b84853a0ac505ba43ff014e80a9005c2469f2331c1a4e0d4f20d3055248e6029d8407415490a74170a155e0d6e46b7a1ae11abe06b00358837781b8e06f402dca15590a7816b20dc4107e429e01624553c10012470080e4215015040970883e490a0cfa82dd21985199e86620334033e80d42096e424f05c28207080e882e06f284ab05de8241235fd1abc06e20379015550b1216e20d8286c2435801ac81bdc0e1a081b0417c617c10051afe8d5e035b01b88089c882e0aad06b94359070483310cd68200214851374093704b7212e50954042c0407247f10cc28bfa05cf219883514100111dc886f039321c910a720ade08360acf82a105c28200216e909540956212306620cc30cfa467da1988198e06800683908d88f7880e843b04118477224ec23c6842c043b025bd08f8919619f50b764617230bd182c435612760a760216025bd237c1046198e19aa16ec916d08da8a8e8330a33190cc8866206638199419f406850340825b9099c8937097d0a76021605528215015042a8c1ac06f7430b9185e860005ff819210c12172a129e051a09a30d5e0de50411425ca46103354339c23e4379d0de886b003588371c0d7010c00aad0bc6185d06b005fb83818617c3ffc0a180a1a03e401ce50f148a0e029921b71225a36ee095827be1afe86c146af01ac01b1e0dee086d91138507115982cb03ff8165e1f7221f685c2468da198834f419d423e41988673c33fd0cd01a421ffc05960fd30b764617a30b90c140c1721ad04c948c30cfb8216024ec08b210460b2c460e198e341e0d108cc719f70ffe07ff842e873f44350185e90d7185d11760241242e91ade86b006bd822d823b435fd1abc06b6089c844e856f029fc2a74327c2d642ffc2e54180032842dd90bc02a3a0ba0160608008d1b4348219880cd00661067f82039085404a80971070a470ba35780d601126221306b64890112f83ff03ff82282101108a803fb81fde91290897903788a30120922868d6f435c21ac00d620d7b037a01658892c35fd1abc06b602272165889ec3869224606b203610482889c8120921ce91232023040146bfa35780d78426a0e02870446af01ac81afe06b9206f06b646b7a35780d600deb036491168360a442d0d600dee21b70476424405b98385235780d6c42ea211640460d6043a61bdc86b00360903782d3047c8557825ed185e84a1180f10db04bd240bc4bdc2dd912f4897b42588251c2e541150473c10a408cc239a1afe8d5e035b0363c206225ee089c8d7b43580d6f83ff043fd09c004e20f2507fe07ff81d0509c21cd2080085ba42a722a790bd2042c02151091822721ad91adc8d5e06af835fc1b0e09170905065909b1066219f504c0132d0d6f06f3905082412413d121c0de74869047682dc2379d0de886b00358835ec0d70427616ec85ec02f805ca85d305ca88668b76832422ff82e5443085bb412a841f41ac06bdc1930174c301e0d6206ca12f510c702e5217880c1206364326064885bb22e9817fc06364657064885ef02f582e541139105c10060aac855545d382f182e5421ec2274100516ec8ffe029b029bc0fa290a103e5214e41f348b3602dc21bc91bcc86f446af0357c0d620d7f06eb01ae00904844e4487109982ce02a9d0b7090971b8f04764487044e82272105423b416a457f4383d0d60379e0854203a1abe375a0c2c8c2e45cf8c07840721709199e86680d43097e098b104b20fd0d5e0e150957101d08ee43e103f7c23e42dd90bf40bf60c2d0704482ea1ac8091406b9089d0aaf035b01bb8089c848a0b5908ee43ff01f100fe411f20b5216e60d820e17207905aa0c9105b94617a30b90c9c06590c910abf469321988348c18202b4424e82634198868dc16c4090485aa024501921089c90240e15064e0c910ccf101d070146af035fc241423b91ffe0738073d847c86f5a37b91abc06b0035b01b04089c85b942450482829d01500823c35780e1419220ad085580ad308ee42dd2410408f88fde07f385c282dd21f040f8c170a0b2c05b00b71064842d50482847723e380fe811f22064113a16ec8bdf05eb85ca856f0a9f843d84828200a10582274100516ec8deb020b0251c089c85ca435ca2f1c0d640704185d0d5e0d6d06de435881ae0087c113a080088ee43ff01f100faa07f20407211f10cc886650ceb08ee47ff03dfc1fb611f20ffc0ffe080383fb81fde87f903e001fb80cb80cbb0c9107fe065d019780cc00ffb03e283f981fec1922

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18069 22164 == neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18069 22164 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩, ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 6] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩, ⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.pinC 31 0 (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩, ⟨(m.upC 35 0 [34, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.upC 35 0 [39, 43, 51] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 45] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 34, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 45, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 57, 9] (by decide)), ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 34] (by decide)), ⟨(m.upC 42 1 [40, 46, 58] (by decide)), (m.upC 42 1 [40, 46, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)), (m.upC 42 1 [46, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), ⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 49, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [62, 50, 26] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), ⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 62, 42] (by decide)), ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 51] (by decide)), ⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 57] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 2 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩, ⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩, ⟨(m.bitC 14 0 2 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩, ⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 37 0 0 (by decide))⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 43 0 0 (by decide)), ⟨(m.bitC 43 0 1 (by decide)), (m.bitC 43 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 46 0 0 (by decide))⟩⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 58 0 0 (by decide))⟩, ⟨(m.bitC 58 0 1 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.conC 6 (by decide)), (m.conC 7 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 1 1 0 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 10 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 2 (by decide)), (m.bitC 13 1 4 (by decide))⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 1 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 25 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩, ⟨(m.bitC 29 1 0 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 3 (by decide)), (m.bitC 35 1 4 (by decide))⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 41 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 0 (by decide)), ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 1 0 (by decide)), (m.bitC 49 1 1 (by decide))⟩, ⟨(m.bitC 49 1 2 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 50 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 53 1 2 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 2 (by decide)), (m.bitC 61 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 1 4 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.bitC 62 1 1 (by decide)), ⟨(m.bitC 62 1 2 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 0 26 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 1 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 41 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩, ⟨(m.pairC 22 0 44 1 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩, ⟨(m.pairC 25 0 26 0 (by decide)), ⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 41 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩, ⟨(m.pairC 35 0 41 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 1 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 52 1 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 133, 155, 158, 193, 215, 249, 251] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b38 b60 b66 b77 b79 b96 b107 b124 b125
