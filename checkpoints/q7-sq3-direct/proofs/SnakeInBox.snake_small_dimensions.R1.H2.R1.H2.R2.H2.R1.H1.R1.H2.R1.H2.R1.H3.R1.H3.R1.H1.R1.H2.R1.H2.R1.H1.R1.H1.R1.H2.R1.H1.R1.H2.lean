import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 8247209713667)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898505))) (.fork (leaf 44532435656713) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 97316511015049)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 119309428007049) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585063))) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 134702322573461) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 136617030250594996665729156) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 48933703852103)) (.fork (leaf 48933703852101) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644899552838074382) (leaf 131405666967751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858267791) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076869)) (.fork (leaf 48933972254741) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611))))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 134704470319253)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804653068499))) (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 122609976533143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426865737))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218709) (leaf 123709890928797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717661)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374))) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 141302345474257) (leaf 141302345441489))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 135805190037703) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)))) (.fork (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 110016824868412175078228012))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16846315739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4325665) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424121) (leaf 4473273)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 9663807499) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1597451))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1138803)) (.fork (leaf 16643981323) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1597475) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 12080341044))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x15091ffe5756426003a1c1d960f1f03cd21e701e7d5bb6092c854247ff95d2d08d2093a073f83b280ee8877603bcd6ed87c715bed16940f2a03a501005125c854247ff95ca9082204a2073f03b681dd48eee03bd15cc10ae005b205b301df11d8e8cee0290813e80c0d53da0a84876e460715ae19d1e09f61d4f054247ff95c18ae4886262b7687f982a123ffcae320fef07d7813e8add656b843f02181816b63fda0a84d6ef2b8715bb00a8493092b74a3f1d0f1285b22b230ffe85b382d98ae1007e107e384cce9e2d3ed81ffd5bba1ffe060c03ec81ff00ff08542427d15ae1add607e242d94e0b83f403ca81dbe0fff2b7883fbc0ff20faf03ec15bae9ba41d280fd55bba1f6d5bb626135ba609f55ba61f9e0542427d56ceab6ea1d301dcc0f2f03eb03eb81fcc0fea2b5c230380a84d6b01f7f079403f481001ada28816074783a6cad708c0e03a434f500c0c1d4a1f9e56cd47d38303ab5c41001ad8a840c03b603b6dad70860629ea0ef783ea15af1ad7e07d229a9216b0999d51b9a6d285b260cb56b843e935195ad64150a0e94563c076f81e500fd056b150cf0520ac7d07e6ad5d541946775589876f02a19ac9007492b24a15c09f6c0fd6467b01fa80a848fcb29e2b5a51152e19ff698421b610db4875a433e033f8162c069c035a019fa9c0c3e3c150cd666075b15a1c0ea8d291052594a000a84cb2823d4a28de23742a19091405a6075d2c580a40886e106e701c780e6823fc2b3c22aa8678e04388d810a8647e58c789087033c723d4a12e012f610ce437b236fc1cf456680757342890b1338de99e84f2194cd054247e582c58350850f82b2d01f50acba84bca18b0a866b2b2292c783c14680fa80542451f82a19aca48f0744bf528f854333784150cd0ff6b2581df913ee3bee1f964b2993b307eaa8230b4a03a4d645867754bbab21a15c2a21550410b640b6611f1951790a848ceeaa6708ba02a123f2cabe88cea067702a5c153619ff436c21b690cf80cfe034e01ad01afe067e036303b7c150cd61643ca0ec211694286744bf83f590e920ede2b0e81f9a97c54d3c395009ba44dda6bd4a5881b9666570fff2b0501fe00ff40e9a03ba01e680fb007f003f034da51695506e66da5603474781d300e9c075269ea074885d3b57f51794077603f134df47fdd57dcabf2d41042d90fd6a9bc21f72a08c1db01dcc54721db7040042a122a191ffe55cf440b811a41dac076c077301dd10eec077904bf957841db6858e2a36897e2aa241509150c857027db1376d1deed53245a5033d80a3450fd454f828fc146e0a3b076321da19cbe3b3a0802892e454323ffcab168411046d0236c08dc04a10251039f81d960eea477783bd8081c081f04bf956450ae04fb62747a1df116940cf62ad794a2d1bce86e107251322db8041509091405a603b8a28fc99160ba769b1b3c640dc20dce038f01c801c9e0734263322a191f96055405238292810fc07694767a10e06c0e3e6909db94a6c9f621d9a0edcd46d0763b51cd0a848521aa6707e803f3558687dfb52f5a9775066aab85544428d01e50150ca86744bf81d24aabc541067db15109169407d4049721509150c86516ab2a295814ae0f9f03e8a33d8147e0a37051d81e051eec8f6667308c9a80c8ca232150c8fd6467b01fa80a848a3f23f6c77582b807522a32416200e92554a428d01e5050ce8a8644bf816381f76cfb62a2122d280fa80a8647eb233d80fd53fb21ffe553267db154cd0f34858e1e4d554203ca5536820023ffc08120e8e074783a690e9c552e67db152ec9faed46d0e810ede2a9981fa2a9941926a7ed53f81dbc0f2a07c78a19d150c897f03ea01fa80e920fa70543354140f2853c569d69540d1fac8cf627e8a2a197c0cb35e03708c9a81b9c0e4f039a03c1d0b4c0fca49402e6a01c8e85c62a8081b78a1fab1ee438b01c600e5c04fc04638e0dceb6415c0a8ea541145a5545e8543215500aa54d2a1636a19e1f4e4fb603ea153d91dce0fe72a5dd4bd876f83eed174c8ba74328219451f9654d11c810f88ca9acd4d8430801844177e05e205ab9536d60da4e072a4f84edc6706bc621d5d94f447d18ea96a9b2058ca99f058ca98f54bb26ee536987ff81fe0a976078642d7536985a501fa29b4c30fc0ad205c60583a1c610dbc0e27072b387685d3a19450c2006110787ac2f10ad205c606df2d248583c3faca8f03efe0a848fff0290952b50e980f2f07d701fc11fcc0feb07dfb4d4d16be53510fd90fcf07ff9529d0f24079a6a390f2687ff952001d3407d807e5818189c0e47aca6e90ba643282349d0d288d2a4e222c6500cf80cfb067f01a700d9c06d206d501b500cfc06c604dd31228a90c85d402f602f58192ca3e4188d0ba64328217790bf00bee293d8c9685d3a18180e92540945a5150450bcc53691f8f074c077301f26a38c1e810ae14f52a8d81df216af4da61ffe0ee729bf87f085abd35285b353698200a24b91ffe0411025103ba90b654da2a7a83eea174e8fd642d91517d0bcd4da60fa94e021ffe543a42b8150f8a8aa8469077533a3ca87e3a9e08008496454323ffc1f9654424235023581dac0ee603ba21dd80ef24ddb674794e209f5e43e844bf0ec69433b4f15902a8b16a761040047ff81024a76c3a6a0e920ede0795150411dbe07d4054322e9d0ca28fff2a10a18400c2207f847fda33d8a84ad399075fa25fc0b1ce21e150c8f0f44bf01631c43c3f590ca28fff2a0da32fca7a81feaa8325409a82d0fff03f834e007f743f591ffe536969bb016c83c341f529a9c3ffc0fc08fa603f103efc0edc0fc7a76f0fcb29cc8e1e8a7e8286745d3a3f2ca7f685e607ff33ed89c0e0fc74f3f5369a9e2a15c0a7ecd3c603ea535283e894f869ecc3ffc0c9253ea47c503e5d1f3e075a69e2aec200b654db61ffe53e443fd21d85a7c23b08a7b353e229e9a8679433a2a1912fe0ea703b081d891d6c53c542b8538085d3a3f59a7a685e607e3a16ca9b4d0fa10b654f161f9606d8436d236dd0cf80cfe03410347c0d38067e0695b5fba9a89e7e82a122a19a76c0fa603f101f181f7e0f2703a414edd13ec0eb744bf94eb61f454eb69a953a3c0eb8854244fb02c580e920fcb0437906fe4fc42d28a7508f8b67db016b03e844c240a84d393076d81f840e90539e42d614c710a42e30e0a848fcb0d0f94c7119dd3cbe0a848fcb025e010d8147e3fd1a39f0fcb27db14e2d1d36538c445d02c5a0614ec2075f53a3ca7100749a7050400424b23f2c08d408d6282e391482d6531c8363529f82d9535383c2a2d9a9a9c24b90b64537844a303a7e9b4d4db4a6df4c820ae005b4a6d30fff03fc01fe80fe053680fc10fe707f5d35387ff83e5d0f9c0f9fa6b507ea29aa03e381f9e0542427d535f8328a39281cde3cb6251f074a03a48a19d1dbe5357476b01e400f894d4e0f280fa7076f534d82c6286783f303e3e9a743f2c0c0d381e67022a1a2cbe5329424514ce87ddc1005125cb9a967ea2391d0e4888c6022c022b80dbc0dbf1c4c237ac0df4083618e68947854334cb4a654532f455702aa812fe531e43708d02c60c938b2150ccab5a6430542445d012f294852a8c3ae42a199bc20fbb69922cf38783d2ad41faccab31e0f448f1fad054246775308854322ab9af9c3f2c0fc8d30f4cffa1b6919fc067e036306a089d1e0762458b046c60ddd4c300ec48c0e757b0fcb058b04ccc10df27e20a848fcb067502a5c153619ff436c21b690cf80cfe034e01ad01afe067e036303f590fd007ea0d7514b09a5ba306d1df90c618891409bb44dd2c96ca58852e0297106e681d6e8eb603ac23abda5049da8696b0fcb2940c9c68543225fc372d440a26e00a8647e58e1e9a53eae9e1e6a826ed1374bbf202d301620162c325b296206e68a204855004bf8d7cd1d6c0758475d21b840c8d49fe0800caa5174d040045d334ac5a5661ca8294faba7879aa09bb44dd26bd8162c325b288132a94dcd54a45162d4a7e1ffe52ae2948d2a085432d0dc391040620b2f8c96ca542897e1af9a3bfd1e0c87821f038efe87ff816a61f443f2c395009ba5e6ad05e82a1229bc09a44e100814911810a9c869c452d019f286354a1854354a102a142a191e0e8a4b03a54fec8200a24b911b408db1ca98ec784bf025fc3aa428fc086d49ea219d440a9c1d43ba0b113fb2174e873413132c96064f48ff462341fa40802892e454323f2ca39e85882926a1544154e0aab02ab02ab819ec100e433c05e58a4100e6e4737a1ce11b7e06e106e301c641c7e06e0071783f590c0c4e0d255aa3da90af40fca42e3015a49be29265442713c85082484b41f5922cbd99ed4764a4100a866917a433912f635f346f5a1bd91bde86e1036f036fc1b8c0720072381c641c5e0fd647e5818189c1a520742bd03f290b8c05690583b38290c3d3c861f963e064f3581b841c54071e0727948901fac860627068fcaa87e10ff11fac840145d3a1818674485c602b48e6a5109c0e47420921b7808380836038b01c600aec857a0583a2fd8179e8bde059d33ed50c3c52031eaf0500a337060627162171a8f3cd7cd87441005125c8ba7461f81b801c54072028f38174567448e47442701b7808248dd6038b01c600e5c0826022e215e8a3709b33025a02c1d17ec0f7a670a0c3e85432433912f606f646f7a36fc1b8c0dd7038c839781c5e4fd802bd011726f8c2a19953a51c71f0321b840dc00e2a07278c1c4a398f4861f9634551a15d0c59f0321b840de20e3703904a93987421b840dc00e2a03900393c60e230f55cd4146cc73528e47436f01c600e5c040142e3015a49fb04a7608250a8668d422aa8219cb5f3437c21b840dc80e4f1f6333edd3694cf5861d0b9a803708e6a51c540e4f0723a1b780e2c071802bd1119d9ec545a91f960fcf1a1b867fca326858826d9b5ab87e59463c266613061f770fcb076f81f501e540fd6430302d5c9c2651221ad5a668c8e164e2c66f22216895629b17034e234e90cf80cfb0347034fc1a9606a8036e1281809bc516e286328a9539a08451955b054247e5814b818bc8a7a1dbe0fd667db03eed2cbe0b5728ae82a191e0e897e03ea03ca8956c3f5a0a8484bc021b01509150c8fcb076f81f501e540fcf07aba3f59686e50c54677018182cbe43eb26f992b201ef4ce2c47e5229e80b8c512f0f35944e1201c86780932a39b99e428dbf0487822dc1bee25bea2364a8803d22263c64ce89bb513121a710cf8352e150c8aae0867225ec1bd686f6436f036fc1c8e0e7a270533c85191f38461ab68d5e433e033f819ee0d8a069dae4f8497219411f960fcf07aba3f59686e50ee030312ad118bc2f85465d2e6a073528e4742e30ce890dbc4a88045b837ac0f4889474252406f83ca03e9c26120f8e03ea03caa877c1cd9959286de05bfa2c687e5939b933468d274695234ad0cf80cfe03414483a85050c78200212590a848ba647e5815180a9206210cffb27ec0db086d9436d219f019f60cfe03420347c0d380d0f033f01b18137489bb68658f5fc8898882e040d2211c135608be42ef2252809932aaa0800849642350235a22653fac7ddc3f2d153c12591f9604361a2a8118908c2b4531a30867fca1609aea46c521b190cf80cfe03420347c1a544a584858825299f541001092c8fcb1a8691d0c8832869c469d21a790cf80cfb034001a140d2539961f9647439c9105702813142540e925096684c230381636eada1f964fee9fa15017a039059027f894174a1068e9b077583c39181c043827f6079ac7d5286e1038201c281c6e0720039a4c3d83a4941d01d8c507e4437c752860710fa19fd83ea9437081c100e140e37039001cd2829410e01dbc0c0e21f433fb07d5286e1038201c281c6e0720039a0c789a08425ff02a123f2c147e46ba4675819d8153724a6a08626eea0b73fc29f5e3a9a0e920b1b1f54a1b840dc00dce072781cd0a07740720a848fff07e58c789a08405a8477fa35fd0d828a37033e01a008e860d8a034f3cd5a2decceb854322e9d0c8c30c05d73a243c9fef1eea735039a967d62391d1c9686de06e3037ac0e2c07180397037780af439b31c1b817189fa88b07422c02b6c726ceb760b100b161f54a1b840dc00dce039001cd00e92501b060743e8a80c2985164d52ca2a02a0fca42d30f07a809897fc3ae4cf1d63c48401449724a010b8c0e47436f037ac0e2c0718039713f510af4084e022c811600824b8371d6ea251d08380b0746430e52916fe32da42cf47cc85fd018d018dc1e194c70214f98dd4122a7d853fb067d8faa61f964dd296510fcb9ba5058c1f54a71480dc20e4f039a0fb194da4b07105d3ac7b90c88073645e7a1b7817ce0e4702bb22cf82e8d2a98200c1001102c4fb60e910401678d2df163f351ea61f453f3465aa86061fad092e454333ee00f284fbc27de8a2b89ba435e75831a1210153c0947556f237ad0b409f2a60ac1d72125c84a017b7b36cd7214163254f41ce58f4415c27d54194516fc0b7f25648661822ccfab82d8c9ba8245097f935913a0e1694c7ba1636233e0a8486490677018140f280542454322e990ca08fff07e593dad0c4c0c4e0627819600cb4075003a881de00ef40f3f07cf03edc1fd407fc05d581760194c0cab03fcb3dfc0f10897e27c101d8176108b4a253a013ea40dc150913ec0b169d170542454321484169e14b016c9ae3541b5486d646d7b0fa10cf80cfe0341025fc19ee0d16069301d81162d2a860a848ba6432823ffc9e80860c065b83a6c1d3c0eeb077703ce81f3607da07f303fdc17540baf0653819581fdecf4f078721484169e4f301c75a27d875f41509150c897e27a2222e876108b4a16c1329d0918a04fa923f0542475f227d8162d39f69e7a07e62797a86782a1212280a420b4f279801d7113ec0b16025e021b80e923100116e4a69845d4a7182a122a191f76cf2444bf825f80e800ec603c001d5113ed3c321f1e0542427d4f1d84972194516fc0b7f31b70f0743a503b7e789423390ca28dda46ef21b781b8c07360725bcb7a75f01fa80e920f8e076f01f52785c2c5a55bd3b409da68b4a05a592adc08028542454322e9d9db04eda676da13101314098b079d81e590a40480342a882a9c0aac100e4bcb01cd91cdc8739436f036fc0dc806f206ff81c080df047e5240321e3910b4474318ee0312918968c2f0613027b809d40f1a63b18f17a4dd4ec8875d23aae4dc42a1915564803274b126e875d53a3c9d18cab71d7f0b1605ad03ca80fd0054261f433b040a411e169d8643e866ec22d2c94e83aea0fdc8b4b902f07e80f358c9a83ae416200e9207ea054321fa09d2e8aab080722e6c17340736473721ce587d086de06df81b9016960e3a071f81be09d4a4e9c4765137443b841005174e8ab6055b82ae80bc00fab459bb202a6f853a691e5526de0f2c4a74255d0eba87954e9282a13200c0a40477d1d5707d42746a2d2a747422e9d3a42c6e73f526ea6ed42d6a1f4539c80c948daa436b274e10cf80cfe0433c96082002125908d408d61f578ea685ad420685d322edc0bb807e164faa18148184859005a502d3c93703c3a16940b4f16c4326e83c45034023624a5646c521b190cf80cfe0344834a9a2452961125e094a252cc1e383230243a72ac2e9d0c8c090e272a8c9a81254c9bd437929c5d17f4c3de174e8dbb46df29c410dbc0dbf05df01bc81ccc07092676a12510a14b42224b613b702a12194178624e100625a312920c2061a271d24190199644ae2e930650465d3015d70c43ffc1f9c8a8644bf825f81f76875c4783ac158260c086f94a30a8645d3aa19d94ea8aae1af9a43390dc206f646f7a1b801c540e4f06df837187a4087190717815e80ad205c6057722c1d17bf2a26172d374e1a4eaf8a1a550b96944b0d5b5dfb8d5e82c549fa82a1233ba6fb418187fdc2a19173c8aae0b9d0b4e1f118e4080800854258368f18870be081a5f0b225d8097213b75b938349d294e067c26950b4e26f9ae408998c2d3872050d8a0b8ce1b2150c867a080722e680e6c86de0379038e81cbe092b459b211e831d42a190b104de044bf0f078783a1f501e5433ce95690b5772393b081d4d060517f343e8830290fa1169e0b4b24018eba864785a4876f4dd0a4dd0ec6a643a1b840dd80dee037e038b80e340e460725039bc1cee0e7b26a3239991cce8e6a4735a1b781b7e0dc60372036ec1c6c0e3e0727038381b9e0dea26d923038b2fc1d241f1e0542427d03b7c2cbe8f8e07d390fa11f9e07e926d1a2168087026f91e0f4d8358f61367016364d4c42e30335a6af41005174e86514245126e872720b1f26a6217188d360cbb05cfa1685168caf8342b702b6c15fe090e020922f3d0ce8882602f4018da6b1c1005125c8ba74328b353c0cc28cd6064302e38173e8b1b234d93579091449ba17c1a2c7c3b5a04aa0d1ba2d1912568aff02b702b6c121c0674420922f3d104c3eb202f40b31857dcc7d61c8d867fd900c1509150ccc9759e383c1d90408a3f2360215000cec0a9b2494a19d1121e058212df0651465d82c6c622c05c6058f9325d622acadc39fd0749076f83e382cbe8f8f268393264125c854245d32194509f40fcf268522ee81fbcc3e842d301e219a3e064e6676a32180c8c12260330a1f0545840a3704a3a121093de0f5f5d6c221bc0862086b03b026f45d61c194562a08542454322e9d190c0b8e267a032791ebe8bde265ca17f017ec12e2666f13319153e07c1451b8eb0dd6c43e9c87d08b1b99b70ba74328b33f80cc2b3b0431a0cfe567fa85ee99db0a8645d3a3218171c0c9e43273208117bc054009714cb985d3a321865a28c9e432722fd817bd32e6193eacd2997306d8436ca1b690cf80cfb067f01a701a6e06c604dda26e935ea4a70135d0a8645c7014f8971532d41e0ec9ba2667a32180c8c075c443784c1896b08f57424249ef85d3a1945193c864e45ef132e50bf80bf618a821005125c8a8645c704b8965a20a9f02a00251d5ede857a1686a2138587c2e9d187e0bcf513d860a82a122e9d0ca2848a021c028fc992ecc3c59e3a1b990dbc0e3e07270c7b9993e064e431a031ac0cc28bcf45c70a8425ad42e9d0c880c8605e7acec1244ccfe60ca28bff99154c95650f8f0785d32194126304c8f460d8183971a474e90b4c07544982077e858d8ea7864f2327d190cc5420dc00dce06f381c100e140e37038f01c801c9e0734098486f4c0e924c7864be8fbb8200a24b90a848ba766302236811b6046e076b83b681ddc077a03b72e54c1d8e8a3f263101dc563c4c81a05e7a19124f8416986dfecb7a97cc0b1b19e3930f41f4e054245d3219411f1e43e86620a3138189e0629032d03f190f108760451f91bc50b4c04bc07ef3129963c4c6bc03e0b309038f407b8624e8f4f82a1330f9147e3c1e1f1d30f21f3730260a848f8f0b2fb1d0c87d0c7a94675819d8153619ff64e3124a50db086da43aa219180cf80cfe02d3019390d3806c6075d231b9af6415090a8c0a9b260a130550d388d3a434f219f019f60680069381aa40d50069298153abc08010cf7467d219f90cf80cfb067f0347c1a9e06aa069506d7a25141509174c8bb703f0a3c399256c3e8451f816980d9c8d9f47eda19f019fc31e2467b834ec137689ba65f903dfd97d632620f4d04015d73a12208d78041243d722098988c10011efec49d026a08aa07b7410010a848ba643282122897748bb7065b83e6c175407e16495b26e896ac06ce46cf2367d0da28f7f433e033ec19fc0682051b833dc1a4e069a069d81a30137689ba566c8c9885ef284d2026a06e680f4cb26a03d7220695ede477102650f6e87d38100596cc092a4495ac07811f6090e02430121011bc0b1f02092e528104c0478041d011d8598c4b7f47c781509150cc3e863d429bd996ce8ceb033b015180a920deb46f7a1b781b8c0dda06ff838781bfc4b8225c6227e814d41cf84557aafe4465c12590ca0cb85429401ee91e8c9ba6391f0650465d301887bd42e990ca08c4e5e25054245d3219411f1e43e863d429bd919d60676054d837ad0dbc05c618aeaab490bd00c7725b4218a40cb405d807e33279c3b043e3a494ca2bc328cc9a80fd2165f64dd02c7c95b8394a07c792d580eb88ede07c74b5885d3a1911605d27e8938d2d56121ceb9e092c892e42a1219410ca28fca47bd228dc80c4345523a18d43462c499a318d601a711a768d3e4230a19f019fc06820359035781b3e0d6e0625a3129965e86620665819850a9c8739429c01b90127e86f837ff04004328232e9649c861802af4740a5928fbb9f623227c96432c6a162c49ba258d2fb11121c06e1038201c281c6e0720039a3ae78200a2e9d0ca28c3f1f62279ac0dc206f006f381c101c1e0e3703900393c1cae0731039a027fc163e394a256e12b9d63944aef4723a1c910dbc0dbf039b01be81cec31ee4330a17005a14060a4946219100bf847cc56a4212480834256a125c85d242e8a17000954049464560168171ac24b90ca2cac904a3ac7b90cc28deb436f0391c0ba4866995ad040145c78121072a685a2441b3ad98200a2e9d0ca285d242e8a333c2518864e42f801680142e3953441b08fa99df092e83282f2cd8e16443d434e234ed18f40c7b033e033f81974c4ae43660367ce00c2c5893742d850982c9be99e701818889b0fa2150c8cf682f7102c44dd24508134eb2da0800840202394a6a82002206908940847117d084e8fd904c90264307b8543225fdd9f4150913ec04bc7db93391150d0aaa08672d7cd0df086e103720393c4da4bec6439cb1ec858f81005125c85691acface89667a86460427012d0244c2fd85e7c1005125c8a8659d121745116e08b60723a1c91082486de06df820d808340deb037d0251d16ff0166083815da892f0fa2201c8e6f595332af8302c7cd820022e99084c09ab0573a2f682ef4120a2264150919dc06058595065146f5a1bd90df086de06df81b901c8e0e7a039c81739729e48660cc3084688990400651204969e970d321698404615a340462879501f501f1e07e603f403d5d94544a4825100fd68543233d8944e0542454322e9d147e0c0e1a230f98d8f50b45503d221698154c0aaa08672d7cd08c48fca650e037ad0dc20444094621b780e6831e242f80489a3cd4150962c68a3f68a70b4a06074a0a830f0674849fa11290960082a88990605940f05a607e531a6d88b415090ca28a3f0607127e18c8085a6086723f290dec8dee437c218d01b7e06e10372039e8729e467662003f0d1f94be9f85a7c23682a12194114b4054e453b029bc1974a26206150317829a2141a3830150a83f6c207391105426057afc360e0c15091ff4ad82067701815647417f05a3c2a190ca285c6234d82e7d0cc2b11542e01dd882a1223ec121c07c1451b91e990a8c0a9b0513a1aa91aac8cfb067f033ea023c1f98150cc9c14324833d8181c43e842a12171810de49c623b6228dc1ef4890e03230983112548adb4e2f05424675819d8152e0a9b82bb0c0e1957923e930a421bdaba4a2b85930287463dd059003a483e3c0fd048f22225925f1181c0a8664c0126910a34055424d5221bc4bfe3aaa0a84c3e8640d821bc8f528cee0ec532d564c381509174cc7ad46f3a1b8461d0c99645dd81de00ffc8cee029047a5843792648903648f90ec5040042a122e99098204c204c303c7c1e5c07a0475521481c7741509174c85dc077583fe987d08cee923f0a8645258c4a116371d3e150c8ba6432823ffc0f28492643248292c6250b38f058d8303887d0c95f432c019640cb4077805d581760194c0cab03b0216a11afe86c0433e033f819ef1e720a848fff145711eb50b5086f246f32379d1afe86c04360a1b781b7e06e1033e033f80d000deb073b033dc1b1406d8068b0367c0d3c492b24a0233ac0cec0a970834493586252312d185e0c2619fc82e7d623ec82045bf0321860a279f20a84c7a944dda26e95d3c3cd5054d900bc1d5ebaa60eb10ba65a8106508cffb057480c41d620a84c91d477583fe919dc060521f4215090a411ea290360c0e21f4323d892128542428d124348f528ceb033b033b81536076243fb03bde0aec15090ef007fe467747a882a122e990ca0c7ad46f3a1b8461d0c8fa46270313c0cb2077803ff233b80a411e661fac8542467701482402c15090fa08cee029047a9854322168913e48c9467501544154e0aab080721cd91cdc8e6f436f036fc0dc206f2038481b800e08326a06071233045d409fe246582e990ca087942452a2ed8196c0cb7077582ea8175e0ebe47b73231c7bfc11ea45642438915b00ae918a0c0e917f44d2225735db99353217d1b7c86e04f35a2e3a42541e500a848ba6432832295176c0c1b0307032d8196e0eeb05d502ebc1d7c8ffa4623a33b80a41205208f2125208028de7024a2213c121c481d441b900c876f01fa41f1c0fcb03ae320587eb42a1919ec0a4b0200a24b9150c8ba74328b214c90be3116437081b801bce071e039001cd063c485c6243b0198516fc063405cfa4a311c8e872445ef81b781b7e333646f5837d81cec08ef023c89bd85a148947640ea2a7988741005125c8736439ca1b780dc80e47037c02e7d16fe094742420e54d08f205982050481d85d3a2df80c68128c432722f7c16762cda0ca2b26a46dda1b813cd686de0370823280df20dee073791ffc330c194519760c8605c71211564d48dbe4370279ad1b7e06e10232037dc24cd2082150cc83d437081bf01cf63ec464102150180641005125c8a8645d3a1c800e6831e25ca5298990c9c8bf602fe01664165e05a445cfa1210109e0e474392320750dbc0dbf020d037ac3cf886fa04a3a2a784ad424b91bdc0e4a900104015b4c043e8607480385d3a31ac5c6c167274e83afe2608d5d274e81d860d9c86d16257019f00d0409ba44dda33dc1a4e068c8f0f092e4249023bc31d8168a4d5824ba0e9247a983fb08ba1d8431fda3f0c65dc5cfc24b9150c8651465d82df867608b8f04a3a29adca242e9d8fdc8bcb0787ac9a91b7686de0723928087950cd7c783c1005174e8651461f8213c0852deca083421fa125c847a2032875d824a43ca88fb4054243f411ea519dc47800f150542429008f8d1ff71e020db086da6031019f019fc07a9434e019f80d8c6bda169eeaf6174e8651461f838dc0e400e57039a0327917bc060a42f1017f0168e85a4458fa2e380c680b2f322d092e4327239990e6886de0370837ac0e6c0e4a04a3ada950ba48b7f0fdd26b5603d0fff03f022d587ed43b788de20f8e03f4c7898543272a110de0cf743b0219f01b542d9319b087fe86950668e023c37fc4ebc1ff9192c8daa436b236b90cf80cfe0340033dc1a4e0d16034f026e91376c78718a1076087dda3f3e3c34668e017c3f2c8e30477b63be83c1d0eb88a8652ffa15518a1421bc162cd7ea150cc76c42c402c588ee88554130a0f07854331d4946809852150c853218c62c4b8190cc5f68ebcc76249808497c24b61ca81e1891d8c2524667e35b8c83e150c9b9303ae3034d8b1d1d4509d835ab09808497c24b64752454328d005ede199f5892314192ff875492ff91d3910de1d7268aa47430783a2a19468032d557b781d7181a6350d0cd1c742a28c8ba6a392a164239f449f508482b9e0ca28f57637baa2b80dc206e006f3838dc0e4007340495224ad163e090e153009bd972940f7a47b52198562b4b1ac18ee019880bd0c93e1ffe471f58b121a790d0006c10b5107a447e523de975a886e106f38cd8881ec2a19155605560807233d863168b4b23868c4d888e0886f6bf50b16189b447082a12194109a40a6f207991bf5391088bb022f033e920520cfb065d21a9080ec19416c0e3e69221ea668c18f4aba2125c8dee0388039181c94448b128f07e92377210e07ddd1b008dacc6e8237323fe9169e1f860fa08b4f1f1746e007df01f91889e0eb7582b35fa85a781fd88db684ec22279326a22791b040fc88eb7582b35ac854331b041f7c07e107c581f918d9035fa075bb1905150cb5d007a3a27e92ffc162060ac0eb76361919147ab4efec15ecf446169e3f5a150c8649067b03e3a35d42a1914f4eb5a150c8ba64328319090b1046a1460d8307817540baf03f0a6625895c0b160367236791b3e8ebe433e033ec19fc25ff46a306d6913f5125a1f7685a6058b015c40ae446978d35061e65a30a8643ae2eff07abcefe41f9605425bd0919b90bd03219467f01a801abc06da233d826e90d388d3a433e033ec8ca406c807bd22a19148e075c63362ce15616a86e1062d128c85432134409a4075c47e523de94bfeb38543230291c153e06e1192b128ca333aeab0150c875c47e521e9113f4e5620a8489ba434e234ed895c867c067f018681a7e0d4703648369c0db00d5e0623217e98ca40640453b075c12794153a0a8486504269029bc0a9cc648065d27801186e13ca188d054248148297ce1842a1909f822e9219f46401f773bfc1ead054245d3216988c3eb0ae025e118b10ba8463409dbac7018a2c349e092c865042db02dbc0ca80cae075dac8ce2adcd7648c520fcb276f0ba64693a34a93888867c067f01a700d8c09ba62e885dea2a883f3c092c8a8645d3219418b6809bb44dd317e90b6c0b6f032a032b81faec5fc45f502fb8135409a7062523ded1eb486ce43682f0ac14f430c0433e01a001e9486e106ad0357c13ef12026bb245d17d7b040042a122e990ca0c5bd1aec9172d8ba205de46c52362d0d8c867c067d833f81a3e0d5b035801ad00d9c0d3706b301b681896c5d70573a10988baa881a42b4220b8186c091b465d22879ed7c10010830158a0800842602b4218704d741001174c8bd605ed0265c3620cece08008ba658e28312948c806ce5dfc819f01a6c0d8a04d721779084c0bda15cf040045d322fb80bf209ab12678919015ce84181035069c469d234ed0d3c8d3e433e033ec19fc068003410349c1a5e0d4b06ad01ac81b1406cc036c034b80d620d1606af0367c0d240d6e0625a31298abe34c81f73048888b20861822bfb1568373515c60800849642a122e990ca0c4ae461d217a80cdc0cdb0573a15390ad0842404258246d12ce53ea0800854245d3219410ba805f6030c0c939659a8ae74665820bc0a9c92860a79040045d3219418a16c4e2428001750135405f604fd8c939659a9e224573a332c1994082f020b094f8328232b88ab40ebb590ba5ff820022e9925e884626291a17500bec0ae7420b0562824b22a19174c865042aa02928148e451a42db02dbc0fe20654065703dad1ef6b60718ee0312d1894c51e434e234e91a768d3e433e033ec19fc0682069f81ac80d980d460358836581a2c0d6e12ff83aed25e8c52342ea017d80c340ae744df09aa42b142e99895ca6b402f50984c573c2e991374a2aa05f73ebda28a0f7a867ba933d37fc867c05f7154a85d33133089a4450b45d502ebc895c09bb624a89ba820021259174c865058ca10188638ac4d8434e234e91a76869e469f219f019f60cfe034001a080d640d8a0366034b80d620d5e06cf81a481adc235409110312d89c485d402fb0c939659a8ae7466583328105e0416094319d985d321941895c8c3a42f5019b819ae31a44573a23fc2b4426ed137489aa026a0b2d84bfe3abe19ee867c034e01b3813749989687144c5467ba19f00d12069c036706625a1d41001092cc4b2434e234ed0d3c867c067f01a001a4e0d16034904bd108c49c360e33224fd10543167123709bb44dd2be39892aca82174c869c469da19f019fc0d8a06cf866242ef43d7d21fe11e1085a127c82a12246d0a0c88fe052d90b6854322e9d18dc05320946217c18c4d11362474ead43d341001150c8a4a052383db966f83dfe19ed123225040fd642c6448897bb0a8684ddb11a44dd4f81967ac06e107150393de57c1b380d8c0db76991092e42a122a191bdc07100725039bc155e9dad02960251d0a9c895b05c7814f119accec21d74c44b0ea90a8643ac29e04148c28ae6bcf0400583e8ba68200a2e9d158c0ac705e7a1049116c8c1a0a849f4444dd2c1b509180cf7467d233fd0cf80cfb03400356c0d540d4e02a72c1c10a0227ee150c85566557058c888531200a850a864555840390e6c8e6f439ca1b780dc206e466ab0a86620bad3a515564416884b054243282d81c6bb6be69034e234ed0d3c99a3033e033f80d000d8a06af0367c1b5c0c96462f018c01974b24e029c8311967bc153a3cd60ba742e3017451c8e8e4a436f01b841c6c0e3e0727038aa04fc9b31805e26ee87da9e6b21fe240390e6c8e6e439c21ce50dbc0dbf06e301b901c4e0719071781be00802892e42e3015a424ca997402bd02dfc08248584422d09478200a2e9d61d086e107150393c6bba85c602b48c4856744997405fb81049085465ca1e0e8b4e1f95058a210387221afd41001092c854245433084919d40551055581558201c8cf6039b239b91cde8739436f036fc0dc206e406ed01bc81c4e0e56038481b801c9e06f8217b2162086bc89f6058b10e8c7a4c43bb4235023581274093b076503bac0ef00ef761680a2b876343f591f9e43a70ea401fa4875ec3b11fc92a2b8086c1e12086c28ae0f010fcb02a130ea1515c0780425e0d73df684a2ba1b2c2e9d187e05e105e3aae1842d102001e540400424b30e5108d408d6049d024ec1dd60778077bb026485a03b1a0a84c38903ff03fe80fec07d0211f21228097823e31d5dbdfb82a130df80a40054261bfa3f195b26b0bc03c4212f1f4643f2e1b841509331287e143672367d6178067c067f03c393a900cf70348834ec0978ce0e1f76849642a12194161781d4821b2a2938149e0780425e3eb78783a15090978ff460800b85f040d2f931f0dd0d6d1d6cbb0881014357476503a99859cc4da2612092e42a130d050f220798079d03cfc1d5687a15d8403c9d70ce0f1a613c011a1119e8520213aa6761125484a8460f4323442d10cd48670075c5d840ceb40fc88fbe866507605d840ceb47e343af9761033ad0fc3054245d321d71761033ad193503e2c1e0c85201c34ae4087c463c621e5d10c343de50bdc8636c31c189b03af8863428ae0ea931361d7737a90ec50542429082e99626c07591c810f88c77ac3c62183683ab9797407586182a4edd1a4e9c44433e01a701b54408b13750ba75f46012416706864c464d223ec0d388c77033e014650db009af18013a8e989b076082a122e990ca0c2d146270313c0cb00659032d01de01e7e0fb705d5832980ffc864a46d5219f019ee0d27216a81d8176103afa07e32ceb484c2058e116d81e211ebe93b7027c3e8c82a1227d833461c8880a90ede85970542425e3eae87532ec20675a3b6e1f970af67e1a05424290812f06782c2a120cda55e418948c4b433e0cd3c1b148f7e0a848ba6432830a551836060e065b83ce80fb40ffa431121b391b3e867c067f033dc1a4e0691069d90a79117409f60cd1903080fc2c2a107872c2f1457415090a4213317dd90542475f2ec200fc2b3ad213083c390a4204fa6bf71309212a90968851c8eb65d840c7320404150984e88eab43d0aec201e4e858e1c3383c6924be125b0e88109e00a4033641f118d7ec6b4a3618077d21e5945e61e3a0a84887b02900ef5877d4150984c4885a21362ceb461780762612d875482a13099d757a07624290331583f223add64d40f0651f1bfa59457426082c73608a12f0c4d83aa50970626c1d8a0a8485217f4b079107c381d65761038681f1705426122a1e441f0e07d0612581e01097805211fd4bed094572150910b430bc07c5a148209b50854843c87d4210e108f08416420803c52c2f03f2415c0663cbf0d20bd0668c833f04be0a8485210caf8e4087c463fa91e9d2c1a16c503eec1fa5012450cf83e3b5f730312918968d8a036601b6044bcb4c51960278259b541f5081868542425e01509147e35ab1d5d8fb4defe421680fa8043681873d142013212280fd240a703ea03caa10343c9d699607a15a7435749f818ba682a1219418366c1fd465b032dc1d7c89f620612bef89849072cb2fd077c834a3eff020022e997a520461422801148684441e3433e01b381894a354430c81b651b6e85de467d81a0865e20d0f0695c1cc8200233dc1a1c0d278399040042a1219d8153619ff56318f4a40db086d946dba19f019f6068203448343c1a5604614228011487ca4206a0ae0075c443783f2c1dbc054260df8fc341f1c32de454b028de0ccc1509152e0a9b20ac01509153619ff436c21b690cf80cfe033f419b8984904b510b40fcf03ae2150982fa851a054b02a5c1dbc41a002901018c7eb41a250d18867c034101b45f734fc340a848a3707e583e3a0ccc1a240d6905a608008ba65a620cc7965944169435a235a91ad68d6e5232219f019f60cfe0341034d81b14069a06cf834f81896c17f42ea02f5809b88847135d0ba64e29a797876f03f2e0b3cd18854341001174c8d27434a234a90cf80cfb067f01ad00d9c0d66036302ba97e960c4a42fb010902b442bad80942baa0a848a8660a2a33ac0cec0cee054d905750fa0b46282b106505a2a8d6ac1974b45368c30400424b212681f16b20c2072903ad0cf80cf7201b303711a768d3e467f01a081a2c0d6e023121058575d04c48280b39007c70cb787ddc2a191f1c35fa20698d6ac825e87a843d82c2f113eef012174cb20c1f868ca4472230412150c8a4b820532de1afd07e4854322e990ca0a614428d0155014960a460292104351836060e065b032dc1dd60baa075f23dfd188e86ce46cf2367d0da2867c067d833f80d040cf7069381a681a76068c59b3075c42a13041919dc07d0077b81fda041504001dbd040a0bbcbebb0c990fd647c740c68328219700ee407f647bda3dad57ce8daa46d7219f00d000cf7034f360986ada35790cf80cfe067b836281a761c8835ed0684034481a700d6804625391044a8dee9037119ee867c034e01ad013768aea4264bec18200300d910348d3b469f233f80d040d1606b71d12a068072206a1ad6be19ee867e4340a935d0cf80cfe034101b380db40d8f698b054246770fe49afd4d3a1ace42e990ca08c1b030703bac1d7c8c4743672367d0da29d31433e033f80d0408670693835ac0d18256415d7130404378d434334632de5a2a8d14c68c267fe0b103e06437081b801c541309204d875c8214b33d858f8d67d6bba8bf74c410b1607c7409783b60c2f076dc3f2c1dbc4087442d0f4981e540a86585e901541f9e1c88602c405c864d219310bd805f80bbd0a866038a14681496052480f119ff5a1b87b98200a2e9d187e0ab6055b81780178c386a1f4d0fcf202c03f5979868f6a5c810ea79aedc1f501e55016e092c8542452d0263c13769c44069da24fd19fc0a773b050a8645331a0799c80fbb836c21b690cf80cfe034e019f9f324e4087eb4985161783eee0a68256a5efe150a0db48cfe64331d4869f70daa46d5a1b590cf80cfb067f036581a2c0d9f1a07c02c8200211897cd4118608008688068b034a81b2e0d9b06cf8118908c2912b1a17830ac188ea6b4061d220695ddef94a080089bb44dd300bd1a2c8cfe06b5b2038200211896a9c11861856312e08028412481ea12140850145a08008542454322e990ca0bf5c428d015507ffa8c4e0627819640cb4077803b021e2113ec04bc021b0fa30192e07fe4523829280f8287b85be7900186bb6881a434f267b1f16c33dd0cfc9b6b433e033f811fc0d1f06950e9e885b44c247f9e85881f0321b840dc00e2a072783c1d1f9e0ede1feb01d641d6c0eab075d8e1e87fb80a865ff081d89720422215e310f2e87980075842910eaf85432291c149407585d410eaf842d0c1b508703902075baf2bc3b1415090978043607e583e387576387a7bf7054245d3219417f828c1b030703bac1d7c8f0e4623afd64097806ce4a54beec8200212590a848a8643282fe9d149e052803b501d650f0084bc1fd48fb41148e0a4a03dd21ec9086c36071be78206911fe04d4391f0d5b5ad13ee5876f0fe843ae4e4083b8e3e2319e235fb82a122a197f1a07841fcba33b833fe878a5a1b8292877f4fe457f24078a44378d2b87834e408e444d7e80f14be631a498f0682a1212f07eda3f80021b03f2c7a74867c067b836280db03eec09113dfc82a1233b8086c040045432fc610fec8a47052503ded1ed6b6071be78d76d1034869e447f81a000d24c1a20a8484361fb3a33b87e30bf620fed0fcb1e9d219f019ee3eec7dcd0a864523829281ef68f6b5be7becd9f64a16207ea0fd360a848ba643282306c0c1c0ebe4787227d871b24cc60eb88f074437165f82a12abc5f9ace4e05d341001092cbf3a0248a124111fe08fe040d2237c127e8d27433e036a80c988c9a463da065869321a081b5e064c5f298c9a8200212597e56846a046b024e812760eeb03bc0c42166acfc940fd2fc5a0a84851e19f90ceb199e41509174c8650460d818381d7c8f0e4623a12f00d9c867c067b828fdf76467fd2912f4ea0a84bf04454b02a5c1e0e8542428f03f2c1f1cfc1a19ee8681433e01a080d6806ce06c7abf083ae2fa7cb2fcfc003ae41a05499eb2f172873ef51e0f19a34693a34a91a56867c067f01a080d9c06c606dba36e82a1212f01f96058c07c70fb6924b61301092f999f86cfa1b4519fc0682034881a31f6e4d6786254356d1abc8d5f433e033f80d000cf703488345c0920beb609233d3a433e033dc1a4e06d80cff8f4f07ddcd73c7da0387a6915049643282293ce47410016c0e1c611829081a879503e381f96fac21c9e073461d30dee0725039bdb52c2e990bbcb35342fc959285d32c8cc2ef42e9917d605f818250c4a9ae7854e82002118908c2882a300f0401441b3a84876f3eab858b334382a1214847c46247a7d1aa3fc1e0f0710072504a3d0ba2892e454321945672492cc46739dc8820021259162c331e49830cb2862001ac54231224bc2162094a1c92897f9108c081a4455ab4d867d41fa5f42436a91b5c8daf433e01a000d040cf7034f35ad82a122e990ca0be6b460d818380fb40ebe4787227d8097804361f3881f857576198946770f81967323fea162c0c4746cfa74c519fc157e3a773e621e0f0416663f0d274695219f019fc069c03633cd5858b32de9f2a22168086c0542475b0f9600ec48cee09848e409836c10e01d6eb40b4370be068984be08863da16a824b224fd088a10b1445f21628455c10011b1486c646c7ae1510cf80cfe034101a241a3e0d2a03408124110348496423f0f59849fc12590a848650469383568127e894b1eb3234591a2e8cfe034001b581abe77ae080084964248a1241108c084a1b93a26e912943dda1a770d1f46932896c0cf8068206d783269445a81d2174cbe1646932896c0d04e27e092c8ba64248a124108e2047e049fa349d0cf80daa0adb819310bbc8beb27673e030eb906e1696b092e46f7039298fd4150909783abb1c3d0f7ec6b56348a1ea93dd8824b216287aa43dd84d8b8ea0d0920bde40988ae46c19fc1b020343034587bccb9355ba0811c4127e844a025808be82002f599e8ac1001092c882e04150237c13769c44049fa34ed09600cfe068b08be8200212590a848ba643282f6811a3e86904348a1a490cf80cfb067f01a0019ee0d0e069b036280d980685034d036581a2c0d5e034f0c618137689ba5ebf8f6b90804082b0cc201320135c88be45f7022ad188c89660615a332c2a741001174c86505b9002069099c89ab042382f58117c8c464225230e90cdc704608008ba64248a12417b148cf7467d219f90cf80cfb067f01a640d380d370695026ed1374bd7944170212836e6374171af040059c1a1a711a76867c067f0349c1a2c3d795eb302399e8ac1001092c884a040d220ac66d622fa080084964248a12417ac2867c067b8d7ed1a748d3b467d833f81a360d161eb3024fd11d684b0041508be820021259129408df0c0388be8200212590d120d1a034e0d7ed137689ba467d220b810940cfb0475a343c125e70e2080084965a0c0f4787a8404914248211c008e43727040d2486d19ee84b00258819f0e07c347d0d24867c0340033dc0d3cb93e47a2b10066690400424b21a241a3e04624230a12450920894a0415021180960486e0d9c86d1433e01a080d18d03e0b1408a6098084618200a2e9d156c0ab705770fa6982b215e179722bbe131e09bb4bcaa71100d388472033e0dc8019eeccf26e4e206a11743b0807953d1087ff8b17876f01005174ebbbe1e70a2ad8156e055c055d02078082005e005e30c7301f4cbcf9061f8ce150dc20e2a072b815d971081826125c8a86443d82bb933ce8e27438a238a91c56855404fd01b781b7e06e106e3037ac0dd206ee072504a3d0de805d14495a12a8d01c2a1978d6851a02aa0f2a10b1c3bfd1369a8b980dc206e007153cd498c20ba68200a24b90ca2b3b85268a17240b90066142e00251d1bd686de03740376808d088cf518135ea854323de9148c3c1e08008ba65d4a81328132c307b13753a9e630d04015e5a0ba782e92174516fc677e0ad4c2c6137489bb426a026a965b41005174eb86b5838815a815ac30cd0af10542454323e2c0fc20fbe1e4ea33b8153407e445258e1e8783497fd0a84885a1e4203d5909f00a865e4701f9132be0f06452301ef109a43a9e13750a8645258291c14940f0643de21ed1750684d202391b2682a122a1909d804fa1e3ca292c148e0a4a078321ef175041ed208008a8643f22e40878de0f064523014900f78ba910f693385437081b801636f06a0a84bbd5027d0f0a978c88fbe4b2d33899e2d2f16c7ddc36290d8c867c067f0347c0d380d2a6bf7058e614f3c525e2baf0c87c5cf14c7864387a18a10f069e1907e18543219414bfe84fc04fd0f121196e07e14cc4aeaedde84f1150b10340a1f77049643282f0e1149c0a4f0294824dc19540caf07c5a1ea91e8cb5c877a13c3658a13c359e190f569e1903d1d6ba03c1a0b1ccede0d9c8d9f433e033f81b140d3b35ed321164bd05425e0283e2c0fc20fbe03f2233b872040b1b1e032c1b471803bd61c34af0104bfe84004200a1164781607de5cd40e6a51c968dc606ef0233908340412441f8e25440d410057182841a02e3075944674c9b078341639dff42a190dc086e119c924b3114fe774277e2b35e675b04fc4bff0d765dfb8d7783672367d0cf80cfe067b836281a76306d35ed040145d3acd78670a86e10715038dc0e400e4f1aeea98810b8c056905fb873ed17ec05d142d22d67d1c8e8b1f436f02b1c0e2c07180209215e9ad047310cafc1509147e0520051b828edde6c1638672030a7777f3bc703c521f910f728f86443dbafb858d8ef0d614e335f1e0d3bbf59c801ef175f61ed2676e3c1a0a848a8645d321941189c0c4f0314018a40cb2065a07db83f190b1c3b8f1d9ba216809f43b2c44fd06d751e9ebba4451f814800f10b3900ffd3ba259583b2d82a121ff9393a8cee0325236a91b56867c067d833dc0d50306d03c42ce181bce10260495a1ee111bcd82a0a848a86428d0155009f43b5f442d08b98207e86e103700379c1c540e4f1dbb81e217670054243ff233b80c948daa433e033dd836c1509150c8a46052581ff9393a0cee032523d7d1b56a2e9067d817450ba48d7e05bb8ed9473523f7a16548b27446f02aec124e8b3f33cf040042a122a19769007fe4677019291b548dae46d7a19f00d000682067b8349c0d3c0d261afd81e210a480a4603dc2eaf03e0c2a19148e0a4a03e0a1ee175b0326707afa3d3d767a9e6b675b103f5d3c81b841c540e4f1838b5dd82a122a1909f43b2c44fd06d751e9ebb0603ff2ce4076341e220a84b2a403ff233b80c94852006d5236b91b5e867c034001a0819ee0d27034f034986bf6337b0f11054259af0ceb4670a86e107150c2e00ffc8cee0290819291b548dae46d7a19f00d000682067bb8a982b801fa5d5ec10010a848cee0290019291b548dae433e01a0019ee069e35a73386204d054245432403919ec07364737a1ce50ffc86de037081b900a420a3e037901b800df0078843dc2e5599efc2e9d0c8c30c04327232790bf82d0845a3a27f918dc2c7e125cb9a81cd4ac6e896bc10a42094150914deeb2a0c8c39516181092e4543237b80e2009475d64829ec120e1e1e4643a99682691bc28543214c8155eaa7b453d815018bfc2a1910b4043803c42292c1636e59e1f9eeab6751e26ee0d9c8d9f433e033f819eee1e666bee59e0a84bab10988a1510da6c150909903711454709bb9d3a286785d32269c134c05de5c79058fc6c541919309432690c98ba8e4f57817a419748cd7188d069c434f219f00d000dae064d2193118f60c7a40e9069e501521a0018bc73de3e86102c59be09ba85d3219410d388d3b433e033f81b140d9f0f57889f02ef420dc50d4e151c2e4c6506c0e13b71a0c0c6190d3c86800349333c82380491849721b8139b286e102501d918543225fc16360542454323b7c1f96074903ea01fa81dbc0f2a07c781fa00fcc0f8e03a50e8e10a34055405558e92c1fac8cee027d0e40874ac228d1cab8e4492ffc216874a4b26a4493335e8200a3c1d714c195f1cabae27566bce6060800854245432292c148e0a4a0783a3de91ed48438027d0c6506c0e38ae09db82069683008ff0d65318682a122a1909f439e842ab02a7c09f80f575d068e85574588b674c29040042a123c1d147e04381c570e504362e391b0cff86c0870b893b71bba012416e00b935047d8391d103486de1b93a1290a76415091fac8cee0290072ac32be0f075c89261482a12216874080fd646770148032be0f075c89335f8324816b00a84b35e193503c1d147e38ae1c8d86bf072821b021c2e267fc276e377402482e4d41f94b33a187426eec1ed486e107bd231b80e682cd261810a865cbba2168733e8649067b0e77d64d48b67672d04004200a15091e0e8a3f1c4bae2b80b580590187421b8432fc071e039a0e6a073528e474725a1b781b8c0deb038b01c601bbc057a1cd983d5d72361afc0d810e171276e08de1c24a1241726a041a020e02069119cb3361b93a1160094867c20802892e422c88b10119cb1ba020d0251d08248429723d22950ca3092e439b21ce50dbc06e4072381be00ba2b60d0ba504004200a15091fac8cee02900e4087312900e4737a1b840dc0326a0783ae2b832be081a47aba20fc08b20412420d388b8200ae5e81e0eb8a61c4eae55d32be3396041f8392d1eae841246e3011640834e3620914326a5c89339682a12e5b41fac8520189b04038451a39571c890cb54783c1509150c8cf61cb383c1d147ee572125c8b6717b7890a133b0903f5831a1b8412d406e0185989478783a10e00b5838975173360e9c57928082a12c9a90a401e86150c8a4b0929064e44d7b25685d3ac789190c32d145fb262685d3a2e38190c05a1464f217f1313423bc4ad41a080c326b7a0db086da433e033f80d3806b403630dfb8988cc9a937cc2ba965cccb4e190c989a092c8cf7467d219f019f60d1a034e03478137489bb48a101348134e0482565b024bc475c1001174c858919770e26865e432d415d5045802e4858485ad0f068200236291b1e867c034101a700d024c3a1dee8b671d8d0b5a1e0f040046d5236b97214067c03400dff840d42e991b548dae433e01a001b14069e1c4b05de9c7f02e990d0294b835bf0ba6467ba1a050cf806820367036a81b1e064c464d27abc0bd251fa08008ba642640132482442a1909f81de70f19054246770c2b8331286ce46cf2367d0cf80cfb067f033dc1b4e0da6034881b5826e0064c4cc10c9a99b00c4786ef08ce8267217504d741001092c854246770b64d29600daa46d7a56410cf80682067b8349c1a4c13b70248216a86c543f7a0b5838b01f77385f71790a86427e0e1a539883d5a080084014209220fc10348cf7467d252e036d6867c067d86dcdc55c3f2c0870e29a080084020413384e834e034ddc4f4349c0d3c0d266bf7054247d383f591dbc0cee1b22816a87e5436bc98dc26b84dd41001103488266fff0589197737138cb484019b870fca84d589ba8200a15090fc88cee1c2f8e1a50fbc997e022c8df1420942a190aac100e599f88ce82e30dc010ad2ccb20de2072002e30d67d0b44b87c432301160244c17184684dc0270ea150a1a4e0691069db5fb83048aef854d867fd0db086da433e033f81a3e069c033f338382b4858482d930b2830485768caf8f5699d6b1368200a2e9d1cdcb29746df826281316070264dd08e60ac80e151c2d46c5c360455fe174c8c9a462f818b80bbca2bb2b030d8a4363219f019fc0d1f0695157f82b80e10533fe86d85bf986da879501fa80fa807e603a501fa01facb7ca1f950400424b22a190ca0b816427e027e80f488f575bfd383285d3a1945187e0bf61bd9a626826406c5c33f809bb4e2201a711a748d3e49db819f019f606820bcaa12411a8e06b206a3035b811be082a0417840680ae8893f465d215a1096009a7203b37ff4200a3e3c1dbe0f2a03f501f500fcc074a03f4040390e6c8e6e439c2c4d90dbc0dbf06e3017180dcc071907178ded443f41fa1bfdc36280d3c06b66fdd074a6fcd05891bd72c70165dc0aea457b815f1988419f019fc069c035a01b1808008ba64cc2026ed137485de420c017e42ba43b7c0802892e4328adf410b7005b905bb01e641f5c05d04723a392d0dbc0dc606dd81c601bbc041244570233d085216121f1edf3608e404ca2f2b0f2a03f501f51be1410050b60197e0209222b80b8c228842b7339f8200ade741f94a45d42e308a210b540e474cbf01b7808248716038c022b808528c920ce030fa0b488b0e433802fec61f410010b12310019770799c575c2a190ca28cf6033c019e80f420ffe1137066182a4025d8276eb1d63605040042a122e996f02897609dba349d1a54867c067f01a700d6806be0361019f81af406c61bc302069137489ab02130dd802ef419411ffe08e6055f02c78d77410016ee884020473012451a3e8692433e01a0019ee0d8a185221a798c3410016e82375f468fa1a410d24867c067d81a0019ee0d8a034d01a780d6c081a44dda26e95d3c04260267215782ba41001092c85424248a124111ce04710db98dc9c6148881a490da19f019fe84b1068d01a640d380d5706ad81af80d00054e44dda35ec0a6284ce458f018c80abc5d3a0800849642a12dc8009228490423886dcc6e4e30a4440d2486d0cf80681425881a701ab606ce03410153913768d8f04e38297c0992324e188d0400424b2212808fc09ba449fa69d034e41001174c8d1f4349219f00d000cf706c501a78103489bb44dd2132583d416240acc2baa080089ce441589cb82a123f3c1e5407ea1b7f813e8150cb64507eb233d86dde8deb436f0391c0b58433e0800849642a122a6c33fe86d8436d236dd0cf80cfe03410347c0cfc0d2b0248ad8a8248410056d780fd65b5d2206c104c13091b60a10686d5608ce42d601259125c8459022c017181eae894742e8a4c45362e04a40723a33f80dbc0d2a06af038d81c7c13b7049fa2c7c092284904473823ec36e6225e47b52c96c2624340807bd214b034be4ab66d56092e4467a11a1112c40560a8484fa6c8b040147eb2da890dc206e0071b81c8008248b1f0200adab10852084f02d6333d8ce8237691bbc86de06e301cd81c96092e4328a16b105d41ba80ddc071007250da4109c0369a02d6103f8200ada58cb4c1049205c1b9a0802892e442702339113689573631040142a121e916cde854c025c825d8276e8d27434a234a90cf80cfb067f01a700d7c06ca0367034dc0d8c33585b3c8d9d4209436ed0dbc06e6043f2c65038889b0204dd220fc611e486e0a8484fa1b28a36ed0dc486de06e301b981bbe070603828cd5d0802892e4543221f9107e084e1841823391ed4a2f1022602928155e8947423e0a9a914f60c6a2c890401454321049107e308307b5229284604884e0467211300b584b32080084965b1a032691b548daf4ac8219f00d0408e60238833dc1a4e0d26040d224fd276e68be0800849643170317c457614684a5c05605276614a74473011c4a4cc19416c2e3418064d278f818bc0cba514921b691b6e867c067f01a081a3e067e0695b33c95f48c9a82a1236a91b5e9df8433e01a0809720cf7069322d19b06065185bf90db99dc28a4d268cd7f42a147221aedcd7e59db42e9919ee8681433e01a080d380d8f04dda26e9132c8d3a14b4098f141f13b7670735ab6ae90a8645558403933b0892a517f87368497219451bdc0e4a0867216e00b72173a1d6eae9e1d5f0b06044da20ec577419451254999343792379d171c06de0370819851bd6c4360802b0d1174f09ba426a2d3585d3233dd0d02867c034101a700d9c0d8f0df889bb8d7435ae86ada35790cf80cfe067b81a441a76ce0e655035c5442fb5bc85d32caa06b78b06d421a01a053700868204d39ade87ff8c80564bc0d8b43632312919f60cfe030e01b100d700b8b02bcb2338cd1b4468d6e35a786933383821b357489808496c69b4342a3a3519fc0cffb212864d218b818beab4e0cf80cf726633161080305c65c350d8a036c23549abf2722169a20cf7467d219f90d02867c067d833f80d0406ca0367036a81b3406da06c7867fc35d40c4a4625a8d50698a0fd642a1219410a4032b8137f0c9bc615cd5c96aee86061aba23ce81f360ff76a9907a103e883ff9aa64150919dcd5b60a848f0e03c5233b80c0c05201a2a8d434334604624230ad2286abe86ce46cfa19f019fc0cf7069db55185d3231291896b27c0dff0d5450d38869e433e01a001b1406cc06d70cae02ef410012058a75744158211c40d41509150cb53003f303f591f9e0cee0303014806a1a34550cd18d22868a634f918b183de9148c33b4480721cd91cde8739436f01b840dc806f2037c290582a122a19174e86514306018400c24066007fda3d7919dc060602900d1546a1a19a30230ad22868a6044e1a7c83d390f8089f70523029e813de87014381238190dbc0dbf037081bc80deca4161a4e8d2a4695a19f019fc0682034e01b380cfc06c606dbb501860d9bde8cff8312918968ba64e2227151366414684f92be06174cb43a58d601a711a76869e433e033f80d0006cc06cf836b818948c4b595c0c9f02ef4a38130a43f3c1facb4d31a6b8668c69b404964230a42d0113e093f5a11042c445be5d0e391086814e42925f8344a4c050cf80d8a45bf0d2a5a66125b82a123fe919dc1ad05a6386ce899f22df8543233d80fccd2ba698a312e0cf80cf7391134bb0ca113011a6084619a3634ba824b242d0113e34220d750496da124d1b0c3bc19410d129a7a433e030a8efec2e9d1c9e073413692c1c40c8a1b08193f092e45432d251155404be04bf025ec0f040ec703c083c3c0f120efa03a08251d1bd68dee437c21b780dc206e407330393c4da487391838b1ed876f81d29a48c36fc38cc1f500fd40f8f0783a2a191496058c68dd040045d32d14c68aa342b02312118568c2045202280d08835d43475430c88d510bbc9bfe06cfa206919fc0d3b3309040046252933c1b3e881a467f020acb59c3ca80fd0ce42174c8c4a4625a1860d75c1b691b6e8cfe0341019f81a56d0be1496ce420db086d9436d219f019f60cfe034c81a701a6e067e036306ba99c241a256554ca82688c99ff436c21b691b6e867c067f01a080d12067e069581189685e1186654004624230ad10035d4321164ab06c646c7a33f80d040d2a0340b42f97c7226e913546ffa0db086da433e033f80d38067e036306ba9727c1001092c888e02231c628230a12592168089f1a1106ba8360417434858893f8200212590d8c8d8f467f01a081a540681049fa42c440d436290d8c8d8f433e033f80d040d1f069501a0599e4118908c2888e02231c66871530b8849727149865c2e9d0ca28e36071f039380e6c0b1f05e7ac7b0168c8c6733bf0651464fa32790c68676a125c865145c702e3c0cc28947431a22c28200212450920b33a4423077cc693c1b841b9ccf1e08009aea5950036291b1e8461433e01a081a3e06810c03891b99eb8a8682a122968140c0c2b44dda76286cb415a42bb414918b4424b90dc096d64370817241bdc339b53e7094784972c2f10dc096d64370817200b92ce6a08028440440d887f8693a784d0cf8782a0a84852105a79574839b21ce50dbc06e4072381be0c76c2c6d2a4471499c3c1638631abe6a4c2acb4a08700c0e0b081c458328a39281cde752a614a1006092c8d27434a219f019f60689068f8343c08c2b36b0921056902e3017451c8e86de038b01c6119246874328c37b98fbc1b841c9e307163ed06e04b6b21b840b9031a52599097e0ded30df8723a39290dbc06e106f58379d9a047148614e30b84370837b999f4cde84ddcc1b466fa26ea148e0a4b07bb2c6183c0ccdc84ddc1329857c21ed30ac1001174c846257c70b93c6264882b02ea04ce8200212410922884a0417081a82002c48c5d3412c0455c12591b569590467d8252c0d5814c60a8485203b8f047912570a4b628514a90d9d326a46dda1b810dbc06e10723837b98fe48c09119e845839b306f2037c3340820022e9919ee0d8a665d0ba6435a235ad0d6c867c067f01a001b140d9f06d7017792926312a0a8489f60437310882d8b2ad8c6b8dda872531fc82e305a2824821245080084964238011c8a4cc2df80c682cea09208400424b2124508e21acc293305de4567081a99900b07849722a190ca2852a052b01d690fa28aaf42e3016b01636780624c01c620848206a662299a34693a34a90cf80cfe035a01b380d8cafc20a848cee19488ca1d31accb28230c1259174c865059790cb890cf80d1f06ad81ac00d9c0c4b462521864186c05de43632363d19fc0682069501b680d0213b7065d24dc009228490466588978279224fe65deac634613a4d789b832e6835a235ad48c8867c067f036280db00d9f46a904004575a2ba9157e67ae174c86b906c50cac82ef4ca44174cb287190605de8200a1b800e3c0412447b8b3a97b7b05985659048856585de97b7b050854322e3814fe0c860ce90ba642ef217d9936c1a251a2c868c4d3d219f019fc068206c5035ac0da294360a848ba6432821484657005de45f58186193842e990ca085d402f4830e919ae325a0c320acb15f732ac150d0a864555a8e0989a892b8525b0de989b100e833e01b60cffc1850099277ea0dc206e064d505b2185387148617240e20d128d164346219f019fc068206c5034ec0da2716a08028e6f516da1b840878043a2a7b0ba659458312d2c228d9f45ed16b485d3217a817ac14e915d70ba65941a17d817dc4ac6174c8c4a52320367d15d48cfe02fc92e685d32194117dc061805f5826e90d38869e433e01a000db00dae065d2331864b4116427b41588573c79ac4c288401421c821dc20941509131e0a5a04ddabde8282c1001137489bb426a1ad185d321b39647a4bea150c8a47052507b1966922fe818dc7866174c85de591e8312d18948c2a649d0c4a424b21509174c865042ef2186017dc09ba434e234ed0cf80cfe036c0357819748a4e0527854e820021b391b3e867c067f033dc1a7609ba44dda26acd68c1001174c8d8a46c5a363d0cf80cfb034101a700d9406ce035d036680d0209ba44dda312d18948bee190e82069099030ae08008847021302698ffc434ec33084c46150c89fa027e03d291eb4b201430a0132496dc312d189486142265040046c52363d0cf80682034e01ad00d0209ba457529c88d8842e99226405de46252269d825424b9163605d142e401724634a251e0b8c05d14723a39290dbc06e1039b01cd0193c8c9f45d3a1945190c064460d50ba74328a31ac0c680bcf4321066185d3a393c0e680c9e464fa191084b41b391b3e867c067f036281a76ba7a092c854246c521b190cf80cfe06ad834a8276e5d4216fe256a1d6c858e1f4d092e45432194514d604ac322d0542427d010e01894a4cf6379054242a604edd34c4312a1b3eb195629f0a864328a2dfc0ba48e47439221b781b7e0736073b0198514d606341685128c86c52363d0cf80682034481a700d02c58a3ba419460a84869c469da1a790cf80cfe03400352c0d520d5e03490c4610a9c891b428109fb8cc1b1828693a34a90cf80cfe034e019f80d8cc61a4608676254c0a8c61fdc28e00f1507040707827fc50bc2e9960da09ba51a72100113749984615f0a86453382e9d0ca2ac9814570a9800cc2892a463501bc91bcc8dea436f036fc0dc80e070707039ac13fe0c9f56690749050bcc4dc495c1001092c848002582f4998af8a868cd1af8e8215233f858d875c83d2227dc7abc24b90ca2b159128f065146f5a37b90df086de037081b901c8e128c439c8c510330c2e990d9c8d9f433e033f819ee0d8a069d872a00bbc89aa1375065146679a34858da614858d840fd25c6092e458d89345333222fd02e4873944a3ca37c49742c6d137424b9467208ef128f04005366272203a3626ba150c8a7a17bf02abd125492e30e2130e843708379c0e68c3ae163689d6098204c2136f058c4c4104bc12370651545709ad4603c866146f3a2df92fcc15090a72289e4b761946125c865146f7039281cde09474cd20b9f8427096f84972664d251e8b8f02e0094782a123b196206b100454bb0c382a121239152c247e1a3e86914349219f019fc068006c50367c0d6cafc20dbc07080a330ba758388c3c45b4215e208029cfb583882b1c15de8ada0825092b4477a34d98388c9f8497219451bdc0e4a073784a3d0ba28b7e05bfb0b6985e024b939081c52185c224ad125486e106f703928251e85d14255025ac4a3c15e115de8ad702b602f3d0ac8104a0ca2b0b84370837b81c940e6f0947a82e02e8c1509153630bf33ff06464c4d06d84a96a2dc8525a6148200a21d810f4104a0dc20e4f039a3079894809478264818505edc8bfc6f5cc1c4577c2f3d0ac8985a09a8206a0ca08cb6065b83a6c1dd619894d3113b78200a6f680874c23a08008cf7069b01b60103499ff0473012452f2a86904348a1a49362e0cfb067f01a001afc0d9606cf81a78137488e6611b043c0825040045d321008330804180264026b917dc0c4652a10c2b82002239c09229795468fa132898bc1328132c081a44d585de85d3ac1c44da48c9f4577a15e10bfc0be7179f1b0a174f05424537813492fdc100110be043410350bcf4633866182a1212f0266212420c0c3eea0c0c1d8a125c8a86496621b841bce092a582aa1210125caadd128f26151829a162130a42c587ddc2abd3a1a785260a03f5a08a011863ac024ba0a848cee1805224b96092236d128f12e71b3f0a864328a8ce50dc206ea037e038681c940e6f073d84b315ee48a9e164c09ad409080b8f180f225bd173e86f246f321bd116fc06de06df837180cc28e3e039481cb0603a0536423d02c6c0b04045a02c0022680ce885a2464702cb91fbc4148200c2e9d187e236642c1011680b0004790f3e21689191c0b2f059702f3d47ee93150274030582fa419d10b04499a5f5e07e90ea401e500a8484fa17f18c00530a417a05e7c10010802892e45d32bf910dbc06f20495a24a911bc048402430251d1bdc86e103700104908f02fe842ac015680fa48faa47b3a2d2d595cbf951f768b4b1f952afa56052fdc125d092e56c28bf295fb2092a437921b781bd60df617e009478200a24b90908048604a3a37ad1bdc86de037081bc80dc0092b42092237808f0ac06080292cc4f3581b841bce092b449522378090c102056030ba7424202e3c1254aa31437921b781c6c0e3e039902c7c0b4485fe02c002a1912de92665eef0400424b21509102e040c0235011b01274093b077581de0100e080e024c024d81db6877045a5814800a8484fa4beb092e42c709b4d33b0a428437081b801bce1d7b517e837693a1a4b5a0800a6cc4e4401350defc19f019fc069c033f01b19727c3f290c623daa0ca285c234d10542451b8f8686770fd6849722a19120e0a7a29fd1d851a750650465b2d95853d8648853f01724155eaf70173f2a7b45bf2a8b937706518497215090ca084a002520b90519d60676067701524152e0a9a17288bbb95e480ef703e801ff81ff407a003a903ee80fec0cba436c21b690cf80cfe034e019f80d8c2f3e03f22bd111bce86e10388016317a3c118548b61182150caab015630aaf8495a23b80f72858c11820b93c3b142a19515c1db8179402abd5d3c07b94477024ad0de48de6436f036fc1c0e0e0e0e54026ed1374898e0d7a828595b541ec2125c84a902560255977bcb9095930092e45d3a1945515c1db81787211d811dc04aa02548b228179e8644154ea32ec5594b4ea189e062903dc2b3503e0c2a190ca2892b43792379d1bd486de037081b901bac0716038c038f81c940e6b0ed682abd5df085c00330ab505090cb466599c9cb212568de646f3a36fc0dc206fa0725076b44ad446c4d39c1005125c8a8645d3a3ffc1fde07f9074d01dd00f340f9607d783f7c1fec99ff436c21b690cf80cfe034e0353c0cfc06c6173301ed95d1e88de023b012a8095204a8174e02abd5d3c2ead175b824a90de48de646f52b0bc0dbc0dbf03720b15d1b760e7607358b42808248bcf441f82fa859a4acb65d5f0fff172781d795d5c8dda436f036ec1bd69bda18b4283e2cae11a208028fff072721ca10dbc06e406ed01bc81b8e092a4209210a8107e08cb169a875e82002b9e85d3410051ffe0e1e438821c455c9006de0370837180ebc8dbb06f383779632c1001174c8fff0495a1bc91bce8dea436f01b840dc80dbb06f58386c1c9c06ee0388039ac5c9e075e573a01f8145541ca802ef226e9137689ab455105701379a595c125c8a864328a11a13b020956044b02abd58aa8672161a05418543223b814cc092b4379237991bce8dea436f036fc0dc206e40703838d81c7c0e4e039b038380e200e6b160b8aaf82c40b909433c2e995a6aa6cc4e44026ac137689960bbd0401470f21b781b760412441fad3595582c6a84972b8c90952092b43792379d0dbc06e1039b039283b5aa19e17be327e46502e9e0f5c9a881d7d2d31569802a19593028ae16f8a12183b700aaf5433ab87d08ec092b46f3a1b841c942e190328ab76d70ac19455afe2dd44330a17016ebc15a42d0c1630ecf41941197495993bf905424543219455bf48cbb053f8b5fd08ec092b46f3a1b8450ceaac653962162016fe2d8516c10b6205b162dda427c02c6c264cad8d16c7874387ddc19450cc2add4423b024ad1bce86e107250b339433c2a190ca2892a43792379d0dbc06e1071b038f80e200e4a0557aa19d5bb82d0b4328a32ec19ce272c45a322dfc58fc19450ce4b42e0f588f5645a587b08200a12180b40b3460802865156d0024a90de48de646f3a1bd10dbc0dbf0370837181b760dcb070381c201c360e3e039501cd81c4c0e3b073b039280e5804124330ab3381ffe0ff645d3a3ffc5b482cce03f022d2c1fb488ef02e08b698179e8adf5b530a7a13ff2361431c02b2859d44cd418de2cea0ad805a442e3286785630bcf8200a24b9090c041246dda1b780de40e470495a12a83468a19e1d7cacd91eff0ba6432823138189e325a1f548b4b0fa50f2b45a58f2683fb23f5d16963efa0ffc8fde45a58fc683e821f2116963e2e1ff487e145a58fdb8328a19c808028a864328ab5b8125486f246f3a1b780dc20dbb071f01c4008248aaf467395fa8200a24b91ffe04860209236ed4d6a06de16ada1bc81c8e0b3f0495a12a8173e0ff647ed22d2c0ad21f8208028a864328ab5210dbc06f2070f024a9155e84860673810491b7c86e2535a836fc1b8c0e3f038e1a358200a36ec1c6c0e3e020922c7c090c2d1e174e865143390339c4e2e8c9e42fe05a485d3a24a9596426180de50cfb1a1f04004e4402069099426ee5810a8674200a2a195a08881b023b024ad0de48de746f521b780dc206e406eb01c580e3007360388039281cd60aaf55632b431150c8ba74328ab1e90c840ce70673029fc193c85fc02bd02c6c08b82c3e0ca2acce0cc30c670913066a85d3a1914193c8bfa0a31092e45432194558d4ac8a1671a32ec58f4864214fa0aa75155e88ee029f029fc125686f246f32379d0dbc0dbf037081bf81c0e0dfa0380038381cb4272c44df827fc12ae2bff37792c9a56592194559b4903d4370839bc0cc285c034d32cc3599b19a313cba722009a86fbe0b183b6e0a0cac8f144f1288174f041245cfa49806ddc1700d1a410050c880486154ea10490b801a611b770542451b828ec3d8c194511dc092b4379237990dbc0dbf070381cd81c1c09ff0330a31a828641001174c8996026510488200a2a190ca2892a43792379d0dbc06e106dd8372c1c360736038803928082486614557a1700173e8ade02c0810b1339e04d80a830ba745e7a39391c9e8728436f01b840dc806f206f70371d37cc4ba46a7c2e99176e07e14ea38ebe85d3a2ef858f42c5746338170058bc12260335268f80e748e76436f036fc1bd60de64df3092e45432194519762a664339019c4155e8710438921b840dc80de70393024ad09542e7e150caab70e7a82abd558caafa082492e411970650433f2933d19fc0c364acd04014733239ad0dbc06e406dd837a8820c1005588a1946174e865156262303c587c867202ff0198534662bbe08028ba74328a2f3d0c102c3e4339019850e6c8e6f436f01b840de406e0208304015379832794db8092a47352104910ac0dc607158aef85d3a9bcd35de8c6703040c9f82a122a190ca28fff066b014f814fe067207bf23d6d4de60a36089081f81395004d204dd21a711a76867c067f036280db00d9f227f0ba74328ab02918d40636063701985179e8b1f0673819c8193c85fc0b43050c4cf909ff85432af9012568de7437081c40155e879415fc286785d3a1945187e09d64274a19a0e75c279c4dfc1509558c8588027d03e9c0fd20f8e07e5ab0392868c4b82c607e18543219450b800661453f8f57862f018c1569c32690c98863054bd0496449721509174c8fff046f011d811dc08ef02540ace01fde07f9074d01dd00f340f9607d783f7c1fec87b647ed228f80c620c9a46d5236ad0dac867c067d833f819ee0d27069f8352c0d520d6f035c81af01b1406d80342835180d5006b106bf036181b2c0d5e06bb8367c127eab5042c40ad9c0bbc8bea09848ae50574a852e052d030aca49412590a848ba647ff8141944bc04fe429c031ec0a9c8a2a4cd18257812be05f905f70661458bc100108028542454322e9d1ffe0b1603af211a11bb48ddb4377237790dbc0dbf0370837181b7606fe038b01c601c9c070006f3840f40e22041245e7a24a91efc8aaf441f822b811f60856029c031ec10348a2a5573813581e9689be052d0133116044c240a84ab61429703ffc0b7c8b160800840142a123ffc141e850644cd8266809fc881a47a5a14e0107e054e42092668c39b21d7a1ffe2b4b4984855e420c86b1a0a848ba647ff81779568207e0427d0312d1894a5564a3f040042b804c2455a68c4b4f048897d4a8484180ac3040042a122e991facab19158da28f855f42b28158a215600ab40faa43188326925d82cae174c865047ff831380c500ca607ef232691b568cfb06bf036180b7c2caa0f700f675629040045d321304130e1da71e572af01571015094c28858c1583a1528147c07b2076703dac0f688e8b4acb0542557d0ac0455e20ede12bb165f824b21941149c052803e421ec90c628a3e092c865045b582db81fae8f6b43188326925d82caa13ec1d7208028a8642c40aadc39ea0aaf42092ab18820440a465d42e9d24d489bf427a015e82c2c2c6d182418241e4e856915df1d0d555b065146f5a1be10dbc06e4072381ce40ba285d242e412bf922b26358328a1bc80e420e470733024ad173eaa9f0c9d04014d34a1b840dc0762e0ca286f246f3a42750dbc06e1067381cd8ee8c24b9125684aa02e92391d0dbc0deb4df3092e438821c490dc206e406f381c99192c24b9095204ac39d3092e4328a251d2598a33c06f5a1b840c9c86de06f381c841c8e092b42e92333c0b34170a125caa90437089cb109540b7f0495a37991bd48dbf037201cc01cd68b9e1bce0731039a024ad53be193a125c8a865540a1b841bce092a44b5025ac155e9d03173f092e454321c401c940aaf44b70b9f849722a1925382a6a43708379c4672092a44b502abd1c3e871246df81b900e44072602e10b9f8543219450e200e6f3c2d092e531329c5c0dc2092b4255272c8200aa8ec49741005125c8a8645d3a19410ca28fff063b89a8c4dc8291d42f202f2c183e0612033001d380fe40bbf032f01fe1538007c053e409b501ff68cba45b3833d853e829f65513a29984c242a31424201218128e8deb46f721b780dc206f2037006c1c209424b9125486f2436f037ac1c6c0e3e04a3a2c7c171e2d1a125c8f6f54ffa1b841bdc0e4a15078251d0908092a4379237991bd486de06df81b901c7c073007358193918ec8b8f05a322cbc5cfc12590a848a864252014d01e9c8c2a0625a1b390da0867c03400349c1abe093f429c29c28200a1b801bce0731039a024ad1254864e538d1d8b85432a778557c1005125c8e1e470fa1c410dbc0dbf0370836ec1bd6073006f381cd01256892a432729c680824890604a3a23b811de31da14dc26c145d322fac0bf00c4a436721b410cf8068006938352c0d520d5f14e103dbd13f6261214e2824a90de486de071b038f8163ea1d60a8488fb051b85128814a668d4d0c24b9150c8ba6450d82d6853008649067b09c2517d605f8062521b390cf80d2706a38a66d0dc20dee03880a67c155e8a6e053d829e8128e8f5e42520279921bc8451075fa2c6d191c2a19153c29910487299686f381cc40e68103d538d892b849521bc90dbc0e07038416fd849722a19204c8a660370837b8128e8907049521bc91bd486de037201c201cd60a2f4284864e854323fed5290257603f12a59d153c092e454322438125486f246f3a1b780dc20deb070381c201c940a2f44ff22998128e8b8f02c605d1849722a19174ca57045f5817e0189486ce4487019f012548d2706a381bc91bce86de0370837ac0e200aaf4537029ec14f4094747af2129013cc90de422883afd0b1c40e20a848a8645d3219410aa20aa712b822fac0bf0063c0625232e91b3e890e067f024a91a7606d60379237990dbc0dbf070381c200e000e0e0517a27f952420f4e46150148045da0c9a43f72316808f40a1a44c709b782a1213a9131c0520136f0a8647ff8a2250aa20aa7144b8a40d16d4079807efa404919ec07364737a1ce50fec86de037081b904f9006f2037c03ded16b4092b546e892a849722a190ca28fff137f0a3c90b7205ba03f82a19819ec0fee53e401ef9121c092a53040b468200a2a19174e8fff147122628098c0f36467b040390f428e6e53e4036fc1e3c8709145d28a4146e2a2b88074759011dc251e514a24ba0a848fff145983fd94f900f7e52b7a1005174e86504328a2fa80c780cba448701988125486f246f321b781b7e0dbb070381c201c6c0e3e072701cd81c1c0a2f428ca2f3d0cc289fe466f82d190b488b1f442b818e408f468c6150c8651433c833bc0cc287364737a1ce50dbc06e1037201bc80dc006f84df326f7207b0fff145082d6943442e994ae08beb05f78919016b40fff074d016b8499a1f82150c8ba74328a3ffc0c5807fa467b03ff94f9007c245ad024381254999b145f0ba74328a3ffc50d48bce062b832fc0fe807fa54368a1d0467c0ffe53e401f09121c092a437921b781c7c05c6168d0e664735a1b780dc80dbb06f5837a937cc2d9816ce25761f8f286445ad286785af0ff687ff8fce87ff82d683f8424b90ca28fff141922da80b7005b903a601e640fe08cbe137f02e7d1c8e8724472521b781b7e06e106dd81cc01bce07340495a24a95092090e0f7d04004200a1509174c8ba753e403fb94c4ca6d2032722fa8177c0fbf42ef29c681b148412451b819f0107e069c035a09c8840d41005174e865047ff8a025131404c6074301e601e6ca6fe140603c794f9026d4065d21988503e27311e4f0ba65360a2fac0bf00c4a4367236791b3e86d15365819f019f60cfe034103aad1a4e069a069d81a313cc424381254999b0a31092e454322e990ca0865147ff89cf04fb40e9a07ef83fd94dfc27c807bf22438125486f246f3a1b780dc20deb06fb0381c0e1007360388095c117d605f8031e0312919748d9f4331033f80cc28d3b029f028bd155e89fe453309d5c128e875e45cb8116093342e990ca0a7c602ef236291b16867c067d81b380da80c4a466ba7cc82e001630947c19054f909b0624c01746204c8baa0a848a3a4d6f0ba6432822fa817d60bef02fc031290d9c8d9e46cfa1b450cf80cfb067f01a0819ee0d27034d034ec1ad6068c13d389d044aec27a3431f031ec197487e4433109b2d3ccc1259127c2576130a874893a0895d84f1807e447c329e70121c24aa1bce86e1136981d893346040042a129b3139100a3b02312137108c2882b0e3322238267419410c780cba433109d4d4edca75713c029e054da6858e4e71090e0eb10a864328a24a90de48de7436f01b841c0e0708039b01c404da6066143ac214f8145e8aaf428409fe854321945125686f246f3a1b780dc20dfb0384038f80e6c26d30330a9d5c0eb0853e048702e384eaa05194f3e2136913d498d20a8485204d990b8e02b605a48543219450f78890e049521bc91bce86de0370838f80e6c0e4a0330a2e380a7c05d142d222bfcf3e417184c28a4d10b2f29c6075dc19244e4a271e539a26c1918204af40dc206e03af70bea138809c5d37c42e994d828beb05f789191266c2a190ca287100725039bc155e929d173f0dee437089c713134100110d60aeb420c09bb8495a9c5d17d49b060c9c8479023c0c7688d88aea85d3a1bc91bd486de0372039381cd6988e174e8dbb46e3a1b780dc80e660394262385d3219410bbc8d8a46c5a19f019f606ce036a0312919ae31fe174c86815267a1a0817d66b7a1256a6f6125509074d9b0401449721219367c37a94dda86e40607839ac64f419a42e142e9d0de48dea436f01b901c9c0e6b05e7a182064f42e990db086da433e033f80d9c06c60e9c8c4a85d3a36ed1b8e86de0372039980e501b0a193d063e4d83058e207f073413132303c64f4104909080476128f1c881375092e4328a163833b0a2e6121428c100cc2848405c71f4985d3219410bbca6bb46c52335cefdc2e990bbc8c7e4b570d8b863d83f2d31ac9ac849741140113e30ea1b7686e0436f01b840de40dee0495a24a911de75da08008542420b0106018568a5a13950400424b22a19174c8650428d02aac14960a460292099b40bbc8d8a46c5a363d0cf80cfb034101a700d9406ce0687835980d740d9a036a01a0418968c4a466b831f94c6a9e0a02db02dbc1d2e049c07b5a3ded4ce284020265026dd205884d20e44072a0114e0c3a45678afa82002206909a822d2136f040045d3219410ca28fff05f5817e0189486ce46cfa19f019fc0cf7069f8351c0db00d3b036b098ec0f4207f603a903fb81ff60ffe07fb21ee51f0c863e04dba26e9197484ca04c7872203950066205ad0206909bc076243f2210800b1c22e60278819850f608b8e117485d18328231ec0c780c9a47bd853ec3d8c97dc328424b9150c865146f701bf00e200e4a07378198514fe0b8e093302abd3b5a251e174e8e4f039a02f3d193c8bde0c9d0ba742b48171815dc8aef42e8a2f7c1c8e8bcf436f0e4e856b041282c601719303415f02b4431b808f4064e4495a39ad0dc837aa0c8c090e02d2224a91c7c86de0de51f48049721718332684860242076784a3c1719268c150910dc04bc091d0542428e051289498b9f851f8ec692b3a19492bbc2e990ca0a5b512b3a33580ca41e0612bba17a02af225b803262326919ae0c7a062d017a418be0630062521da12c2287704767236790da085aa067d81a000d58069806af897001d4ca25502a1219451ffe0c3f0763225e8204c854e4370814b00a628e5b0737839dc09c00661461702df83354194510dc0ec6481321b841c940e6f1214866186d5236b946ea95d6174c865042ea091590ca4066212cea331819940c9a46d5a1b591b5c8cfb067f01a000d620d7e06cf81ad816540c4a42b1017d857342a19174c86514625a8bb41b3e8770467f01b580c988c9a463b82fbc18f60c5e0cbb21da11d9c85aa12bc221b81d8c890e0813224a90dc206f24737839ec0dbc0661471f02e380a7c05a44cc9a2bfc33a491747534913c5d341d252b2c19f00d0006b2035b015a057341509174c85de46c5219f00d9c0c4a42900782915dc90c921e41b6865d43f3d2b04100133461d31420b046282a123f5919dc24ec529ba955d0db48cfe033f1ca892aa254d82a1228f922d42e990ca0a54c45f58186019748cc64a77254b12679ca885d3219414a7e951e451a174a174c85de46c5219f01b5493c60ca08cc6066505968613817a419748cd70325236a90cf80cf73951054245d3291f84a28250c1294017791b14867c036701b481b540c4a523aa1480f0542e990ca0a51f12320312915d48d9e46cfa2fbd23542e990ca085f605f58186015d48cba435b233180d000dae0c9506d8436d219f019fc06b4036701b1847be312a174c8650528002ba90d6886b65232219f00d000d8a06d70936c2ef41001174ca4f84567017d848c824cf0d448aeb85d3217791b14867c0367036a81894a4ee42a1291e0328415090a408aee174ca4d70625a1b391b3e867c067f0349c1b140d6b0e5402bad49ba24c8526612f58cd188f70e98c186017d60cba4317064a867ba19f90cf80cfe036707064625c2c6c451a174619eea46e0cfd1ca815d504004cbb25845159c6a260800849642a122e990ca08fff06770312d32ec96114367236791b3e867c067d833f819ee0d0e03470349c1a5e0d3f06a38361c1b140da7068d834b81a8c0d8606d301b58492005de45ed02f5c157e1579432522069152c0544054701484147c0a3a042581098084808ea11fc8190516f422770336026f91fdc10010a848ba6456702fbc1034864c513c81058105e0418054b01510151c0521051d0273c09bc909a174c8c2702f5017a415d6a40748c906520f05228e920b415090ca08cba515da335c147c0c660c95067c067f01b380db4917a19f60cfe06d301b580c94a27947fb06b446b5a19f019fc06d806cf867fc62542c6c451a8a22104e206a0a848cee122aa52e0e544522117742e990ca0a432121e21948489805de515d877ec6c541001174c9579121ea17a419348daa46d728dd40cf80680035901ad815cc84220ad1147e39510ba64328232e93c14867c06c5081d00bbc8c9a497b906485d321b610db4867c067f01b381b5406c60a198c4b85bf1a34881c24b8c49541259174c865047ff8175015960bef0a8e012040c9488aa06332331c0ca4094f02e223fa85d321941481605de46c5a1b1919f60cfe036a01b680c828ffa174c8c2702f485ac8325419410d6886b6433e01a000db00dae065d2335c32544e9c32543318633428fc2a14535812ce24fe0ca086520c830401454322e9d125686f246f32379d0dbc0dbf0370836ec1c9c0dca038601c4008248bcf4557a4c5441f4335c320c1509147e05424290078a85d322bad352c2baa08008ba64575a2ba9209c041602ef211890bec068c4b300c4a8200212590a848ba64328212f010dc237d0e988312d1894a3a311d8219f019ee0d5a06c501b603552881a449788ecd0bd4153402ef22ba90c300d6b465d214f0ec241001261a8846265d0400424b21a241a3e06b411c7a118508c484914575225980848094a24370ba651cd02bad15d485ea02fb08e150cf806b00ac506b446b5a1ad90cf80cfe0340033dc35528d160349070d8231412590a84868403448347c1ab604624248a153909c86c4608008ba6467b83628103485de447f817a8997455f815d686b446b5a19f019fc1aa9468b10b186d521b590cf80cfe06c501b601b3e23541895040146f5a37b90dbc06e1037901b80829410051254896f4379211688a0c1005174e8c3f020922f3d13fc0c1711ab8150509b2146209b0042c44f58bfe85d321941186c0619065d241902ef426a82ef424b94672094746f5a1be10dbc06e4072381ce40ba4a3410ba319f51c8f230b0ca30a4b1fad08560b0b0ba75199865184972399946624b5a080286e006f3824a912568906209f062a062b064e849721cd11cd686e10372039281bd405d144b5892a83272327917bc31da208424ae0af41612125c8a8645d3a2f2817960ffb4787a33d816ce1038437081b801bce092a4495a75ed46080dda46ef21b781b8c0deb0725873f04a3c2df80b3406614338864e825a0947856f030ec2c2c24b9095089fa080288cf4e75153e836f03768ebdc24b933b0892a4254875ed0ca28dde495ea37180cd24b9608f405b133b10a8643d2214c87b548aec6254150919dc1d2318971d010a850e47481722cc863b064e839b21ce50dbc06e406ed0391c0df040d6174c8c06030005de90ed0ec6839b239bd0e7286de037081b901bb406e0037c1d8184c78c2b82002564109209df8423919f38723a392d0dbc0dc606f583778ec0c391c2e942c78595417200c3c161a150c8a6b3c49049644e52283d08e8094a111f0ba6432828ac0197486d8436d219f019fc0daa0363074e432642e990ca08618066b8177944ec193239500996137704ca10350d3f026f1e0082a1219411a8e06d8065d230dc14ec13ca092c854249db8153914de053a027f024fd08e0141a0ba485d145bf12cd8328236280db07dae19349d860a0d0e4b514323718115c0dde119f05c602d505d18723a392d0dbc0dc606ef0233d08d0845833ad04aa0eb70468831e0cba872721b7872b41509147c19323432194225d6362a080299d8481fa1b84207a881b041d19c9849721cd91cde8739436f01b840dc80dda037001be0119e9d6b202b04964328214a027f43178507c12590a8484ae29350ba6469324f050d040beb06d7864c85d32194118ee0cd71121a19f00d6006be036101b380da40c4642f4831990870224402b0859487ff85be8200a2e99174e8d8a02ef210e00bd00c5f076da79f80ee0858e081fa79ac0dc20e2a072782f3d15ae1974020921220cb1c2e990ca08d1f4348a34990cf80cfe0341036281b3e0daf0f59064c901ba3e9c0a84a16c064d236a91b5686d646d7236bd0cf80cfb067f01a000d040cf70693834d81a8e0d4b0354836280d9806d806dd035180d5006ac06af0367c0d3c0d2610ffa13e8cc4c1001092c854243282873043ac21da027f04c2443b68886044383a181d1e0406109b214153bda1d75054383a591974902c421c010d810b40748439f2163816be1cf605d323a29135c8bee02fc2111909fa15282002125908d408d6123d0542454321520439ea06403b421488767413f8276e8505426d0a1b10c7026a80a848ba642ef217a009f40400424b215090ca0902c426a0134808700436042d010d010348442044383a181d1e0499074521d210e7c965410c90865d0ca4053910ce81539433c07444298a14000a4c8e16470ba1b780dc20dbb03771df1830a04e682a121520123409170507827ec513c194119748c27062322bd861d42e9d0ca08c7a10ba0cba8200212590a848ba645d3a194108d408d6046b83b280ed8091f448f22168151604bc0513a3a9913540438063d017791db68cba42f40163816ae0c27081c25a790dc20abb07150393ce7ec4c241dbc85921a3e8d26433e01a0840e88daf3c470400507a085753312a07046cfa1084b5a4100142662136109f88549276e8d2a4e22233f8084204343435040050a72108410945e520800a145433e01a70205884340e6202069380e26ba08008cf7069b02069135c8434318b040045d3217e0297009ab0326220691b5c84342a910a8643a321488745c1001174c8ba74318831780c60202a08162216808420434021c010d842148bea05f70522029700c4a440d216201d0c0e8f039f23a590e908b5f081c21b841c540e4f05e7a2b180ad22bba0a84854e466f22968170c07444ffb85d18200212590a848ba64328217791b1686c646c7a33ec19fc0682069b81b680d0209ae465d220692b320a7604430221ca1ec135009a409aa1038083b118bc0630101fa0628200212590a84a0b745458152009780976025c8835d0cf8069c0816210d024368442044383a181d1e0e8a5067073e86a581aa440e889fb063d01931144e8dae448b95488497219450d3806a208162272810b4043803a221d212ca80b570f34a37691bbc86de06e3037ac0e6c0e4b02e8a1749171e6d820800849642a122e990ca0a08d42210221c100c04991050019310a220c7a050f881d10cf80d1f06ad824790a9c95b703321d2682a122e990ca08daa46d5a1b590cf80cfb067f0362840e88d460356035780bbc8652029c815390bd253820800a0840326236a91b5c867c0340033dc0d3c819e0800854243282144418f40a1f103a219f01a3e0d5b02482153908680664040d2699065d42e990ca08d8a036c1e5b820023a6c331286ce46cfa19f019fc0cf7069d82069086840b218f4798e0800a048092d0400424b21509174c86504ffb032e90a720c7a0326236a91b5686d6433e033ec19fc0d2706c5035181b2c0d5e02ef252494080054e5023211a811ae14120800849649dba1108110e09ca18571fb40a85065046a7a1aa10cf80cfb06c501b601b567dae0800849642a128039081808d6046b83bac402e84fa10110804d3e888650434e21a790cf8068006c501b601b5c7dae3b1c1ec644dba1a711a76867c067f01aa41b140d9f0f578514864d236b90d00069e3e891ec644dba78e40d38948920d1040042a1219413fba8816074d87fb509f409b7434e234ed0d3c867c067f01a001b1406d806cf836b81934864c4f579dae857d0c3a8cf41e6985d321b610db4867c067f036a80d8c0c9a4f13064c82a1219413d8c84fa04dba1a710d3c867c03400352c1b1406d806d7013f83c7c1d8e197505424fec213e8136e92d93313049642a122e990ca09f3a4fa307ecd0bac04fa04dba1a711a748d3b434f219f019f60cfe03400349c1a9606d806cb035781b3e0dae09db813f80c989d5f0ec7024fd19748a77066b81539188c8a5a185706504fd2a4edd1a4e8d2a4695a79e40cf80cfe0341076381b5406c606db9f6b8200212590a84865047ff87de419348daa46d5a1b591b5e867c067d833f80d040cf70693834bc1a9606d80354035dc1b3e0d26027f076380a0a9d88465d22a3c150e0a5b0239024fd1034847e024824cc426e0042004b3a336c170e0b1718950650462f018c03ed484fe46a5a1a991a9c867c067f01a001b5406da06c7078f865d412590a848ba6432827d440c988daa46d7a19f00d040d2706c501b601b740d2602ef232e90c301e5a45438296c140e0cde449fa12c848f42e993e98863c02ef27d2c6c547d14328419f00d387d12128e85d149300deb8fa19f448f658cba8f638542832821a710d3c867c034001b601b5c0c9a4f36064c8f5507b191f4e05424f80832691b548dab436b236bd0cf80cfb067f01a0819ee0d270354836280db01e224697035dc1b3e0d2609db87c79150e05303b650ba6432827c5d18f60c7a02ef278d465d410010a848ba6432823ffc394685144545014e411fe0cba440d278d411be1ecc42ef212451994133109b80311937a4312e08008542432827b9c0c989ca346d5236ad1b5e8a870545814e40cf80cfb0341033dc0d5206d80f11234b81a4c0514465d223fc198e1ecc1035049642a122e990ca08c7b063d0798c276e1ecb065d21990198e0c5b02ef236291b16867c067d8347c0d2c069c035507120127e9ecc0daba2a284dbc7998200415090db0867c034e013e84dbc1509174c86504f42013e8136e869c469da1a790cf80cfe0340036280db00d9f06d7032690c989eaf065d2335c0c781432188d0ba643282331818b61d39188d054245d32194113f68d4b4353235390cf80cfe03400356c0d9c0daa069501b681b1c0c9a432624edc3d1c0cba463d0335c0c781e8402ef217a409f4311a0a848ba6432821990198c0c5b0f4087a100bbc84fa292f0a8647bba14887b3c15090a1c04fa0a9d05aa05ab87de8328a1cd80e7877a20ca08d274695234ad0cf80cfe0341036a80d4c0db7064d2193109fc8c5e3b5d1cce45c796d6881c253b4ef8c20bc248c237c129e882709230ba64328234a91a568cfe034101b181b6e134b0bbd0400424b22e990c988daa46d5a36bd0cf80cfb0341033dc1a4e0d8a036481aa01a4c05054282218c008e0047202ef224fd10348618023f017e908441242174c8c9a4326218c00c78177a0a848539063d04110ed941001092c8c5b0613832692d3c97a046d5a16f0094c0cfb0ac821ac426e004140ac10630063d85de82e0066a863d064c824b2349c0d521c48127f0a864328a1c401cde1dd9155f07040385027f8517419850a802abe25ac387a0ca08d274695a19f00d0406ce06d5036dc28ea312a3bac19420ca08ccb033215768328233680cdc064c497b8c4a8e8185d183282351c0db075c60db032ea0db0959118950c4b4c2f09cb824b236a92b20867c02381bc1833e01a24230c1005119e9cea022b041283188239cec4415390c988cda0a7906740cc30542432827299136e869c469d219f019f60d47036c035183ae00cba452f9c3d85350661853f022dcce6c1b381b540c4b46630c9a873786690947c24b9150c8dbb437021b780dc20e1e0947a12b0557c19410d388d3b434f219f019fc0680036c0367c1b5c0c4a4625a32690c988cd7274f0e1e438821b780dc20dbb06f39da2832821aa40db00a26463d0cba849722a190ca284ac05359a6883708dee82a12237811dc0f1b451f1d898200a24a9125684763b1704014328a2d68399c0412423b024ad39d286f2484ea17000dbc0b8e3441092e4377037b8cf5431783aea9d861935048608250cfb1a750631064d228391b568cfb0d510cfe0665835782a741005125c88cf423421158115e674a080288cf4234210a81074104a0908251e0a848a3e062f014b8282c32e90a848c3724470dde4cb285d282bd05868200a2c6c119e8468445702258209467a02e8c10051254892b4483102084b71d5682a121941147c0a5b064d219310a9c8c5e066d0cba849722a190ca2896a02a0024a90de48de7436f01b840e6c0e4a0330a2df85cfc14802a141941196c0cb7074d83bac33128fdb46cfa74c519fc0867055f035ac575c1f20d3f42fac2ef410011b5486d646d7219f019fc06803a33040043672367d0da2867c067f01a0819ee0d2706b581a30e8ac32e924d0177a0be02f3e0ca086ce46cfa19f019fc06d8036b04bd865d4211c230c668c230c33dc1a4e0d16035b02069236219a3057521090230c36a926761b5a169669fa125c8a86496621b841bce092a44b5825a80ba28aaf439321b90389414800a848a3b0f73048412551cfb179f096b0ba30ba74577217f02bc4739c200c36b864d430dc279424b91b7686e0436f01b840de40e4706f7024ad3774174a17cc185a112e11a2125692e3251f083a020f04e98543219451bd686f6436f036fc1c3c0e47038702abd0ba28ce70a83092e46dda1b810dbc06e106ed037b808d0844c128f09a604d39cc38497219450dc096d6437082e381bdc0e6f0947a66904a3c678c20041001174c881a4988a33dd19f48681467f019f019f6068206cf81b680d380daa036a0363c205885de45eb05104188c8c96461b86418435810c433c8040044359bc3854323aa913f43c5a0c988daa433e0352c0d5209fb144d054245d321941189c0c4f03ff21f0519dc06060290029bc09a40c9649751bc08dbd0512824b215090ca08a4e03e8233b82a741001085c086610351add35d506f246f3a37a90dbc06e10372039380e6c0e4a07359b0f820021509181c1bdd0e308118908c2888e0e33219f00d3809ba426a0206938788cfa447f014e019f606aa144f0400424b233dc1a4e1a7f103504004344a34590cf80cfe067b834ecd8d42e9935d409bb4d3d2312913748bd605f705de8713a38a91c5686de0370837181c9c07360725039a8d87c150911fc05380a250c0e15cf0d274695219f019fc069c036306ba84ddc30a84e5c10011034921b4d898cf784558252845f41001092c90b104a50206911fe246e36f41c23433e01a70137486200d752362d0d8c8cfb067f01a900d40412a1a7e0d4706a58369c09bc09fb0278228990c340c3718fd06da33ff0689468ba19f00d0006d806af867fc2a741259380a150a092c8542434201a241ab608be42a722538225433e919f634de129c094a02a724cf448dc30e8184e311a0948251e174c8cf7433f21a050cf80cfe034101a700d9c06da06c7826ed33fe05de45eb0c4b820022e990ca08bb7060d81838188e86ce46cfa1b450cf80cfe0341033dc1a76068c0868881a83070c4782640111834cc26ee174e8dc74dd821b900c100c0f03940bcf86070fbb830c8b17820021509174c8bba03a801de00f829b5d440d229bc09a40cfa4de0233ec355410c440d46e9cde04349c49fc2e990ca08c4f03148a2682680a168da61bb98255094782a122e990ca08a6f026906ea113748c4f03149b3586dda1b812dac86de0370839981cde19de251f1b92080115920d53040045d3213501354081a467ba1a050cf80682034e0363c35d46cd2150c9b9603ab227dc75742a1909f809fa0f4504fc1eaf131144dd26d9519fc069c46a5019f019ee0d4b03548369c103489fb042302899203a09e6430d0c7e82002206919f48cfb068781a90af141aa50d54867c067d81a701b161aea1375040042a1223fc11fc081a490da33dd12ec6c5619ee867e433e033f81a3e0d2a293709ba4a9e0352c0d5209fb0a25094745c719a4848b0a27854321d8109f83d7e150c8ebe427e07ae82002362d1b1c8d8f467d81a000d0406aa06a701a04d94c6c1020041001092c8542454322e99098204c204c30261c101e0eaa44db213f00d38878c433e029bc1a1c0d4703548277d2bc484b00a2512ef144d1b051377040042a12134814de09ba434e219f019ee0d4b03548206913f608ff0a2504004d8b84c4513748cfe034e234a80cf813b7067b8124111fe206a103484d4137505ac0ba50d1f497c9afc833e011c4cbac19f0111c698e1294112a084c206a174e85b202e92174533bc8c0f03040bcf831b0bcf85b3811e0495c13242ef433dc3324206a1a4e8d2a433e033f80d38067e35ed0d1f4349219f00d000cf7034f026e908008ba644d3845080bbc998410350645179f05944595a331c2df418502ef42e990c0468ca08008ba6442f810d0103497434340a18080c08068206c785de83410d8f8328236290d8c867c067f01b380db410610c3b927488a1026ed0990206a174c8650460d8183831242398157c67ba0d3c99ec09210d1f497c9a8282df05968200212590a848ba6425e06aa50cf80689068d0347c0d6806ce097a2118915d68aea421201058243684b0022901239092088eb454b81578189485f62443049645d3233dc1a4e0d8a036c024fd33fe1a94468b21a3134f48cfe0341035ac0da20aeb4575231290bd405f60bbd0400424b24bd108c4889e025802069082c082a0575a4ca024742af840d4496c24be0c474b2d912b8982269c8174c8c07030085de844f093f83b803a580f5893041d7506894346219f00d0406d803689a2e833e0d278229046186c521b191b1e867c067f01a080d120d2a0340912b87251a348330a2e385cfc34ed25da118a24321b6a0d12118a2b22349e0dbc0e4734690ba745df017840c6c1a5703272321c345a693a08028e664733a1b781b7e0dbb07070104911ec68c208028ba74328a327d244c05f00d1f0104911ec0a1a43832383d0dbc06e1039b039dcbc5c19451b7686e0436f01b840e740e6f2f170b7f02e602c7c2d0c17185cfc635c713c18102ef41049133e286a08fc124233fe312e174e865142e0019850e6c8e6f436f01b840e0c0e66072782f3d0c6c685a0e6c198616ce05b21e0d0e6f0330a3928c70c19f840d4351c0db0101d19750401449722e9d0ca285c0025502869133e05f002092326d0dc08c870370839bc330c1005174e84c402630a1684972251d096c089b08cd05424328233ac899c1b610db4867c067f01a70262284c8137706de038c0584823f081a8327228ac286424b925aa194615d69328092306800d25056610350947445788cf8cb28dde881fa2bb90dc238aa29705d8e0868085f0bb1a52e040d42e38330c1945193e8c9e4667819c4330c253c49fc24ad25c640fe0802892e46dd837ac08248896128f08ae119f04d9056f042c8497237b80df812dc128f0401449722a1908d08dda46eda37790dbc0dbf06e3036ec1bd60df6039b01be80e220e4b02092403833640947453d8241ca71424b9150c8651423b066a5095805c00557a14f8330c2a190ca2895a42e8229ac966c1700330c12590a848977025d093f87c703eed0eb88b16225706f2436f07088497236ed0dc086de03708376880bc427449541001174c865046a3836280bbc9132060f0547427942e990ca08c1b03070c4682bc8afe84cb89bb867f0d3b8200212410922953b32c9092e437025b590dc205c906f704a3d16fe251e25be312e1a3e124616be0ac715dd0b5702b4816911c7c8e3f436f036fc1c8e0e6e212f041246dda1b780dcc21fa1b8c392e2a56206a0b8c0b5702b48590c81fc1001092c854245d321941319884bc05458152012ec04b90c6b0641d102c044204430221c1d360806020304f0c327e994542ea017a4184e5afa0ca09595433e036a819348cc62b37142c0c98856550cf80699034e01a880d9c0daa04e70311919349599462f175985d3219410ba8143d430e064410cf8068e06a381b6013be8cba4a18832692f408dab436b233ec19fc0d1b06c301b701aee0d9f0625a645109a4120a0ba492610cc3091f4c88a2c98ad043ffcc8442e991ffe0d760367036a818968c9a45eb8594458bc2e99276e8d274695234ad0cf80cfe034101ad01aec06ce06d501b181b6e064c464d263d517545106174c86504c75a306c198c0cba431e03e9c2ef41745171e251e08008ba647ff831191896861c0899215600ab20574162f05c80ba3092e45432194514f6053e04a3a19850df086e40e7306de0e6d040045d321308130c074204078537d276e861c09360694820022e99318a8404040782eb80bb45e5e174c86504c4d062983162189443070307817540baf0623260190d9c8d9f433e033f80d2204904248a237cbebc1001092c8886044383a6c100c04060ba085e5d0c3412f8298b0400424b22e990ca08c1b0c4a22218110e0806020305d0429965e5e08008ba64202810200bac05d92efb040049e18124109229873446f85d04300c861a0a5c020691094084b0423055390c7818764c3fa19f01a8e187b09e3065046d503269198c5d220ca08d3f036c01379185432ea188c8d9f467f13118200215090ca098264c24861742f141518065d25f3d18b617824415020b82fb80d3f06c501379226409cf46232412c6a341001092c8ba64a83053e42924147e0a86824fd2db204de447f0206909c2082f0b5e056640bbc8c464ac88d8a832825908307a8ccb04e304f291a7e867c06ab836a80a628a071935049642a122e990ca0978a0c0fa19f01a4e0d3f06a3836281b74093f426f217792264053a0258012c8185409e6465d217e066f45fed3030178a0c0fa19f02fae8c27300b054243282356c1b54054e464d229d89d3c1001174c86504665860150cf806d206d503269140e05e906332566411cc18064a5c05315108c206a2f865d8e092c8ba643282349c0db017d7449fa32e90ba804b028890400424b22e992fc894f9049fa11f8096008fe0a1605fa90cf80cf70beba20690ba8082f2d9d065046d50525c0c988c9a433216b282a1219412f141518065d25f3d18b617d7433e0356c292e054e429d163e824b215091a4e0d4706c5024fd2264053a28ff0542464d236a91b5686d6433e033ec19fc0d27036e0357829a2153a08008ba643282203c081017b0460d818380cac0c4643672367d0cf80cfe06d381a440dac04904a9d864c820022e990bbc93c306c52362d0920867c067d8212811fe084606d501a900da8101d29cd0650464d236a91b56867c067d81b600db80cce197507942efb1793150d15490923154909210706470721b781b7e0deb039b0387c219c53aa0cd41986092c8542436c236dd0cf8068206ad834acba8419410c5c0664062f05d60475c1001092c8ba6432825d91102c0886044383a6c093205de49e1851101b1486c64248a19f019fc0d1a06d501b6819348cba431703178475c3e9c08008ba643282206919ee936d433e0306c0c1c06ce188d04ce1377049642a1234691a36867c067d8349c0d5c093f429d054e82a1219410ccc052e059388eb8a75854e868f81b480922847102380c6682002497c40d42e990ba80baa05d581758175c158a07e584e9826da04904248a5bf02e388400424b2101811fe16d944a585c8819348daa46d5a1b590cf80cfb067f01b600db80d5e273b0ba6462d817a42d4815180b59064c820021259103496510b56a2218110e0499045d051102e168630062f850c511d686d8433e0d1a832823ffc19348daa436b219f019fc0d8a036c035dc1b3e113f465d2309cb68427f8517c1001092c8ba6432823ffc17ae05ea0abca32691b548dab436b219f019f60cfe036c0346c1b0c06dc068b035781aee0d9f09ce831190c380c37065d25b64103484420443022f8162e855e2b4104004203011f8b1f436ed0dc086de03708391c1cde425e188c861c162f0400424b22e990ca093a602482124511be082e0b1f212c011fc16bc42f48309c2c840c9a4a22148b8b55a316c2d48064c4b59230dc188c8d9f467f034ec4ddc194119748641436ca33ec36a459c81f965a9608008c9a4b4f236bd105c06822bfd169a0eb90daa436b219f019fc06d806cf9441864d22f6d1b568cfb0d910400424b215090ca084bc0b4422938149e054e46ada35790cf80cfe067b81a441a76081a4a960491820021259274c136d0248212451034882a046f858f9096008be4344a34590d18867c067f01a080db006d603688510464d41001092c8542422102218110e049e049f01cf9097808be4344a34590cf80cfe036c01b582862326a0d041b460b183eee1ffe0fdf42c60fbe898986d187ff83f7d0b1c3efa1ffe0b1b058d07e087ff81d210b1c3a6a092c95fd0b2621278127c576a2c78964802002580040d41001105c163f0359154684ff850c8a9f85a485d3217a40c28540a0cf8547a092c93de127f0400424b215092c00081a4b19224dc093804b909d304918a9482e990ca08c9a462d817a40bd81611458b058611a3e8691433e033f80db00d9f0623230dc2c3c0fcb19750496432822938149e0529024d15f982a121245123e8a8b02a4025d81f96583e15d692de189704964328258290a5213de284706504b02a19f028e68caf2bf30d06034201a880832953a08930cf74ade8cfa8693049182c48509525bc2bae0adc169208008ba6467b834381a8e06b206d3820692bbc064c464d217a40bd815e24aef8247d0d208cfb068381a141a8c041944e5844984efa13c10c3811520a2219060dac8dae467f01a00a9141001092c854249b684f78274c142344430221c100c0406024c851102b7204914545850f50c3815bf0a18832691b548dae433e01a000d6406b6288b06d8436ca19f019f606b406b314458ada219f01a340daa0a1f8c9a832821ac80db01431065d23269184e0dab436b236b919f60cfe03400346c1b0c06dc06cf81ad8284a144602a123ffc11d68b7b02970cce8acc85314a1ec1941186e113249340cba86a383628226413ca0cf8552a0cf81b3a1b548daf433e01a081a4e0d262aff0400424b2205c08d408d6049d024ec1dd60778295113b309e084edc248c1001105e04160248a4bc023142e9917ae05ea064d24bdc625c1001092c8542432824cb9261a8aeb4258022180d688d6a46b5a1ad90cf80cfb067f01a001ab40685068b035781b3e069206d70118918948c4b4248a193112940cd704150112909c8054e45278144013bc14f20c9885fa46d5219f0364c1a704dd41a490d00069e137709bb469da34f919fc068206cf835b8a9041b84390422b820941b80209419f034e423fc320c10010a8484e644e5a20a80a90124608008ba645670212c0bbc849046c5219f068fc20b84ddc239808e4319a1b5486d646d7219f019fc068003590367c0d6c05744a128568834e09bb842384f085d321779226405f909e10542453b030dc188c86ce4368219f00d000d2706af84edc2a7419411a7e86a1433e01a000d9c0db626bb054243282199014be0c9a426f236a90cf834fe128e8aaf494a0deb862f0cba84a5893f83282349d1a56867c034101b381b540db7062323269186e0664197506e10dc114e5125d09db1375100e155f0d6e4341034f84ddc1904326437ac1bec094742e4811604b7c1398298c1509151604b909dba1a5119f60d0f03520115080fc1a141a5c0d4604a7a272c224412590a84853a0543824fd094c333a0c3414c546d5219f01a8e09a709e30ba6432821931193485f8031e013c51a8e86a4433e033ec292e86d9274f0650467ba19f90cf80cfe06d50525d0db44eaa174c8650462701de01934937046d5219f067bc4f0c48fc2e99293a8beb0326236a91b5e867c03410349c1a4c526e276613c109db84908258854e840d211f849fc2e990d9c0daa062322fac32642e990ca09488062322fac0c30064c465d236a90cf81b620ca086ce46cfa19f019fc06d8036b032e90c781932096013ca0ca08cf7433f219f019fc06ce06d501b68188c864c466b8cba824b215091a4e06b209db824fd0962054e46af233f81ad64f360800849642a122e990ca085de46c521b191b1e867c067f01a081a3e0d5b035801ad00da40daa069501a04193493b709b801241092293c9049fa12c408fc054e440d21990140e08e618cd055e02b4057482a1229d8186e50f6174c935f0ca10c5f031808eb85d3213c91a8e86a4433e033ec0d9c0daa06c583119193485e90bbd0ba64328217a418b60cba42a1229d8186e0c46427921b390cf8351e0c38058918950400424b22e99276e137002482124527fe867c0359036280db005de4a06236ad0dac8dae467d833f80d0006dc06af01ad89e941001174c8650464d217a417ae0c5b065d230dc188c8d9f467f035ac9c341001092c854243282355c1ab606b4036701b481b541394464d224bc0a74047e02a722069140e06640473020bc0a628c664575a15d10c28058902b4231191acc8c37067d81b6465d42e990ca08d274695234ad0cf80cfe034101b381b5406c606db936189ce824fd08fc081a441782bad0ae885890ad109c609bd0400446f811c4103485620425857489d3218680ca08d1f4348a34990cf80cfe034101b601b3e0daf2757049642a1225d8097224fe0ca08d274695a19f00d0406ce06d5036dc188c864c464d218f0198c32ea174c8d1f497d22e991a4c935b4341017a41b5e326a092c854243282252c094c054e453b032e918b64afa08008ba6468f8356c0d6006b406d50326927068cfe06b381b180bbc8bd70575a15d10b124cda0800849642a1219411a5406da049fa25d80922894b046f811c40a9c881a453b0212c19748574462d85628200210c010d4206a174c8650467ba19f90d02867c067f01a080d9c0daa036d0363c193485de42f48316c188c8c3719750ba643282347d0d228d26433e033f80d040d8a036c0367c1b5e05de462323269186e0c5b1975049642a122e991a3e0daa02482326912ec0c5f049fa17791a548cfe0d8d0691467f0d5e833e033f81b1406d806cf92228425856885d3a17c898cc30380c0c1f920800885b0219081a82a1212f0162c086e024822bad0d2486800d6d0fba03fb01d480ffc07a003e803fe81dee07e443b124c183d84177918be326a17ce19aa2610150a0cf80cf71035099f04cf05368341068c856d85a28200219f81a76114210350b16043704bd125dc2bae09f4150a09f009f61d5d0b1626090c0e088884484225686894346219f00d040d8a036c01b44911417790cf8362a188c92d80dad062e1935055e0bbd0542425e021b8162c118625da1a4625d21a721ad68cfe1a2d12e81b57067c1b550daa433e06a9867d8d7e867f034ec4dd4392c2e9410a849541b846f3c2e9d17ee0bf60ce90aea46cfa33f86b5c17244b7c26ed18968d3b467f0d9f8723a41244a3c251d1bd686f8436f01b901c8e073902e8a1720330c24b9150c865146f701c401c940e6f0947a251d0ba2896e02e502abd0cd21986184e333a125c865146ed237790dbc0dc606f581cd81c9609474330a17282e8c2ba913748d6e43410d3e849722a190ca2928207eb21f50251886e10388039281cde128f42e8a170009580aaf46738661849722a190ca285ca04b701985155e8736436f0e1e83708e4a8543227e83d241728330c39281cde100e0ba50ba7472781cd0179e864e45fb8c9f824b215090a9c84b112370a86467b0fd683ae21718163617460abc461e080084624230a1104113e08a6092001e50938415090ca0906108998c4b892a0496c24be0ede22570cfb035204f084eb22f98274c1b1919fc1b6a243a2a1a150c8aae080722e790e6c86de1c8f0ba64328233dd24ae4486174c86504693a44450cf80c1b0307102d85d321de0175605d802002491810348cf7467d219f019f606b006b3015888c3c1001082c11154573a1a5120a615a208008ba64914a201c08080416088aa2b9d1a4e86944695234ad0cf80cfb067f01a080d9c0d660363036dc20c2056842ec113f8902848601dbc486e174e85ee02f88c9f853b04f08830913f85d3217790ad090531b17048402a0096f82002401424b433f833f412590a84865043b203cdc0f3c093f4693a34ad0cf80682034201b381b6e1061065d219d818968c2a08950496424c047dc0f28040042a12206919ee867c034e01b3818968c47454b918c820022e990ca08c1b03ca0206923de8bab2243040045d32194110348cf7467d244850cf80cfb02ec032980d2c06ca06b311b2824b21509174c86504344a1a291a2c868c433e033ec19fc0682067b8349c1a7e0d470359035bc0d720d8706c501b601a5c0d4606c3036581a7606c003688418422b0115b45dd819600ef00bab02ec0329822fc093f44bb846bd0a88054606252276c236226ea2308461e0800885e2099040047ff846181034886702228468d157c0ae745c5015a10af241560a84919248cfa2978615c462c23382b9e0e7219861ffe0b7a04a7a237c232a0c4a430e056882a123ffc19dc16a20a848c4b4623a15240c38118b230f04ee1375040047ff820bc16f4253e0ad02b9e113e085e2295054242c9016441856888e052f094f8200212590a84892f029d0114422ea8402042f11558200215091034886708b4a1870188e8c4a427922a5c09bc84e21377040042a1215a015ce8416020c026ed09b88a9705470312d18948c2b44ed1014820022e99214044fe0800840a03a8113f8200212590a848650449fa14e808a2112f040d244fd0cb011440625a269809b889df427104de82a122a5c134c26ea0dbc0dbb08250ba64328244e50c1c113248320cba82a122e990ca08c4746252306c0cec32ea174c865043071100820022e990984098613bf0400424b21509222a081a444f8217808c290b404bb893f82a122e990ca08cf7433f21a050cf80cfe034101b380db40d8f220b04964433842c4216824fe0a848ba643282349d1a548d2b433e033f80d0406ce0363036dc20c20cba433b041901894861a0bbd040045d321ad11ad48d6b46b7219f019f60cfe0341033dc1a4e0d8a036c01a141b2c0d1606cf834f820c210ae44030201c080808670858842d0216c10ca486a8312d18948bd621b5049647cd01fc849fc17244a3c1509137684dc454b013b8230c10010a848a97054d81189105626ee0b8c1746125c8a8644bd812f84a3c12590a848ba6432824308127e87f1032a10bd82a122e990ca087cc0655017790c340c47462522a6c08c48446185704964841865082a1212e808a211860a84897702228462820021509174c90750851a205c1dd607780834217790cec41da08008ba6484aa13040984086f09b906f246f3a1b780dc207360725040382e8c31ac5e7c1001092c854245d3219412102081a444f8217808c284ba04bb82a6c18968c4a460d018680bbc8659032d093f8200212590a848ba64221022181d3607500230217791536061a1895049645d32194117540bab05d70419020d0106a424f024f865d4100120bc206a092c8650449d024ec65d415090cec0c27189705424675830dc62541509113e085e045fa118512ee0a9b0625a185022541870114c15fa19f6359a1254892b4243011e42094219c157e2bae10ce206a19f6367a09bc13c20dbc37ae0bbc881a46c7a1a08340c19f01b5419320954174a0824848612550e6f080710388200a1b801bce04124242892a8377037b81c9404684467a24b90ba285d2425b0255c4a3c1b786ddc1b38623c15090a400606137705424297028d82a7410050dc00de70495224ad090a047808250542427c09df82a1229d8186e279a0a848c2a052f89cf86f70233d08b0251e0a8484f913950b6a03e501fc80fe80a86480086518200a1b800e080e0f0209227fc08f0285a1034893f433f233f8695419e00cf41986

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18273 22368 == neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 84 ||| pos 102 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 84 ||| pos 102 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18273 22368 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 84 ||| pos 102 ||| neg 103 ||| neg 107)) (b20 : f 20 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b56 : f 56 = true) (b84 : f 84 = false) (b102 : f 102 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 76, 86, 113, 168, 204, 207, 215] := by
    by_contra hno
    have : (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 84 ||| pos 102 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b38 b43 b56 b84 b102 b103 b107
