import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 37935634358277) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 40134925950983) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 112709673787525))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 88520954929301) (leaf 119307280507029)) (.fork (leaf 88520954929289) (leaf 119307280507017))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 88520954912905) (leaf 119309428007061))) (.fork (leaf 119307817394313) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))))) (.fork (.fork (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811120685952352403462))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 31338833174537) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128104447402121) (.fork (leaf 101716168319113) (leaf 128104447385737))) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))) (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 33538124849165)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))))) (.fork (.fork (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471)))))) (.fork (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (.fork (leaf 106114751783081) (leaf 132504104607919)) (.fork (leaf 106114751766697) (leaf 132504104607917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 33538661720085))) (.fork (leaf 64325524299813) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 65424633258023)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418967)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (leaf 4362592305)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98530627489893313900199942))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 110514274869385))) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 51132458639373)) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 114912724033677))))) (.fork (.fork (.fork (leaf 130306960662733) (.fork (leaf 121510062301325) (leaf 130306155323533))) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945487) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 53331750412365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412361) (.fork (leaf 53331750412305) (leaf 53331750395977))) (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 132505178595533)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145))) (.fork (leaf 132505178579089) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (leaf 64327672045637) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206597) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 53332555767885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051153) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (leaf 15504007331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 65427854647335) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (leaf 66527500738601))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 132507192107185) (leaf 141303419363561))) (.fork (leaf 132507192074417) (.fork (leaf 141303419347177) (leaf 132507057856689)))) (.fork (.fork (leaf 141303419314385) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511223) (leaf 66528440279095)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393817) (.fork (leaf 66528306077785) (leaf 66528306077753))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (.fork (leaf 4260159) (leaf 4292927))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4260199) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4424077))) (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4538769) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4506021) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4440509))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (leaf 4456897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (leaf 16107462768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))))) (.fork (.fork (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (leaf 117661435084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))))) (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d299d5888ec26a5339610a00494a65f920bc69c94c7c9c3f8e38809894c24b4619121298fff85c6c2b3616030449498a6108e094715984a8a627d20a3c9914c56f4147922298b848872428a52c2984ae87b342b9a1efd1f20828f4286a1d8c9fe4c2d6c16f52fc98aad85a1a6f9338d113e4cba243bb13bc98ef2854442bf2143091e4c2b1410253dc98488850c25b931c430bd1874ca4b9308010f2e855542e5931c98e1a871024393081d0a0e8a6c25d9309070e8389b262ab61f5b0f9387f1c469122c9857a8b4c4599316350e204d32611a21c409264c7d6c3a0d38c989f28a326100a168e9864cdf442ab616870f938a9043f8e1f5b053d8741c5c9123498a518f90411452d498f2e8290c3a66140d0bfa87e8c117a17110bea4b92612ba38d10eec8812447121cfd047a876f414792c498ef2857e442e1244989f287ea4152216309824c20d415e920498a008e3443bb22389047a877342f821ca10e2048e262802095d0f5a826d44b130a3d0ff48710253131de50a29855cc3ae614d29744c500412ba13e90ef48aa26147a15990e2048a262a16170b0b7986fcc2f36081b180485972611314011c68877643d321be90e2049c2628021ce105b08710266131c530429894447a420b229a84c2db452e125098f2e87ffc38d6171b0f3a871d42a7a0a029b04c797428a61f5d046e8534a6413148f0b4186f7a78131f6904424b0262e121df10af8873242c520b889804c5c2428a61c9d0a4e82e242c3a14d29df8c256c2eb61cdb0aad87d6c15b60bc70a538731c548129f18b818780c147921f18a008b20429c228009b78c8004388126f18efc87c3a75e30a511578c7844171132f18a4e8b6c245e3092d15204f3c63bca145310b8858742a16170b0b7986fcc2f3609ab0a6982ecc2e293b718435871ac66e316f30ef987a2c5ae30b0b0ff5895c62cba397190b88297252e31cdb12808d9c242e3170904188f1c42861367184ad85d6c2ab61f5b04938529c76c13c71849485b241711347184638b8c470e31f5b0f9d8a18260e3155b049387e4a7f6314010b9d87cec2ab61f5b0f1d85d6c47630b091ed8c59c438812db18b848514c143a1c1d14d8c2e2429a60b8b0ff98716a5d6314910fa44dac62b521de49358c707429a53ab19c588742452621cf10b9d88a846963155b04938ed8271631e3b059d8556c15b61f270b938ed826e631d2d0b1a87cb456631c530ace8e982466316331e98c7acc29a52d3184ae873d415ea15b518704a4c63e121d090584873c461412e318a0087c242e8e08c70e638556c3eb60adb0f1d87cec39b61d090584871c42ce23fd18fa4873c4388137d184ae851ec178e2ed095e8c50042e8e1cc70aad82b6c3c76147b0e6d82c243bb221d18ee0871027da30a610f874bb46294608a31368ce3443bb21ebd0e7e828f245a314010f1d851ec3a120aa11c68c4f94100a15d89868c556c3eb61e3b048387cec39ea28610b508742266a31cf5057a8228c294614fd0b5e828f272a3140105e387f1c2ab61f5b04ad85cec2a761d0712c84a9462802174704638731c2ab61f5b056d878ec120e1f3b0e6d896427f2314010f938529c154e155b0fad82b6c3c7609070bad822ec4b230af50e208a184612131918aad82f1a43231e851170878142c261e9d0f394ea4628020927059385c9c2ab614db056d8256c160e0b3b1e204c24617820b089048c50042a761d071b88c74242d421cf49d88c2f1c3f8e155b0fad85d1c3e4e1d2717d04944612b6175b0e6d8556c3eb60adb04938529c398e2fa09d08c5c2428a6086b0e3585bcc3be61e8b0bcd87fac77c2165d052e8ff86283a081d1bf0c2e24153a14d29df0c5c243bca1ea904d482e227bc314530fb585e6c3c9a39e18a4e8534a53c31fed0b2e85fd4728217ea9770c5bcc2f3536e1853589b8637e61d9a9d70c5bac13e617ea9970c77cc3fd522e18a0087c2414e214711630493862ab61f269c70c50cc16c60a3c9870c28d4147920e18f2c854442e9614310ef982c2a76c3095d0e298214c3f26176304718d5866242143292b0cf984164539618eb085384388131618aad85cec50c13e6184ae8214c3f2608e319904e98628da0a6d0b9987c7244c317151e30c2d9417112c618fa4871043e7638618fad85d6a50c31f0909f2876a42f521f4897d0c828438a537a18e2985d1c118e155b0fad82f1c124e14a705918214c3f26176317904c68638a60bc70fe38556c3eb617470f938749c464132a18aa1828f245431f090f9382a9c2ab60adb0f1d822ec424130a18e3887d2241431f931b908bc863f6614329b90c257410a61f9305b18cc8611fa0a3c9190c214c7a4335210599850ca6a43095d042987e4c157a31218a09828f242431f490e3882c225c43173b0f9d8556c3eb60bc704638c10429453c218a008257438a614a10b78873c415423ec1045182f1c3f8e155b0fad85a1c2a8e17470f638741c3b9a2b41047a821cc286a09fd051e4fb063e1213e50e2985f0c1046143305a18528c178e08270aad8536c2e7613fb0a0387d242bca0a650e2a4dd0613e616eb04d64ed06103a14d295a0c50042b3a14a10e7885a84133a1dcc92a0c750c1479394184f982daa528316f30a854c50613e61d0a90a0c770c14793e4184ae8714c2a860b431b804e906105a154c9520c528c608208a29120c2bc43e913c418e2082c2417820af49220c74ec708314db05834a10628e21f489820c770c12ba1c53051e8250c2f8614329dc0c5f0c1686143299c0c779412ca151904bc4b60612ba1c5305e187f0c147a09430a19486063bca0aa50fb485ce26d03095d0a518228c3a86328185e1828f245031de50b7c8ec025903095d0f818240c1479388184ae8714c294608a30ea185d0c6e030a3d1380c570c28653b018ef2825942a321c789180c500412ba1de909f48e0024a030adb0e634e40615020b890af9884063be6158a9f00c4f9438a61f730a79850ca7403140104ae877642bb21de909f482a642d323801851e8a00638821cc71000c2b6c39b5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9610e204d6d63e121c530b9282294648931b584ae8714c2b4629c504294dad6100208e90b9c8772c17961bf30ff98212c2ed609c90ba082832516b147b0e6d8c222416b08010b84877943cba14530eb68895473aa161104888b7542de61c0b0a858296c1062166105108708467aa0b8904c58562c3b160b8b04f9877cc37e61ff30fe58586c2d961c5b09ec871e42cf21be50bb2885e4600933d58ef28727416ca3a2496eac2bcc3d16144b178a4e756100217090ef28797428a61fd10a858742c161616f304f9877cc15e61e8b0a6585f2c3836179b0fc582dac2cb6159b09ec8aa5416ca1be50bf285d9442f20b8904e48534c5b9209dd0b61859e42932157d0e3e82a042926174105198283244ab08010b848797428a615110fe88542c3a1616f304f987a2c289617cb0bd587dac2f361e5b0fc58792c13960b6b0b2d88aa438ba1c1d050e885e429a60b890f618baa2552b1e5d0a298df943cf21e7d0f618277429a61c430e0e87174289a140c978ac20042e121de50a888584412220a8105c48727416ca1d2904908df92522b08010b848779437d6081b0b7986fcc15e61e8b0a2585c2c10621fd10b088244415020b890e108727416ca1d2897f2c72743a5137e58a6585f2c6a893be591f284f9257cb090718b08e9a247cb17430e32826e25bcb0a810e8c871e24bcb0a5d0e4e8bb9253cb1ffd1bfc4c79613ba13fd05ac4fb963eb61fc69772c597465e20a5c9372c794475b227a91ab2876841062150b0e8585bcc13e6148b0a2585f2c2f362e65044587e2c13961d9d0e4e88364293a35f9182c4d596100223c5173285bcc2a1608310fd0897625ccb17cb0bd587dac2f361e5b14c48e81244cb08010b848294428a20a810579857cc2de61df30a858562c454a143093d2c20043cba150b0e8582c2c2de609f30ef982bcc3cd61c1b05b585d2c15021ef504ee858442dd2080d0f1e85d62454b091105c44f29612ba1f9315e28214a494b087f04b6874fa514b254105914c29628020b090e84821c42de21c409392c24b445e21cf504da8e542464b159d051a8238c10a609270a938556c16b6158704238251c3e5a26258f8e821b2744b3b450e944a8962e1234c50ef2488962b761d7b0b0c82ae2684b092d04514909612ba1f2704538556c16b609270b1d87e4c10a61ef115e2c238c14260a3c91e2c7674293a1c9d106c8d7e47232368494e2c5004124e17270aad82b6c12b6173b059d8a18470d132c58a0087c242e621f310a844d316171230c5050e855cc38b930c58b8482e245b6209110e2e8cda453113b458e258292c13e61bf30e65850ac6a8b13d90e3c4951628261e729ca2c2f1c3f8e155b0fad87c9c3a4e3b609b22c2a9c76c126458b388dcc2748b1bef154c4a91629b60b269922c5cbc448b1ce30f388214c130a15271c22c2d6c15f528458f2e8514c3fa2150b0e8585bcc13e617cb0f358706c16d61ef50ffa850342e7a0a4304ee8534c16320ac305d9825e26d0b17090f2e8514c3ca23ad90fe889ea42a161d0b0b79827cc2f9617ab0fb58796c3f1609cb05d582dac2cb63a050ece85274393a3bf90a6982e2413920a430e9985ce4141a1cad045e8ee62740b14530e2e8707442f214d30f6185ecc12f20b4d05be8bfe2600b16c30a698b72413b92ff98e8c82ad26ff313fd04ee49fe610f217149dfcc5c243bca145304d28569453612df98aad8269a6bf308010b84877943cba14530f8885c4417121e8b04c58562c171616f304f9877cc3fe61dab0eb58296c2a3615f30b0d8716c150214d30e8c8569414862d490e998b724109a144d058985c4c2efa09dc98bcc5b8c396521798ef282d942eca2db09b3cc20042e121de50a298294428a231e91adc85bcc2a160aab1de487e8415021ef30af9827cc3be613eb0ac585a7417120bb316dcc26942e2935b9840085c243bca1453057987a2c3bd60a8105c485a743f4209a505d98ef242e2a170b0df9826aa49731c510b288a4e461d216f3057987a2c29960a8105c486f643f4208e904d28b4e677920939129cc742c13e609ca949cc200428a61d9d0a4e85934149a1c4d141c8534c7bc2085b0b79877cc2a1615f31cd48ef2250731de50ad28290c281a1d6b0bb585bcc3fe614cb05e586f6416713dd98ea6825342cfa0ab492ecc2a043de615f304f9877cc39161c4b0fe58216c49313ad9840086fac103616f30df982bcc2e161fd10418858443b420a80906cc5c243bca1e5d0a2987674393a149d05c4824443fa233690a858742c29a616f304f987694299617cb0e0d8596c5b9213d904ee85b0c16321678962cc5c243bca14530492854942e2930598b84877946732145297ccc5c546f3315a50f0e49e6629d209dc9dccc23a42fa92b998516854fa673324990ece87274293a0b890a698269413920a430b9c8860411d21fb09b4cc23a41501269984d28784416712a998beb8d46412da1d3f1d348d266125a2d18924cc5c243bca14530e2e87074143a14d305c485d943d8609790e948ce043a3214f0968ccf9a412b935199b0c821fa4a331d2d18244e4661002085b19b4877cc142215f305404d86638a6092d120c8e5447f223a9104298be847a421d22920cc26d441221cf50fad82c1c130e0b470fe38529c29b61d3b0593874245f422b411af4cd4843a4525e98a29854cc1266173898f4c20042e120a510a288c3a42de60af30f4582a0417121fa1050e8ef2438ba170b0df98206a61d308010b848542c37d614310e2e87e84143a390099b4c20042f36085b0b79877cc2a1615f30fe8850c428a239a89f34c2bd439ea0a351334c7ad414793a698a008241c160e155b0a6d8256c2e761d3b1c34ca4c447612869848382c1c2ab614db0f9382c9c76c127a9840087a2c2b1616f30ef98542c2be6083112d4c768473531fa105404a6a6295a17d498d4cd9c471622d290a004baa612f20b4d0bd9874a41242157d055a48aa62e121de50a2987674393a149d05c48534c3b4a09c905218b7242e720a0d0e99823042e0a1ee89e94ce104164d) (ReplayFast.packedGroup 6 0xa3d0471878d42a860bbc9e71c79744e1a1f430a0885ae4286217690b0c8542c1616163d0b79877cc3836174b04ee87c643cb12d638ba38556c2b76090704938946410a616ef0471829842c3232631531c7d0c2d7132638b278aa3474793c6384ae827bc145a36230ef28f9842a4e0b5b13618593c154a263c93d1c50043bca2e831a118bcf45c463e6104938549c3a4e0b270b938556c16b61f5b0a6d82b6c2ef615870edd8211c3f8e0b07059d8542429420aa10bbc87cb42b9e232304f789b0c145a164f05528c332464725190b7782984551a164f138687d0c29461f0d0a46851b25c47095d1b11c5d1c3e8e155b05ad8249c3c4e1f93047e8544a684730c30b278cb0c578630238fa182c8c2f8e0b5b0edd82dec2c3216b895e1c50042b3a34c30aad85c1c2d0e154704fa89b0c16b6093b0a84852842d42364c9361c4f6c3b760b7b14614cb0e11c61d4304298aed4164534c38eed856ec3af628c385c889c3261871de5041c82a94428609ef05168c3342b9e38430bbd8556c5a8715c705e38249c1646085304718230a428720430aad85dec708615cf15468c33414c217cd0b778228c4a322443926487f1a708714010a7c872843ef120438a00878ec3f0e0bc70a8482c8c114614a10b8685f34111a146d186687cb42b9e1d870a7c82d6c3ef52e838a008710412b6257d0ead4aa0e2802095d0b40829042ce22d3d1ede8d2f42886387d18018c40c10723e7d0a88827bc4a06155b0ba3828f43b8635038f168228a4a0716db0add8571c44b931038b2787d0c5afa217d0a0082574147a3dfd0be082ae43af60b7b0aad82d6c1476093b109e4c00e2802095d0a08857047cfa164f0fa18b5f4147a217d1efecfbf4124e15270aad82d6c2b0e1f2d1314487f6397a080c9f7ec25743f260afd0b7e88bf42ab61f8717be48bf62b3a1bdb0bbd85c1c2d0e15470fbc827d4133a0ad105e64bdf63c761e470a848acc43de21f2d0b1d82d6c3b0d2d7d8ba387d1c4afb155b05ad878ec2c76213c90bec850412b93e7d840087da443021ecb04e585bcc13e60af305a582a043b4217190f2c4e1f612ba08e30a9a8550c3d7a1d4304298549c16b61edb09ed85e443f813dbd8ef284f9437f21ff90fca8573c2c9e0b0905528aa343a7630cd05308536c145a16ef05838946413dd34bd8a0082c8c467a164f179e826e4138216b8979ec75ec16f6155b05ad85d1c2a4e3e60919ec7794154a3e3c969ec2f1c3f8e155b0fad828ec2a76213d8f78854227c7b0b230a5185f344c7b30cd1d1ec208c2b9d2a3d89f282574170a236d0fca8d2742ce220dd1e528249c2a4e1d270b938556c16b61f5b056d827ec2b0e1edb0edd82dec108e09470ee387f1c167615090f968ea7449ba0b23166e828f414261cfd0ea24b37611c6153513464937661ba225d04718d83261bb3a5d0a0048376280217470a638556c29b616db0add875ec3f0e1e470ae382f1c124e1787042982e8c11c61f2d1d4e8d17444ba3a5d855c87d0c2f822b30912ec7064118609350fe04d1763bca1e5d05918528c137217cd13228593c383216ef055287da43f820a61116682354126a281d0bac827bc38fa1f8d04118ef242b9e1d1913d24ea76280215c10a368acc4291a1e8d0a514d27628022fed0ba387d1c398e155b05ad82b6c3bb61e3b0add875ec120e09270afd8736c10a61c4105d18238c2de216190a84855143f5a09190f50853d42dde0a61140e8593c444a16b90fa182e42503b1de5055287da4459a1e5897f6c500412ba3ca504938549c3a4e155b05ad87d6c12b609fb0ac384f6c16f6084704a387f1c388216f105a2855142dfa0919051e87cb411c6360d0a5185f34125a1e2d0b77827bc17220a6104dc8593c3ed220e091b6c50047cda3ca5049385c9c2ab60adb04ad82cec44d93e6d8a0085d1c398e155b056d878ec39b6226d8e8482c242de23db09a36c9e3450da1c9718da4a1b63bca13e504ae8714c6a9a09830bc187e0c122e1d170b1b877dc283e145f0e3f85bfc3bba17dd0f698a71410a61f930ad482e8c39c609af199682c8c3a460af90dfc87fe4100a14950f4a858bc299e1d8f055287da42d8a292c9996c2f1c3f8e155b0fad8589c2a7621750a894a4b628021f090be68c3342ade21750f1d824ec2ab60b5b04ad85cec3f7608fb04fd8561c3db61cbb0edd8211c2c0a1f2d0e0c88b345d9a1c4105cc859c42a8a0af10fa4887342b8217c90a36487363f8217ad04144bb362de21545048c824b43cb20a6104ef48b363a960b4b0b79827cc3856092b1466c2814110930cd84008779412ca2a8d0ed087e8472320a8114c482bcc2e2a2d4d8b7982aaa6a9b08171eba495361502394d8b7982bca529b1ee50a7c4c53610a61f930bb18b936382614329b26c26741799264d841887964549b0b0b0ef985d2a449b179b19b485bcc2c22150b1132820c2509b1f270a538556c3eb6092704638f2924f1b13e50fca8205c6419338d8f158726c12c60a8496c6cd4844ac1358d8ef282a143c56092b0b79827cc2f3616ab17064da363c5a23489346c4fc4751b1f2d05364aa363bca151904b288c32791b1de50a298542c2e1616f30df985e6c135629890a69875942e29270d84ae82ae413721ebd0b0c48c363bca0aa50fb4879644a1b1d4b0ba585bcc3be6179b0f558b836531217149b06c25742b3a15430b5e89892641b095d0e298c6d4538a28610b9d87cec1176155b0fad82b6c178e08c705538ed842f061f83059148fd63ffe1dff0b8b8787c39fe29c51f7a8f5d47eea28609f7ac500427ca1c530a2a85dcc11e614330f938529c154e155b0fad82b6c3c76175b045d8e1a27eeb1f3b045d87d6c15b608c71b224add62e8e2bd10aad88b427aeb2e3118d44b5d63ffe14bf0b4182a3a72eb1fff0bcb85a0c3a6d21758f8487424161216f10578871c47f621f48993ac500412ba1e3b0e9d8556c29b6095b0b3d8e3443bb23fb58f4c826644b1137b58b1282094175d3bb58fad8231a576b3ee50e934ced627ca16250e128213a5b6b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14930bfa85c64124208130ece826cc3a513f07840085c242c42085105c487a2c2de6164b0ea5827a43ffa0b589283c5c243bca0af30af985bcc3be6150b0b9582aac37d6158b041882e2412521e290e2e85c54383a0ba49403c5c243b42224b0f6882bcc3de615f309f985fcc4f5216f304f9877cc37e61ff305c487c2c3a961e2b055587a6c39161c4b0aa587eac2a36085b0b158246c17621cb50557877943cba14531bdd8277427fa3a7b0a2c8e5ec29261fe30df18281429a61ea50a424e5ee3bca1453058982c1410c6177d0b8a876cc29a53a7b8ef28797428a609590f8c855f4140a14f10a4987c1410c61be50a6982a743a5137bb8f2e8557415d23a3a95ddc5c243bca1e5d0a2989f6c3b421fa1112582bcc3de615f30bf985bcc13e61df30ff98542c3e161d4b0f1585cac15561dab0eb586fac3e361e9b04858552c12d6085b048d87f443dea15510444824a43c520bb10e2e85c54383a14d305d28a0ec6876155d1d1dc7ff438c609590e428524c3f0a1c989a1dc7ffc2faa1e4304064a0ee3cba16591c6d82c1413ba1be30a4949f6e10021e5d0a188542c3a160b0b0b79827cc3be60af30f358706c16d60a9b0ba58566c3dea331b1c6d8277427fa0b59044c82a0439d2339a9c6dc79743e7a21fc986dc20043cba14531d4d89a6c453614310a858742c161616f304f9877cc15e61f6b0e0d85a6c3c960b6b054d85d2c2b36331b19cd827a41502155d0ffe852f43e7a1cbd0e2882d6429260a0d0b8c8748410261d9d0b5982d32673708010f2e8514c2dd21f4104ee84ff416b2157d0a498758c14661c1d050649a6e70d617089d4dc20042c223eea994dcc46c5035229b8f2e850c42a160b0b0b79877cc15e61c1b0ba58b46c66360ae9138dc277427fa089905ac4cc6e3cba2eab1e8dcfc2c67952d1b840082a0463161ce90ffe8baaa62371de50f2e8514c154609a30e67856bc5896151105528bc2c110a3bc90f158e06e729a224a940dc87ac169e151105578bfae2e121de5055287da45e163bc90fe88768444961ef31de9827cc3c52090b0aa8487ae75560b4e9f75c244452d632eb0e2882a046366210a9975c20042e1214531d6c89ea410620b890a85872742de61c5d05798512c3ed6179b09fa8707415021d4d04a68534c2a421db317f24a5ae2e121e5d0ed08892c3da21ef31d6c89ea413e60b890fd5823ac393a1c5d09fa8f76270d71fa1112582bcc3de615f30b79827cc3be6150b0bc5876ac3ad61beb0f8d84fac2b16096b042d87f442ca233f305c44baae28622a4d0bac49aae3ffa17589d55c20042e121de50f2e8514c2a22294b1d6c89ea43fa2150b0e8582c2c2e1616f304f9877cc37e60af30a458532c3ed61c1b0bcd8202c111609cb0ba5826ac44961bd917658534c293a1c5d050e82e243eca24330b8a82a942f6223cb05c2853c42a42092105a682d64398633cb8ffe82772479708010f2e8eb2c3a5e1cc30fb88277415021dd50a74853025d971de505218569416713acb8ef28514c52963ad90fe88542c3a1616f304f98532c3ed6179b0f2d8272c37b214d30a4e8753438ba1df510c082ce43a5e1be50bf185eca529708010b84892e43bc93e4b8bc78b12c6895364b93728c92a4c97140105e085f043b09324b8f288f12a449725a904004f12e522a20b49625c8ecc399d344b8f178b4cc2a320b6e9425c20043b421e590b10820c25f1708010b848797415e61e8b0e0d82a04171209dd0ed0821441132264c94c5c7f0c2865318b8400879744216150b058585bcc3be60af30e0d85d2c150209dd0e748fc2a491714010f8485cc429621f8913144fc2e6a161e5c9785c542c3a1616f304f98532c13962d0a9185c5e6c29a53d0b8a888b4e25a171bd9049c4d42e2eb21c7d0f2c4e42e10b629889485c7ac41391310b8e3285ae2421708010b84850c4106216110488859447201320b8a0085c8411421cf89605c500427ca1c53041185f0c3fb21433048e8719477ca31790b5c873042c3133f38f2e8514c3ffe0a1d0488871743fa23af30f7a87fd4281a173d0f218294c2d393af38ef28797428a6149d0e268534c3fea140d0ed285cf4535209c89079c556c2e8d3f7392708f8025ee714530b2e8297460123d73054e89ac454e53d738b848514c1712161d0f6485b2429a61fd10ad982ecc2aa20a79052c8ef4a54e717090444824a411221fd09639c528c68e7148705ad85f1a70e7143104188584444c920738b7985e6c53112fb384118d0926f671d290fb28534a77671de50efc857e4121d23b38bc787da42b5d2db38f8484f9416521f290e2a4a6ce528217ca98d9ce5342a1521b384ae8714c11c617631b8049ace3e1213e50ae487f2438a922b38e298214c3f263e610bb187ecc118e30b38a19882ce3eb614a69f99c77942bf21ef90a2749cce124e0b270aad8536c12b617471a194b4ce3bca1e5d0a2982a8c2d4609a30f1782dbc2b5e1ccf04b285314154a144504428f0ce3a5616f30f154d0ce2cf637c89219c5c243d16144b17f282e224067170b1e4686fcc3ae609ab0b8a4ef4e3bca0af30af985bcc3be60aab042d8b8324ba71f43059182f1c3f8e155b0fad8256c6da71747053d8df2275a708010ef284f943cba14530b8785b14547a1faf15418e94c37f21ff91ede8573c2c9e1cb104b28aa34154a1f691ac6876843f4230cd05408774415e63e7d0b7982cf41466338c9d29c77944f462fe318c98a64c2c9e0aa50a008be4c3882095b0aad82f1c6a052f939a8182f1c3f8e155b0fad85dec3a0e3843128c8573c2dde162d18664a64e6586302298c9c50043bca13e504ae827bc145a3213041c8d30c4d8632c30aad82d6c12b609db0bbd85d1c3ff615070a9387104147a1c55042987e4c70860afd0b7e84fc43f5a15cf0a7a8268412ca15190b7787e4414c2083114a08df92642714010ef28593c154a30cd0ae78b50c2ab6095b0bbd8e10c38812fe3979e8f18c12ba2d631f308549c164e0b5b0a6d876ec2d8e0b07128c85bbc2c5a0a611e71850643b86) (ReplayFast.packedGroup 6 0x2a1f0f3a825d415aa321e950fcdebc28a5321f840087974296a097d05408907e1526381f857985bcc3d35301f8400879744bde3b711bf7cb7bc13ba1dfd15f7c79d412ea14b5056a82a025bdf1cd50bfe825d24bdf0af30af98a7be2de61df30a8586fac2b1625709b77c735450dd26ef89f285d1c118e155b0fad85fec3e7634ef94308715249df08010f2e87fb429aa29e10b2e825543dea1beb0b79879aa56df095d0e2982af416661ee296b7c7c9c154e155b056d878ec1176286104844f9be2e1214530e0d8586c2de61df30df58562c10b62c6f8b2e82974143a1c1d1bf04a1be3bca145305b985ff412ea37af8435871ac14d616f30ef986fcc2f361feb0ecd8597414ba0a930e0e8f4c2435f28f70ef24fabe3bf21de49757c875c280136af8f2e85e6c6a5e085a9557c50043e1230af0e2082b043d820909159885e24484930af8a0087c2427ca1f211905824242dca30a09597c500411c22ed69197c50043cc217610e204d4be2de61df30ea58586c589e09dc9097c58b4145a08de9717c500427ca095d0e298c6841146234f04938549c3a4e17270aad82d6c3eb60adb04ad85cec3f761e7b0bbd8269c39761dc7040382cec50c22c0f0e208813c11c20ac10e6085f64121230cf0f8a822cc3ef214f90a198230c2e9a15dd0f39825142f3130cf8f8484f9438a61c5516d987b943e9214330f99820a2469f095d0e298e13c689e17470fa38231c157a0b330aad82d6c3eb617fb0ae387dec3e7608c314308813a589f080313bb4d13e27ca162504294e13e27ca1c530b1288c82409f1f0909f28714c2e8614330f728715428ca14b90fa48734429f1358f8a888bfaa4b1f0a2d041f4e63e145a1c8e94c7cc19c178d318f918789792431f095d0f938529c2ab61f5b05e38231c650208a29147c5d6c791f20b31f004b23e124e14a70e638dc3a711f08010b84877c42be20ab10b588b1da6e1f13e505128cc22761f0a6304f44ac3e157a0a3c9987c5b9439f1230f840085c2437d6081b0b7986fcc15e61e8b0b85850c41062161104888594438a20b890a3b87dbc15012c0f8a0084f9438a608a10b908c82c11f21ee5178b85f626fef37770f2e49fde2fda08289dfbc20042e121c1b0b0d8246c2de61df30ff98542c2b1617f3041882e2410a20a809b7bc556c124d26f79c7b8221275ef1d4b0e8d8fc2c380617589e7bc277438061c1b0b798746a71ef09f304954a3de154a1538987bc2e2429a60ba517bbc7d942e293777983b85f524eef0ae90bac4edde15d23d770f2c85e1414093d778f2e82ba4110a093d0bac4e5de100217090a298534c77a6179b0e2d82a042de61ff30a8582e2c7cce0830963bc2a042ee20b88923bc79747a361758943bc6f642a7130778e5e854f42eb13fb78aad85d1c6f6f1f27117849ede10021e5d053488ada676f1e5d05ac879643a7a09e89adbc257410da146d055e879c413c521b78ef2877e43d1d2eb78ef2877e4156d26b78a0d87fcc2b552ab7841887144421522b784008797438d21e59055b492de12ba1c530fc18277c3a5a35291e1b85c8a6e6f08230f1685c8a766f14010f848714c37c208110e8b8725c2bce14330e96820d43e4e1d8d0aad8221a6c6f1f7b05ad8229a746f1433151bc28f4776a14a6911bcb1cc3b193c3785e38b0de2ab6095a9a1bc7304486f09090f9087102506f13e50fe187b9416461c5504138536c280d3bd78f1685e3257af140109f28714c11421721190585de43f8617d918ebc7194286521d7845085c842ef12ed78ab0871026daf0b43185949b5e2a3a08289d6bc556c2e8e2ec8996bc4f942a120b950f044b35e12ba1c530bc187e0c117e0a3f128c874b43a0e3ee50b9149d5e120e155b0ba387c9c7c022ec89eabc57d4654e39569aabc2a9c15b608ba9cabce95c692e3597164b8f95e291e16ef1ccb8558448ad3a579a738737c137e3457110b86fbc49cd3457857085a3a48af140104ae8579c2dae149f0ebb8277c27be148f0a818220c11c2380091cbc2004286214210fe84d65e3ffe2e670aef4e65e27ca095d0af385b5c293e1d7704ef84f7c291e14df0a8187094110621a6964bc7a0c2d1d34978fff825fc131e1e830b6f4c25e16461d790b5c4fc5e16462f178ba1850ca6e2f0a6d0a3685ccc13c52b1784ae8e3443bb2169915144b45e27ca1c530ba387d1c118e155b05ad87d6c3af61f7b0a538ef9428661fc314a64885e280213e504ae8210428820937045b8775c2f2e1c570e128cb143c76093b0e9d8556c16b614db0ba38922c2cf60a351c688c79e2d320a3c90f3c257412b6175b0e6d8556c3eb60adb05e38529c398e3e0114524d39e3ffe0bbe9273c4f94102e168f0e1282b84494a1dbf0acf873dc3f7e206695b3c77a4388133678b8487a6c2b3616f30ef987a2c161614310418824447ccf085105c44b99e3ffe17170e9b8787c12fe0b8f0e418de9a78cf1de50a2986f943d4a0a451433c5f8c29a530678aad85dea40cf092d1fd3caf9468e22d189bd3c4f9412ba1fff0eff87fdc3cbe1cff05c7852fc2bbe1c25057082c0c434f3471051e4fa9e2ab6147a9753c200415021661057985bcc381532a78ef282164138a329b041c85efc3cba30db15dd85844122228071aa38eb1c15d234271893820c42a160b0b0b79877cc3836174b138d4c49e100217090f2e8588410a20b890f458562c2de61df30ea58586c63c93427840085c243bca1e5d054082bcc3de617f30b79827cc3fe6150b0ea582aac3d36090b048d820c42aa209dd0f1484ff42e2a0b590582855f429253ac7840087974648e083116a382a0415e61ef30bf985bcc13e61ff30f858752c3c561e9b0aa58246c17623f0b1bdd827725a8f2e470b844d51e10021709128382a04708e324704188b91e509608510ea582e24548f16f30f454c91e2a160b0b0b79877cc5f16174b13554e11e100217090f2e8514c7e0e27a9041882e242a161d0b058585bcc13e61df30a25879ac2d361e4b05b585d2c2b361ef504f4855743ffa14bd0f9e872f416b2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e72b3b0c58b4960147618b9d8c6443e7608bb0fad82b6c118e0aa7233050d864dde2c8134b08a1842e7608bb0aad82b6c178e7961855388d22b2c30a2d1de45a58627ca26ef0e2a8b2042ff614070aad8536c3e4e082711a45d9863fda1c2d0b2e599862c5a25eea330cb20446917a61853887102b4c3095b0e6d8556c15b60bc70e638b20429457c61840085c243bca1e5d0a29942842eb20b590474916842de60aab0df587a6c7cfe0a930b49827743f460a1b0b0d8246c13e61df30ff98712c2b16085b0bf98534c150209b30f59824842c4217150a2e874a43d920b88a2d0c20043cba14530579877ac38360a8104ee8748415461ea304a98f9fc1336159b0ecd827cc3be61bf3044582eac2dd61feb05359a28499420bd50b16879d2994317090ff68597428ba78c10fe6822242d3968a18f56876b4283a1db0a850c79743a961f4b0b7986fcc38361d9b1f3f82772ae4314630a7491c862d2647810bac56c86a6420800b590c246c15021ff30bf954c862eb20b5904749f48611320a80ae90c25f42ce96d218f2e8207c123e2c59055587aacf24316f30ef98706c2e96159b04ee82d648243157d05495f8862e121e5d0a2982bb42dda147f0abf9188628ba09dd2d10c80fc37d56a218f2e99f042de60a8b0f4d8f9fc13ba161b048d877cc3fe677c0aa10c79743ffe3cf6a210c2c2c17a178218fe5859e2b04317090ef287bcc2be609f30ef987f2c2b160b89052882d9412f177c18ac585fcc711d67c18f2e82bcc3d161c1b1c47827742d163e7f0ff982e6a8783095d0e5982b8c42816dc18f1685f0c3a4575c19fdf82572ab8308cd2760597061502381f0b495e7062e121de50f4585f2c17120b650528879e2838314530bcd8796c2f6614d2a760c7c242b3a098d0ec685f242e397ac18f07872dc6a516ac18b5b85e5c6a5172c18ef9857caa58317650a6958b063ffe3af6a160c208c11f17cc18bdc874e2b9830af30bf985bcc3fe61d4b048d91d0289830ae50a195e3063d36099b0b79827cc29d6088b0b758d7fc3b6215acafa0c7c24131a1d8d0be496d02ae8309b50e2059d0617923bd6a3a0c77943bf22476ada0c714c2b3a17330b8e5cd06147a14fd0bba58d062802095d0baa82d7ceb0222371fb98221aaa8327091be4595062b220828a2a0c714c2b220b1d3120850ca928308bf125b85db459ad61418a5387d6c2eb6352910488fe429c8320911ca85d9064a32244105845990612ba1c530be18770c746d6a418b5087732948309b9197f8528aa483156d0e6f58906506e5f8105ad825ec16f6263ea620c5c2428a61d890e448794cf30178418ef287e9c132e0a770f7b875dcd70216b6a020c518415017f818e7287d22bf0313e50e2987fec2f8e1c55053982c8a8f0326e10fa55ee06284e0adb0a1d5ae06138a156d0a01877942b525d80a1c0c500c3bca5d818efc858b414c27e80bac0c500412ba1d550baa87632f3032c590b55856ac13e61ff304f58506c3c3a165cbf40c20043cba3b710f3a825d43caa4a810e3487d04397a247f113f52a0610021e5d2f8085d64c9021d4105a585d7413e60bab0fea5520610761630b240c77943bf2162d053085d6476e2174b0f3a825d43be60b0b113f57c062c5a0a610ef28500c3bf22eaab380c78b43b861722bd80c56444dad5b01859685a4417194b019db8879d444fe0974b180c26e47c027d019270875eaba0313e514308acbc4ba61dd90e3d829ec5ffe0b5b0fad82dec100e51018b5c82de438a941018a3d875ec178e1dd90b5c8a5fc565e1fd90bad87d6c2af55a0184ae84fa4147a17470aad82f1c3c5a14a2be00c714c12b6175b0aad87d6c178e14a7138082c8af003150b0b8585bcc37e61e8b040d88a2414b9400196fc82f1a7fff155b0ebd4bffe28f61c7b0aad82d6c3cf60b7b0fec85ae27bff1f430e968528a6bff1e5d0a2987a8c2e5929ff8e0882e2263ff1c2905c4487fe2e1214c904484bbfe16161feb1cb849bfe3e121f490fa88bdfa65ff3fc90be348bfe2e12165d052e85b2442e208910f4585bcc141520ff8b2e8e9fc14b92f7f8f8484f9412ba095b0b9d85dec2e8e1f491744828f42dca0bc30e7c4a5fe28f61d7b184b87b627cff1e5d0a2982a8c2d461c929d3fc5074103a259e993fc6fd42cb9227f8400897bc1062207f0a18491fe3faa1d0b04f982eaa60ff08e305de481fe3c42273e9fdfce6fc14792fbf9ddf879d4617e09749ddfc21ac38d616f30ef987a2c3fd6253e9adfc53443b321cf89cdfc5d1c118e155b0fad82f1c294e3e010f9149afe27ca08fb04fd85d143e8a1dc50b024b2fe39f214d10e20492fe3cba1c5f0eaf82772617f08010ef8857c42e821521054049cfe3a820a809d9fc5b242cb92b3f84ae87c8c2e463e0104418a8da6a7f08230f91494fe6bbe165c9c9fc79ec2ef617d90a7c484fe3e1213e505d487ea43e91263f8fec826e2747f08010e168afba647f16c1055c488fe67be14009e1fc22a43ce52c3f8ef2827e43ed23f0a9c1fcbf7c2d39283f8df589e7c407f16f30e0d4ff7e140a1f0497efc20b43e6a1e7493efc7f542ce93bdf846587fcc2cd533df845082e6247bf13e50fd2825c43b0935df9604829724bbf1e9b122f8566a53bf14530ff68597437d61feb0b79877cc2f36159b054985a4c79bf1be3166fc7e8c29a534df8e848c294448138df9f008a90251bf1e3b0f9d8529c2c123e010a1982bc415ca1f490fd289bba46bf17470e638556c15b628b492afc257438a617830fc185c8a42bf14010fb08b6d25cbf095b0bad8736c2ab61f5b056d82f1c294e1cc71c404d17e14f21550922fc5bcc3be61feb0b2e829747f3f0a1d0e0e8967a6f3f1ec50eb149e7e10021e5d0df587fac2de61df30579871ac6fdd259f8b848514c3d16179b1bf04867e7d4e095a9f4fc5c24286208310488824a417112a9f95978256c3ab6175b0aad82d6c3eb617fb05e387dec3e7614a714308dc7e7c020823102782c8a563f1fe70a7b82f5c7cde099f0ef287974603e16151b77827743bfa) (ReplayFast.packedGroup 6 0x8a50e3b85b4c9792502985e387f1c2ab61f5b04ad85d1c2c4e1d070e938f2943f261513057e8d4a439e94bc984518528c2986144330e485d1c398e155b056d8241c39b63529128c82bd413de08d50516824445b620a0cb0e4cf984124e152705938556c16b614db04ad827ec3b8e167b05839432413de2db13e6485c3caa8257f0be64c25749c92164f09ec8750c6d020a3d0ae7823f439fa0a790ea2854643f5d50c984ae820d42a867340bfa4de824114622b31fdb8249aee931c530f8f8583cc89208a30a518510cea9208c70fad8529c28660b430ba1854fcb2c216cebaa4c8bc43e4e14a70aad87d6c2eb64c493a04929242a7e2db1272485b3cbc9317430ea1999029c931e5d2b84973c43e221ef50b9c870343a7a3b98a524c7974cfe23dff0bde85b3c13ba14e90f0885ce2989327091be85d12616861543332059126178e1fc70aad87d6c12b6173b143092a22a0931f0909f28714c2ba61cd330c493024178e17c70fe38209c2ab60b5b0fad8536c12b6173b0ba3877ec14f61407138487d24aa8215d90eec82794d31216651a775a6262802095d0df485fa45511618993db9d0249d124c0918b082f1a9d13708909ec94a242d9e2e5f260487f1c3eb64a898bb68d4a49c81528985b69e824114614c30fe188acc124e155b0ba387c9c710278090a278713c91131519053c5c22638a608393584821fc16da35093d048228c14e65308ab84cb6c43e221fcd05068dad46fed6b098f938556c178e4c08a984c4f9412ba087f05b69e024f41208a30ae188acc124e15270e938556c16b61f5b047d85d1c15f61dfb04038781443660a3d0e2a858f42cca64f131605e826634239451d888e6fa94131e5d0a8c8aa343cb21c050e9e85114d813087d04ee530262f8608a2ba04c213c16da350935608d1b2f0131c130fc98249c2a4e1d270aad82d6c3eb617470ee387f1c469214a32bf8c8c94118567f184ae87c9c294e155b0fad82f1c118e32a10a5158fc61002170904f08778416716df18ef28514c2d56099b3dd885c528be31e5d0bcd8216c2de61df30ea58586cb9e20b590bac8259cdde30b1913cc53bc629d21758bb78c797428a616330bd191882f5e317590a74820043cba175905ac823a416321d1933b8573c62be6174b0b0d85d6429d25b70b278c20042802176904748561415021571041087102c1e308010f2e85d6416b208e90a7487c642e326771b590827728ee31fc30fbc5edc64a1a1de4adb8c7974b64209dca5b8c8504139973718add873ec14321d84a1b8c20042e121de50f2e8514c3ffe5b312b90902c4df621c690b3485e9c3d2e1d0113db827c43a960b4b0ba587d2c2de609f30ef986fcc29161e8b0a2585e6c1396089b0f5587fac3b360a930b4987e8c29a617e304d987acc29e217150a2e82974134a1fed05c48590c3a5209d10e9c5bec617ae47b0a7d8c758443e177b18f2e86facf2421feaa3d8c267ce7617bb184d982a4ab763147905e85aec65b720b88a5d8c2d0c396573b1840085c243cba71b13e7082d64a9c2157d04f0857849da20a92a2d8c779428a614d30472856942e2971b1840085c243cba14532850827742eb20b590e0d8286c2c361f690b79827cc3be60a8b0f4d8552c3f96085b054985a4cddc21fa30b568534c3be209b30b5985f8cf8c215e10ef0854043cf21c98a058c79742dba1edd0f8b82cdc11ba50a1351085d643ed27c60ad98c20043cba14533a28988c42dba0aa30f5187c5c166e1d5d046e8f9fca1421e9b04cd8566c2eb20b590b79827cc3be60af30f458582c3c9616eb058587aac3fd661112488850743fda0a8104488588417a16231840085c243bca1e5d0a299c744290209310e9882cc42c0266d10f4d8266c3b3616f304f986fcc3836179b0f2d8792c12560bab0b7587d2c14d6175905ac95b443b5a15ad0e5e820743fda09dd04f48534c17aa1d7d0abe879f4290a1e750df282e742f6571d1840085c24f5a209e10af082804cda24ed18acd877cc884156d18a318ec3acda316930a319b242f5a31e5d2ec8973442de61d4b0f4d82d641526157d35085734628a60af30f45853ac3836179b22a8923442d266c51166f5234610021e5d04cd8566c3b3609f30ef986fcc2c1616eb058587d2c2eb20b5926a882a041132162120088277428c61cbd05d6887fc17a14d51840082d043e82172d04d651546100217090ef28797428a6141d040e82e2429a61f6536288266c2b361d9b04f9877cc37e61f2b0f5587d2c2e2a175905ac82e9415d27c518e749f48413b96c51854986f8cd42174518ef28514c101e27b70ea582d2c2e961f4b0b79827cc3be61bf30bcd87cac3d561feb0ecd82a4c2d261fa3053197442b72317090ef285074103a3a7f05c48d8243eca41c0aec8c20042e121de50f2e8514c2caa155504af8240416ba6c910f4d8266c2b361d9b0b79827cc3be61bf30f4585e6c3c9616eb0f5587d2c2eb209e90531876b43d5a1cc90e8282074a0216c918ef28514c152616930fd18298cae2209e90bac8752c1696174b0b79827cc3be6179b0f9587aac3fd65d10ab88c779428a6164b0f258252c2de609f30ef985e6c2d5617eb04559744629a609b30f5985c5428ba141d05d251446397a16e92c88c59d43a420a80a488c200416821f410ed658446100217090ef2851742b5a1ead0ba0827a413621d0505c4854a42e296a118b84877943cba14530b499bb8428c61fa305318507413ba1c1b0b0d85bcc3be6172b05558562c10b630f6a808c2e245eee14d2a008c5c243cba1fed377087a6c13361d9b05cd8977c2de609f30df987fcc3f9a0af30f45879ac3836088b05b585bac3e96168b1c4787bd413ba175905748518c397a1f3d0b7482eb4381a5ee18a64876c2ddc31e5d0a2982a4c2d2614630fd1827743836161b0b79877cc37d6085b1e9885172f9c31f4b2c7086fcc3f461d9b0b49553863cba0b592d90855f4483d58e18a298752c3e9616f30df985e6c3b3614d30df182a4adec308b50f3a53d8639221d510e2055d862f86)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5b05e38529c46916505bf4c8df442ab61f2711a487f1c3eb60a7b3082ce344d3121dd8bf02c2f1ccbf15e058a0082574178e17c70fe38556c16b61f5b04ad876ec14f635291c6887764aa825405051e878643dfa17c1047a55016280214350ff49e0e411e958058a008fed412b948058b1e82ef42ed262c0b002c4f9486f24ff92bfc85894296d4ff989f285894152d57f9a3fc96ea42e3d47f989f292fe42c1e0a25255c52fe627ca41f90b1287c7ac7f3095d0e298550c16860a3d0ef1850cc28261d92b2fcc228ce89214a2bcfcc500412ba0bc70fe38556c3eb6095b23bc507e6280213e504ae85894676a082505e285a5c2d7e1cb70dff87bfc175e176f3db88ef4c531278591e4685e6c28b61c5b0b7986fcc3fe61ecb0df585b2c17164f5927d485b3cf5827ab90a9f8f7fc178e1fc70aad87d6c8ef317470e8382bd439ea14350e1a828f42b6a1c40a1bcdb1e42d2e16bf0b8f82a5c3e3e1cb70a5b86ffc3dfe29890bcd8716c2de61ff30a8586fac17161c533d5c854fc8ec2286130a09a9e4f4f308a31dc08528ad4f30bc70fe38556c3eb6095b0ba38741cf5822724b63cd42e4b97242b927dc911e2c8f348390e29511e62fae3528bc3cda6e4d0f158798a1695ae2d0f314a305e387f1c7622155b0fad8e6fc3e4e1d27296c53ee628021f090f7086f842fc2081105d38239c2a2e14970bf38a6242f361c5b0b7987fcc2a161beb05c59eae4b37213e6bcdcca7fc150159b9b0dc9a6e66342154305a199904114561b98a51888dc178e3b110eba8556c2d0e09ccab5cc50c414221e111cbb5eae63fda0a2d1f4f82172957315f704079edc44f6d62b9ae9c82572857314e70bab8d4a2b973095d04ad8736cb4c2155b056d82f1c124e1cc704518214c9a721f92a85cc7c2412ba1c532c1c85c943e4a08a50a7385d5c2da615d33a9c9cf64d673095d042987e4c8bb21d070fad87f1cba7308a30a51934e611fa2b0eba9cc500412ba17470fa38731c2ab60b5b056d873ec120e1c270493857ec3c4e1cdb057a873d410a61f9304de82bf43bc64c390fd79f0e438821ea10b5085512f87314010be09b0e614e21684a61cc2e142a2574398a008e3443bb21be93c1cc7a84388158398e2991f649073174704638556c3eb60bc704938529c114614a3042987e4c16662f20a3ecc2574b9b2155b0f939b764e7b31d27059387d6c29b61fc705838cd42dbb308530fc98be848bb2244304515176612ba0af53c6c873d2d3b366d90a00527662802174704638c34454a141d98a00973642ab6173b0f938a184a5b266d9859385c9c752214db056d82c1c16763710a96cc257438a60853346c87e4ab9b3095d04838249c15ea1cf5042987e4cf1b309bd057e828f2d1b314e30fb18d582e1b3095d0e298704c142638e0bfacc2a142e3215b1054053d663cba1f69154698b0437b21e3d10d756d6627ca1fff0456995642e2e1d370f0f825fc27fe0b6d0b128d4246a5223f4b2acc267c2e121453262c87894164a17ef0b8f82db4b8b25ba93d048228c294622b30a218249c2ab617470f9388d2471021eef052785444b2c22539059c5716627ca15a1222c5316680b21c1f053f943a43dfd44598b129b7a2f0b3080105ac85d642e321ce905405416611465e490a515016627ca5b990f1882e9c3aae08370a5b82db48f3316253f748d1b2b73352190ad095a642d2e0a970f8f823fc396e160f0dff8ef4c2eda3fa73ccc8892c109d79998e1284f92b33314010a3d8241c2bb20af50e7a87a8459917e9984ad8736c2ab60adb0e638df42ad331c5305b692264382e16170e1b85bdc16fe0ad3250c8ef4c114614a32dd4912642ab6611911258263a8933095b0ba38f9847a5278a8a44cc20042e1273190f70857843bc21da70fb387c5c943229890bcd87e6c2de609f30f6587f2c96d1731989f28714cc1d214e70bab871dc3a3e16d31de9928642c4a5919112585c3ab23308a30a51984642ab6095b2f74584662802095d0a3d8241c2b8e1dd90aec8946439ea1ebd0e7e87a84460208c2a50cc2f1c586e7968a90cc50043e1213e525f485cc4296215490ea487e24396e0b6d0b129606638a6159d3d048228c294622b304938549c2ab60b5b0ba387c9c108e094711a4886cc38da1f330f8e52fa6ddd214970e8f82dfc37fe0b6d30f4927a2dbd37a09045188acc124e0b270aad8536c2e8e0b07168c527a627ca162513c68f5d2c3d313e50b129fba66a123528af74c5d1cfe516ee98f848a624f6e23bd30bcd87e6c10b6145b0e2d85bcc13e61df30df987fcc2a161ecb0ed5875ac3f96161b0b65855ac1716676905a485d242d2e50e985b6983a6b75240e9bd048228c456609270aad85d1c3e4e2a40b3b4c20042e12616904f08578417a14b698e298228c294614c30a21879e4c7e209670b3387f0c2e861d4322b4c863c2865796985e387f1c2ab61f5b0ba38741cf151616989f294ea4dcd21625047f5b9a627ca5ba90f8f8583c104a0bc50bb68ced4175e176f27d48d4a4a8d2155b0ba39e2a488d21d071f728528aa8d3140104839aea288d378a904838741c2ab61f5b0f9387f1c1146388116c085b3c551a152ea7d4d69845cbe14430b6787da4551a2876add4c589427c96ba9857a873d42c6a5740a9d4c50043e1213e50e299cca428527729225485d1c398e155b056d851ec2ff6090705e38249c39b608a3043f82db4456608530b9287c94114a14a50e3b851242da615d30e71871542e5e3529043482bd42c6a3ad30e208b88c3d3215d8a254d62a410fd78a9916485002b1530b6d20548228cfe523e611b7b8256a81531bef3d045fca611463e6105938536cc45177298e298274c11fe0b6d3e148228cf45279290a005cca6280217090e2982e2411925c2904e9823fc16da7c2904519e8a4f25317470e638556c15b61e3b04838249c39b608531a9482bd439ea16350fd6871042d421508bd14cf984124e0b270aad8536c12b6622985838d4a45a317c29a81482572b8531f0904ae8714ca092774905b69fd243e4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b37a2538d63a96086b352a558d6100616d5361a9961412ea1df30a18859ac3c1608910ff9853a411961758b61ac79742e961c6b37a2550d63cba1453045e858cc12ea1e1d0a35827cc13d550358df585fac3fd616f304f9877cc38360bab0e3592d14b9a947d5840087974ebaa16550f2a8767c10be095f21eac71d410d616f30bcd8a62476e175d58a7b9d352abab14010f8484f943eda1ce30f388a5c410a609270a9385c9c2ab60b5b056d85cec2b0e0afb042382cec50c20909057885bc43e921f2d0e2087e944c960a6cae6ac7f5412e96cd589f285894172574d58bdf9dd52a9ab76611d709365289ab08010a0185a4ca1420b590ecd8748437e60a6b0f3a5fd567cfe1bfeafaac20043daa09410ed65dd562b7e6054abaac2454f6a96755842998ae43f257b558ef282054142a29893db885e6c10b616f30ef9821ac2c366a54a6aac2bcc2be616f30ef986facf2ab085b0b2e9a556ac2a0a5ca4aacc1c44d7d71558429871b42a4e0b5b04235f9563e8614a31a3996c029cab0af30bf985bcc3fe61d4b04358246cd4ab1e5d25a29031416b21e75212ac75f413b97c55840086fac3fd616f30ef982bcc3836174b0e3592d1412ea72950bac87d0415016055840094594a72a62a539b286fac3fd6081b0b79877cc37e60af30e3585c2cce4a0a80a9cad625410016395b04a98a94e6ca1beb101f9ac529b2b14d52ac25d6563ed221aeaacac27d42b99659584f987eac2d69799584ae876f4166969958b7985eac2d69719589f287fe4119e08e90508850c44a721d38a74ac5c2415e615f30b79877cc2a16158b0a188ebc410617295840085d2c38d60b590e90879d2b92b1de504b292222992b17090a18820c438224284a24ac2004a2ca5895b4d282a042be676153330542563c5a0a3eb04adb854968a6b153b8a87a2c8e2a5014bb8ad0454ea2a179b238ac2b542de6086b04ba5ac563cba1beb0ff585bcc3be60af30e3597456747e09750e6a82772ea2b0801208a85e6c10b616f30ef98752c3b56086b0af991854150141158b848514c53122c6eb70ac586c7cde76158ef98e42aac2b17091ff08514a8c2b08010b84877943cba145304ba879d4296a1d2105ac85564122a1cbd052e8597413ba161b1f37877cc3faa085b1ff05c056153a0b88a80ac20043cba1e8b0ac585bcc3be61d4b0435857cc2c360a8125a2825d43cea14b50e9097c92a7cb080124729cd9483ca55e5237287a2cf3ca158aaaf2c20042f36085b3cf2c5bcc3be6086b0af98586c15024b4537b050796f9ca46e50bcd8216c2de61df304358586cb5c946e594c49cb942cb95ae5a5a298b9495cb09d504ba5cb9653123009052e58b963cba4b4535a25f3963cba1e8b0ac585bcc3be6086b0b0d92d1412ea2fdf04ea8277291cb08010f2e86fac3fd616f30ef982bcc38361c6b25a2825d43cea2fdf045a8277413aa0a80a5b2cb8bc164573658b848514c15da16ed042e5f596100279650a188baac16161f410ef9871ac12e979658400855043a8217591def825d2a2cb5a65315292d143836161b0b79877cc37d6158b042d8a6245dfe165cad32c20042e1214533c3282bb42dda085d0ff58206c3be61bf30e3585c2c12ea1d410a185e19610021de50f2e92e94122a67611db88542c161665850f3a85bcc3be609d50fa08706c2e9609dd0ebe85562974b08013ed2996143a821f4117555f69610021de50a1899d842a820815050a9edc42eb179a58a85881ccf00169a5b75293c942de61c1b0bcd95292834b148504f45fa9612220a1d0a065ba962e124b450e0d8586c77ee16f30ef98542c37d6085b0a188a624767d62a58b848514c15da16ed0a3f82174b4424b44aa52c20043cba298933b08edc4161665850f3a877cc3a4214b50ba597c9613ba1cbd0aac53c961002150b043599c9610621e210f3a5ec9627ca1bf90ffc8273ca04a0a4ea992c797415e61ef30bf985bcc13e61ff3043587bac37d613eb048d8597414ba4b450f0e825d42daa383f04ee5f89611da72251a948256c2eb61cdb0aad87d6c15b609270a538731ca5b17225a4ec90762a44b08010f2e82aac2d561eab0b79827cc3be617cb04e585d2ca50a5a850540950843a327e84a812c2004ef8a0a81294282844139631410a185df163a32145104188a6cc38f17bc5840092d142c5a1c1b048d85bcc3fe6150b0f6585fcc106252852ba25d71611da6384aae2c779416e667450b8a8b534383569c58bb68d4a415e971c59d6b8241aa38b1cdb12809f412838b1747051e5fb163bca0b730b8a82aac3d5616f30ef98706c2e96159b23a2891da958b08010f2e85d6416b268c50435871ac2de61df30e0d82c2c13ba0899054085504286168c58400879d412ea1d210f6a82a02818b1e5d0ea5821acde8b17590e5e825d2ee8b1541054055d1628a20a80b3a2ca7943cb947458f2e9b484297a1692b5a2cbf7c13b94b45b0c287972e68b1fed0a6a87974848a16f30579853ac383625c93b228277437fa3a3f0a35859ac13e61ff30b7582a6c119609ad0f5685d642e0a1562bb22c7974100609750a35859ac13e61ff30b758232c3d5a14bd0bac5091610021e5d0435875ac15d61beb0e3a825d410ba147d04018277414361e1b048d827cc37e61ff309f5873ac2fe6169d12e4822d4109a09ad0540825043fe94b858ef285c544d6e165cb1c2cd4a4b07143858fec8ef92fb0b08010a858752c1062162105ac556163fda1eacb2c2c79742a160b0b0b79877cc38361c6b04ba9861610061bfd04ee5fa163f7a0a78af42c2574178e17c70aad82d6c2e8e16c72b82828f2b50b1e5d0a7485d643c7a1538a942c23a414220938a142c594417117c858e8c82a02b90b4c851be85b21611da087ea642c556c6f6d748585e387f1c2ab61f5b0ba3829ece10968858a00942143e117085938498412a10b213f0b18828c416a217511758871029e0b33b70a7487962ae0b14350aa18538c90097b05850885ce2b60b14010f84884fc48921631051893d843e917d0584ad85d6c2ab6) (ReplayFast.packedGroup 6 0xbc70be38209c2ab60b5b0a6d8256c13b6173b0f3d85a1c2e8e1f2705bd8501c38821f490fec8f8048a3a1dc30be1828f4286613e9188551476280213e50e2997874132a1f150e32850ccd81a1e9d3520578763e1213e504ae85ae427d22e89051e876d43b9a0aa90b94822a438aa14d904d05087628021f0909f28208ca03a0bc70aad8256c2e76177b0e2087d2411a20a991987540762e461503159f50076e7da4c6d323687c8c2946155b04638208c11061d7b0fad999042af64384b9f6c500427ca095d0e2982f1c2f8e155b05ad8256c2e761e7b0bbd8581c2d0e17470f93872ec16f60a070a4387a9cbcda4d6d3bb68208c89da15b90ef484fa45d121c41051e89bfc39f21503044a87b948a8214330bc6872ccca821fad059a513b63e1213e50e2987c5428ca1c650e7c87d2428660a990b4c87a74176a1dccbbb6c500412ba1c530fec95d3477ca1eb90a19877a427d217c30f4e87104147a1db50ee6535b62802596d0fec95d343d7208d115b3565b628021f0909f28534439a21c410fa4877a4da995e6d8a0084f94392a099504dc856e43fb21de917448208c597d4a6d8aad82d6c2f8e4c6cb136c7f6c2876155b056d8509c98db17470f938f804c8db095d0f918528c3efa686d8441828f290db174704638731c2ab61f5b056d87f6c3e761cdb10af96c12af5b3fff0ba359eb627ca159531805eeb628a61d4b0fa585bcc37e6179b0ecd85a4c152617e30ff18534c2f4650a0aad6c20043cba14690fd38265c14ee09770f7b84fdc381e6eaca0d6c2c6413b97ead8abe82772bd5b0af10b545bab677c21e8b0ac58762c2de61df30df98752c10d615f30b0d92d142eb20b592f2682774d9ea7d20a656c23243d22772d3496872ec157616bb0bf682d6c3eb614db0a9385bec150e532d13258ef5a9e5b658d0e915dcb611921e9113fb9a4b28e5b1f090e2985cec3e4e752d320687d22a65b1e23366a8704c1426658cae96c56742e3a1d910bc65d4b638a61f2704d3850cc38265760ac96ca91c37d5692d840085c2428ba1beb0b7982bcc3d16762d0540825441711762dbe1685c22ac5b0af12e06598b62fda145ca316c200437d61feb0b79877cc15e6174b0540823a42ab17c2d8f458512c3a520b88a616c7c2427ca095d38069f334f05b1f0909f28257438a665f933f882f1c2f8e1fc70aad82d6c3eb617470f538749c147a14e305c98704c286608653b069fe0438a943cd89f28257416861543332094734cb1a0a3d05728704c3e8e26ef05ad8569cd19951cd89f28714c3c060a1332fc82f1c104e155b0a6d87c9c134e14070a1982b94d19a1c54b966c5cecf3ea155b0f019f812f99b1703051e918342e8e08650aad871542d4e1ce53b0687d22d19b1f0909f287c543f4a1e730f4e87d22fe9b0801057985f2c15021d190b3c55d363e1213e505e385f1c2ab60b5b0b9d879ec16f61f490fec8519413715d4dbbd89c6d2da9b14650adc535363af60b7b0aad82d6c2e8e17c7347a8770c3e45494d8f2e973c49c9a5e4d04ee9b3d413d15e4d8400914443cb94e4d84008dabc39d27d20b326c79c427ca1cf30e7187db414da1f8704238511c388e155b05ad8536c15b608fb049d8549c2f761efb048485e4c143215850f2287812c09b161b25a2973c2ff1b1f090fa38231c16b61f5b043d857ec3e760b990fa482bc42e894b8d855285c52e71b13e50e2a826142c8a1e04bec6c5c2414521e290a94943d428b9558dbf3a93bc2cb1b095d0e298550c16863a36b4c6c5c243bca14530fff87da4154a2a8d3e8682224f91a080325a28706c3c3616f30df9878ac3e365f0d0b158590c146628ccbe46c5c2428a65cf13d78987d43be61d4b05a588b342b9616f304f9828cc2e721c2b0495853247fbd5f0d8ef28752c3d960aab0f2c9d65417721714bd86c5c243836161b0b79877cc37d6158b380a85172fa1b17090ef291434968a5cf13d78877cccbe9450d8b84877943836161b0b79877cc1556158b11305043638a614330ef18504c17254e0d8f4e89512ec1b0b430fb182c743965460db3209d702f41b08730ee6568363e121c530ace87f242966171cb106c264410321fc0be06ca1842c115c0d8f4e85aa2d81b1c530f5d87c9c2d52640d8f4e850ca881b095d0e29828f4eb8236d704635c0362ff614070aad8536c2e8e0827347a5bfd610f615fb111f85512afeb1de504b2854642e2a7b7105ac82aac407e4b44a9fadebc4154a7b70a1fac507413917df595208228c2e8e2e210aad87f6cd10965f58ac58f184f6e179f58b9d87cec2ab61f5b05e38231cd1e961f58b848779428a65cf122f8877cc29a6158b0f5585d94d7617af584ae8256c39b6155b056d82f1c398e0a3d0b818550c29456cf58400879743e960a6b05ac85d643afa1f410b3a5a3d612ba65f90b81828f2a1eb17090ef28514c173a141d040e8decc1711777585c495dd63c520a29059051dd62e121de50a298534c3c3a09b30f6485c52c6eb08010f2e8500c86e270752c3a9f9d42eb20b590a5e85ba42d261e9b0ecd85bcc37e60af3053596442fceb17090ef28514c3a960b4b0ba587d2c2de609f30ef986fcc2f3609eb0f5587fac3b361693054985e8c29a61eb304d9851742e2a1ec90f0e561d63cba1cbd045e91c82e0eb1e5d3bd89c6d416b275b533da82264fe6a09dd101f876aacf6b08010f2e972d415020af30bf985bcc3fe61dab0f4d8246c3faa0a932e9082772eb6b1e5d0435829ac2de61bf30e0d8766c824209dcb8dac5c243bca14530ea585d2c3e9650a10b79877cc37e658e10ef587aac3b360a530b499cad63c6616330b8a85174f96b15290b4e572d63cba58b50bac87d2ca1421bf30abe8766c152558b58400879743e8216750ebe82774cb2a0a1abf9ac200438021d2113ef53cd6176614d2bb9ac2f5c8fa95735bb3087fb429aa37410bf556cd62a161beb193f850c2e66b1e5d04ba879d43faa1dab05d585bcc13e61c1b05a5827743afa0b58bc9ac7974d86a1df30ff585974a86a16930ecd86fcc3e96))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45a38a9688cbc8a8559a3841192d92d34729710e9f5268e2d065aa2b8d1c500412ba15d90eec85a6415322588b751c20042e120af30f459e6e2cd4708530fc985bf464515aa38e9f8a5c4565e346cb951c7d0c28021f090f169cb34cbf268a3200e947142b2209910fa48d324b13958a38fa19a28e3c5a401d0ac882644843960a38596921b4a0b97f238a298597414ba081d1cf05dc8e3bca1e5d0fff8542c3a160b0b0b85996142de609f30ef986fcc2daa1c1b0f258272c1136174b0e358206c13ba4b450f3a859743afa081d05ac855642c8614150b6298fc413d176238bcd8216c2de61df30b0d938d2b447232f1a385a88e137e1bef20745c88e28021cc1191f5888e3bca604d055287da43be60b0b05658572c3d56085b0418886bc531227f90dec5c08e3e121c531a3685c943e4a08a50a52871dc29de1fef0e0f8747c28921e490b698574c6b6a22451d6958f0e2c5a16dea1e1c500412ba16ef3d619fca4114617470fa38556c16b609070493857ec3c4e0af50e7a87e4c2c6a14fd0e2087a842d426ac2ab61c28ac2a5628cca361c208c11457ac3bd049e5a42ddd6ac38aa28544a958708010f2e92d14589e17593e2882d62b98714010f84822c4448a1656aa61c58b4c0a964c38f848714c2bda13ed0f578738ce2a970c38a00825743aaa0b55045785dd439c60b0715228214aae871fb90e9c59d0eb7621e58a3a1c4f942c4a75c4ada1d4d0c10361bf30b859350aa6877d4305168893482297d438f4585bcc2a164d4385168e1caea87081b208a5550e2c36159b2b215150e9c86694339219a212d287173b0f9d822ec2ab61f5b056d82f1c118e0aa71c6f5390e2eb63c8f1df85590ece8a1692b321c5d6c791e2e5ebd21c77943ffe1c793221859e2e4871fdb0a1d8556c15b6095b0f938509c7c027df4ba21c500458c21f08b221c5d94138544438e1698e52f0871de50bbb8fabc2b525042b821c5e8480815043a0218500cbf0540438ebb99e0ca3f95f83bbc190dc4a3fa7840bbc1c77942b526783b1019ac0cbc064a8304db87d0cbb7a1db70f2e8892c3b421fa1057987bcc2be617f30b79827cc3be61ff305058542c37d61e9b048587f2c2b160acb042d8246c152613d904ee829f45ee6157d0ae8859e2950717090ef28797428a66303112582bcc3de615f30bf985bcc13e61df30ff982aac37d61e9b0a558216c1236169305498277437c61fe30a69916c43c6616330b8a854a428b96b03b3a28246c3fe617f3112558c0ebc061e5d04f88892c3f420af30af985fcc2de61df30ff987c2c2f161e9b042d8246c2d260a933f01df7f413b95e0391259b80e28a60af30af985bcc3be60aab0f7586fac3d36085b0b4992ff41525620389f28797428a61ff90dfc826dc3b6e1c61112587e8415e615f30bf985bcc3be61ff30f8585e2c15561eeb0df587a6c10b6091b33a285a4c15267dfd04ee92ff62f4614630a6991dd43d66145cbefec797428a60b190df1829f46c1258210f1987e8c10c616330f0887ec4139151fd840085c243bca13e5287e82be43ff21bf904db876dc2b52593d362e9c9743be6674509fe82c2c2b1615cb048d942843fe617f320ee8269417120a5105e8878e414227c850f2c543f63bca4ebd041c87d0cbb7a1db70b7c9d5f42b5213e5363e857f4ce8a14a30e0d85f1c2de60b5b0a8582aac16f616b904ca9e5f2eafb13e50aca8f804fa0216b8bcbec7c243bca13e50e2982f1c2f8e155b05ad85cec3d761f2705bd85ae43d721ca50f8a8519438ca14110b8a87d242866096505e8821dc3f22562cb63ec20043cba1453311890ef4ef6271b50bac82d6416321d1904ee8706c123616f30ff985e2c39361e9b0bf985a4c15021ce905a0855043ac61e330b19827248a1943bd8400946f43cb95dbd89f28208cb47a1f2305e385f1c2ab60b5b0bbd82dec3ef21f150b5c546f6fcea175905ac852f42dd21d1932e053af63bca09b704fc964f43be6158b05658572c3d563be1362e9f2f4e4ba523cbe5ec4f942bfa674509fe8246ca1421ff30bf99bcf4aa7a1455143085cec1176155b056d82f1c154e705cb79ec20042e121de509f282094178a17b7043b82a943ed22a8d0b8a8796437b215650b8c824e417121d110540554f6b7ba1db70411968f49279593d8b0d99d14b9e1493d89f29b174a47a15fd33a28becc2c360bc70ef98556c2b16177b32ae87c543ef15a3d89f282a547c0236370fbc548f62e121de50f2e8514cb9e277b138da983c4e7621df32a70872ac3d5615eb042d82774f33a1c1b050d85c542de609f30f4d9b7c42d2614d322d8854a4ede15bddb92e857f4ce8a1c1b0b0d8786c123616f30ef986fcc3fe6150b0f65878ac3dd6158b042d858ac2fe63be120ee872948db941dd8400957148a1a6edd8f0882f4428a20879294282a028dbb1de509f295d74152a14f30fb98f8043e4e08a70aad82d6c39f61c270afd8789ce1ba799d2ae28259410ee1e130ea25c3763bca08ad0f7187a142f6e0aa50fb48298c551a28ccabaec779427ca655d0aad873ec2ff60bc70e138715429461e652ae282a94f33a17b704568adbc3d09655d8b8487c243bca13e50b9d87c9ce0ba17c7041382d6c29b60afb0a03871543cca55c504d282a94171217b70a148a1042d09725dae78877cc2b163be1362e97534f5e16c5d8ffe95c84ab19745d8e38820a2a8bb1c53382e850cc2f8e0b4305ad92176290e098cb82ede9e438a5505dbe828857caf3a155b0fed82f1cb60a355711a455e762e761f272d829ee0446915b9d8a039c03429b61e030413997e2c73b16c1050c50e7610c6419cbecec78ec2a76155b0fad85d1c3e4e1fc7224e8e37af33b1de50a2985694134a14d30f0e9ec32c33b1fa511205067638c67e9d8a6986f8c13b96e9d8f2e85ff43bfa09dcab4ec5f043c31669d8443929b4290d7a9d8a0087a44163a082905e08ef5aa53b1f090e29859cc155215e4ae4ec7c243b921d90a64ec736c77e20adb0e639127612ba150334365627628021f0909f28257438a6) (ReplayFast.packedGroup 6 0x1ff30f4585c2c28362c49052e5962e3bca4e9536998542c3a1616f304f99e70413962698a0c5c7794a5e6158eaf45c77cc16160830a745c200427ca1e5d0a2987ffc15f2408b0e6e82b742b061d8305c185d4c3ea614ff040286fe43ff2158f05178233c9d2a7195369982a042a1614510b799fd32811713e51a738201437f21ff92d858514c11a60af70ecf9902ab61717090ef28514cc21609250a9282c9428ee1f6f0e4482a243ca6155305278273c161e7b253de293954122a5df329925842efc16760aa085d8154131d7e0b8400879742caa1e5521ea5d82eb41675d5055b5982e3a9633710ba55e82e3c760908ad05d81542d1d6a0b9e7894aca941757550ef25c82e3bb269890aec5882e3cba6e150a6a893bc38ea1e3d2c795d02e3d16179b23725902ec0aa1e8ea205c597414ba149d2f795a02e3836161b0b79877cc37d6085b3f915ffce2be6210126aa5bfce10025bf304ba8706c3daa16f3279282a02b7e708010f2e825d43cea1ed50b6a82a04296a09dcaef9c2bcc3de617f30b79827cc3fe6086b0df584fac12360975052e87354c5ca169ca0f9c556c158d7ef384cc828f2bde71c9d11145bbcec73a1400a779c7a2c171616f30ff986fac38b62989052e5abce821a0a3ca579c51ec4d920a7aa979c77e4ee6962f38e29850cc123a545cae79c249c3a4e4cf38aad87d6c3e4e1fc7382e513ce2a4e38450ec2563ce28fa09dcb479c752c2e9670f38b79877cc3d16179b0ff590452bee714530a6985274838177739d1f82772aee7149d0bd959dce15e615f30b79877cc37d6158b042d90452a6e71d9f2cb958dce3c2e17090ef2856243e2e0a9704f38779c16e62b1ea2b9c534439a27442acb9c7f5c15ee147f0abf87dfce6ca0adf141f820fabce7091d05a18ef5a9ce71f0909f28714c3e2a1c9505728739428661f4905a19ea72a4e71de50ab9875cc102a0a15048a974ccad7174738fb69dacaa8e73bc93239c542c2e1616f30df987a2c2f367542b839c4f9429ca2eaeb039c550c60fd407384b28ef4aff67095d0591873e43a8631e6bbd9c7b9410463f16b3d9c737c3cda156d39d984f9439e6087eb9d9c74fced66087eb1d9c731c68e27db3856d8736c565d6db3843082e84150175b38400926cc10c625e90b0e8d6342c820bb0a4d9c5c2428a614d30f0e85f8c111216c9052288e5c11e176b3a8998d1b2ad67150b0b8585bcc37e6259f040d8717295671f6d1a365cace1622290aa959c5c242a16170b2e9985bcc37e61e8b040d82e242a520a5ca259c2504150178b38a188f7242c223976a459c2ee437b170b38a969390c8b4560b38f2e99d1448ee5543054982d64ee6714bd3f5655cce3cba175905ac9e16415d24dd2b599c7d0ceb8216b93ad187f62c66708230fbc50cce29c60a3cbe99c78b411bd5d33ad1987792da6708010a18820c414225744b299c4f94124e1d270aad87d6c2e7608071a77544ce565e095b0bad8736c2ab61f5b056d82f1c591d56338a2882944dd4546338f368205cf8655a338a8585c2c2de61bf30bcd826ac5c19423394f882572f8671ebf2e19c257493466d930afe85c0c3c060a3d0ba387d1c118e14c70e638556c16b61f5b0a6d82b6c3c7614bb0add875ec39f617fb0fc38249c3ef615a70f9d855ec294e14fb0bc38736cd3a61d3ea6e9c5fcc3e321ff3048d827728ba71e110418878a4171169d38ef284f9450c234712d119714c3fb275530e5287c54a5a646d30efc85a3a8da7168f3569853dce5a56ad38ef285b14155d72d3bfa99534aa5a714010e71879c412121f2d0f90829b43d821c40aa69c267c155e082f0ef298d4c102a096505b282d3c3ed27c8d3e865fd4e3e121de509f285e9428ca16050fa48267c105e0aaf31a9825942cde0af137fa58d4e10023bd33db885d6416b21ce93e425d54e27ca1c550f329f94cf4a63bb338a95a54e40661de4a4a9cd63c289d71538b47853dc133e4e5304175f94e39c61e7139c685e4a9ca71de5055785b14f4a653f505a75e94e280272230e20858643e4216b9048487d0c38e234c2ae29c7c2427ca1c533829871543dca16e50a1987d243a3a48538e389f64ae0a714010f8484f9438a61f1515eb8710415821ec1048487cb414da146d0f4985ccc4d6614330fa487f0c787d4393a3b8850cafb2714011a1b820a2db2770930ba38231c2ab61f5b0bfd8249c3e7614a7042987e4c3a7e1de509f28714c6f4222b30e7185d8c2d1e14f704cf8510c155e143314308d1b42d8a1c130a39871542cde1ca50efc9888c169e1f430fef8b8bc105e57f511268a622e1271de534d1874fc2d1e14f704cf9a88c716239451a36877e4a62628610a0485fc42e762d6f1a5854c4e27ca159d2271872943e2a6de31db08249c2a4e1d270aad82d6c3eb6173b0f3d85dec2b0e09a70efd8211c128e08070f969c84c39c61e710fd28219438da0a6d058687c72e42714010ef285674155e16c530098af5c38820ac10f60829b428da21b30bb189acc3e3a0b230fa185992c027082f23f182d3cc09a1df305858216c9a86298934c651f8e3e1213e50e298719428ca14330fa4825742f8632c32706828f2dbc71de50f938229c294e0aa714268556c16b61f5b056d859bc3f0e1e47049387dec3c4e0b87045d8731410a61f931f308b6343e5a1ce305918544c155e14430bde9888c6d5e0b4f14c487d0cafea2aaf04175138e3e121de509f282574f4c61f2704538529c394e0aa714268556c16b61f5b0a6d82b6c2cde17fb0fc38791c124e1f7b0dfd87a1c3c4e0b870f83822ec398a1c55042987e4c7cc22d8d0f968738c1646151305578510c15fa622305a787d0c13ea2aaf294e8579429520bccbd31ced84124e15270e938556c16b61f5b0b9d823ec39761ea7040399e8c3fbe59a304179350c2a160b0b0b79877cc15e61c1b0ba59568c155e22452aea87812ef4714010b6085062cf471f0909f28714c38aa6da30a19829cc13ca0b230fa482234391a745cb6d1c24742ec64bb0bad1d440427c955a38ef285b149585)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ccaf3dc5db44a316e7b8ac58b5c29cf71f431b9b5d9ee3e8609b90ebd82dec2ab60b5b04ad85d1c38f637c8a93dc7794138a60b2a13dc6fbc3c5a1fbf0e7b9deea98f708310a1887e4428225fbb04db9b4cc3b6e2fb314c790b02a0f713e50e1287b6280f7147b2679829eabf771f430f5c8cbfc7bfd77bb8acf92eeaaf77178f0dff827147cfd7bbb8a0887d3c3e867d9aa5ddd16ecbb7573bb8b0b870dc16fe16df312d9042abb7708170beb9896c2f7e168f302a8737a8b771f090beb92aec2e92149738e294714cbf25cf305e385f1c3f8e155b05ad87d6c2d0e17470f938521c14f65b3aa55dc26fc897572bb8418850c43f2214113ecd87d0c3e9e6d330e178208c87362fb2a25dc7794e38a51c523a19796cf0766f3b0bc78271437fd7f3b8f4d8cdc42b356f3ba3a19fd54f075773b8f1c85c52ae7708010418850c438a27b8aad9dc50043e1213e53c1d86f842fc20811291d85a5c8c7617e7334d820c42862563b0e1282b8471a22c29044e829749de61beb2fc585bcc3cce5633158b8559aac770a672e1d93f6a8c77095d0bb6820d42eea22370f5a8ca82a47713e50b12823b4b37247d8ae1dc7794118a09c50b6285a5c3ace08ed296c5e0ee3bca5e5b3d0d91d0c3a7e7fdb0b478271410fd7fdb8b4793f6c10fd6fdbb34d874fa9fb7674521b85df6e100217090f849876cc9b61d4904eb991cc106214311c398f7243f2216110e2b82a0410462fb3042882f1c1712155b277985c1c2d0e089d2aca5876e100214010b8487c242fc2081109f3991cc106214311c398f7242c22156705408208c5f66085105e382e242ab64ef30b43822742b9964dbb5ad850fc77e25e5b0e478779427ca47431a94854fc138a674521b885f7cec360bc50412829bc395e7bad2b995ad6e100217093239820c4286238731ee4858441502085105c487a2c2de61beb0b2e87fb4137e3bf11a94874fc2eda4a1917d9820babcb713e50bdf8709437de611aab2dd9a6c10621f9134cd93a6c13de38730ae75c96e8e8608ed2e5c5896e2b7e729b3ccc87c2427ca1c530df792a6c2bda1ded0df685bdc16fe16df2ccd905ac11fe143f0e79878b48b36669b0418850c43f2214113ecd87d0c3e9e6d330e178208c1146439b929485732fb3714a31a3982e32db37095b3d7a8556c3b860bc704515166e2e7e1f6d35115666eff966c2ab4cdc20c428621f910a0893a6c2b9e6d330b2787d0c94814e9b8411853e4531e08a2b34dc542c2e1616f30df98206c41fd4a9bbc4d94a6ae537095f258d54a6e3cba1453308d82a8c3d461ddf2e3586ffc893654d535b55126ee8e61cbebc4dc200427ca1cf31f0087c9c294e155b0fad851ec2eb608c7338d8720487961576b38dc7974d63616dd21e58777ad637731b258ddf82c113d731b8ef290f2c37be2b2f1c68877646f9271a3308296014129e0bcf0a57871bcda660aa50f6282594d2a5611b8a7b9686ccdd57e1b8e9f85db457ca63b31a4c5d86e2eda2be524ec8d2628c374feb2e0d5e86e106a69c4ad0ddafac125a4c9d13849086c9fd61fdea10dd706c3fbd7c1b907982f1ab83771c532fc82f1c2f8e1fc73a428556c16b61f5b0ba3876ec14f638d10eec9006ea80a23890f0c870d411e94feb9eff82f1c3f8e155b0fad85d1c14f65540b5f5c20042e1264731de48f72470e608310a188584415020821042882e249de6089d0a00824b4993a27090e208c4a42e8e155b0a3d82f1c3bb22fb30ef48513acdd77aeb20b58737af5d71fdf0f1693274cbf22b2f05e387f1c2ab61f5b0ba3829ece34665050eec857646f925805387582d3cda66082eb875c77942a16170b0b7986fcc169e0aaf0b3787a2c10360aa50a6285974d4160a5cb5b5c6ffc3c7e1e2d395193274cbf22b2f05e387f1c2ab61f5b0ba3829ece34665050eec857642ed25805048c8b4cac2d7669d0bc6505ae1002170918c7999acc8e608311ee49af2accd708010f2e82a042c220ad50a18871d412ea150b0a3e9a652f8d774730fbb571ae100217090ef284f943cba1d1305b99998476e2704b3e15871a414d216690f348203c3c021d010bae85374384a632b0afa98aac106214310fc885044dd561eb7219587844f256449d0a818220c17121f470463878b414a20b5b0fad856dc3ef6157b041185f64529a440cb755c4f9410721f43395582edc2bd217a52395856e4af5a449cb955c77943d8a50aab155c542c3a16170b3cd285bcc13e61bf30bd582eac103616b50b2e8297438ea3a7f0fea542ae2e121431117f85fac13e6160b04958224443fe0ac90f8251cae27ca15e90bd2904042ab6095b0b9d97402c6572b1f05bb50cae3c5a4c9d32fc82f1c3f8e155b0fad85d1c14f65ecabc95c5c2428a61e8b04c582e2c9de616f304f987fcc12521ecb0df58242c3f961c5b0b2e9c8ac29a63bf90499854e2e45714530a4e82ecc2b66345ebe15dff2c2f7e6c2bb74e9112ccec20975279282c2c2e1616f30ef986fcc2d36159b040d93f2c14b97fcb8f2e823742aba52caa7e5c77943cba145304ee822f411264e4b0b495af2e3c4208510e3a82e24548e5b34a1e5c4f9412e617950e798f804ccc23b710f938529c2ab61f5b0a3d85d6c118e449d382597b2c565e37c8af65c7974de9608dd0a6e85574a5962b2f38d187764c20a38d12c029d92aa5971de50f2e8514c3bfa67610f3a9bfcc3a160b0b0b85825f413e61df30df982a6c2b36081b044982a4c2cba16331bcf5bd2e565e08010ef28797428a671a30eec9841471a21769048c960145a66764b31258740413ba6e9d33b0825d49e4a0b0b0b85822f42de61df30df985a6c2b36081b044985a4c14ba4e4b8f5988f22ec971de50bb782ebc2c1e16cf0a9782594154a14c534a99b4cac4971de5222587adc2b6e1fb705db82594158a0aa52dc55112e10021e5d054082774dd3a4ae4b825c706c53de161ab025c233ccb160a2ebfc5c9a643bc95f8b8b84850c455e208010418850c410a27b8b850882a02b7171de50b8a92e14155609ab0ad585bcc37e6) (ReplayFast.packedGroup 6 0x9370e5b8b204cd4e17470eeb8556c3c761f870e138cb5c16ea3716ac2bc76fc3cba1453164085d1c118e14c70e638556c3eb614db056d878ec120e1f870e1387cec2f0e1cdb24cb82a8c2d461bff0a498a1846a5251970f4d8766c16de16f30df982bcc3e967858a4cbdea5c8d2e087ea8cbc7c2427ca0bc51a6f5fa5e10721f4309ec8e6fc298608232e4a854ba8d2f66a70e9f5ea5e115a13e51a948d1c4178a671732b39725c3a5a7fc6ae4bc20042e1260970bb7854fcae661d4b0ba585bcc3be60af30f4582c2cf22d60978fef9bc5c2cde77a719535bc5efe76660b1f3792a9c48ed67178be6828b4ff8e1fdead8bc7794154a358f330b96582a62f08010b8485e6c10b61c5b0b79877cc3fe6150b0af982e2cf22f08311ee4850c4fb4e0b88b88bcc53438a551178b79853aac22f1f4316059d702fc2f1de50b5290fd2dc2f095d057a873d4286a2668b30bc5d94ba65461784ae8550c16866af2b50bc4f942f8a1f93386c8214ac42f1c530bbd87c9c87255c178f399000411454c17840085c247d3e0b890e2e821444a9a1beab40bd65849a86144eb80bc4f9439c6142504295005ea0b20bc70fe38556c3eb636d2bbf3db0242d2557e7851699dcacfcf14d30bd182772f7cf1e5d21ce8514ad7cf1c5509f28714c3b0a16850b71913043c095de784ae82c0c39060a3cbaf3c514c2cba2331052e5179e3e0609230e118588c120675c0b8f3cf8043e4e14a70aad87d6c28f608c7308253b9e100227db0a88824442c22250705408d51c77ee3367373d9a3ccfa0d42e79d4d9639c44960af333b985bcc4dca30db0a858a52c3fa158e798c789b9461b6294b35a35439e6a521d6110f89390afecf1dbf37b357d9e15b61726b7b3c500427ca5b6705c085a5c39e67b678b12918cab6cf13e5043f873cc2c4a17d72e1958d9e2e761f3b045d8556c3eb60adb05e38231cf2c165678b8487794154a5cf10fb4877cc2eb22eab05858562c8ba67b70af33c556cf4156e678400877943cba0815050a8a624f6e23bd30bcd8216c28b616f30ef986fcc2c96086b0b0d9813495864b450bac82d64929a179d303387d042dd24255053a5819e10021e5d0540827a43a421cbd053a5de9eae661d4b0ba585bcc3be61e8b0a6585f2c3a56179b0f5584f64db4d7da784288584415016da78b848779412ca22810a8c85c542d4a31ff1e335a69e2a3a4852a4d3c5c243bca41dd0df28269417120a5105e882844a38d76a7b92e9b174a47966a784b690dc28d4f1e5d0bac82d6415d241aca553dc89c16b172a78fa196c02a54f1e5d0e9e96a1491661e58ae53c57f49c4e3208a653c79c4e14e610504ad85d6c2ab61f5b0f1d87cecde4d70a78a3d859ec2ab614db0b9d874ecde4f2861058453c9e118e387115ba55c9e28f60a7b0b3d8556c3eb614db0ba387c9c3f8e0b2717d08e13c16455d278435871ac2de61df30ff59371aca4f3b7112f79fcec84f559278e0d8586c2de61df30df58562c10b646e4bf13ce844ffe6680b2df95389e3cba6e1533b99ac542cba0a5d1fcf85bcc10d65d14b913c79742d26773305495089e3cba15d5049e87ab2d84f29df37705309e7422620b2df95509e3cba14d50e3a87cd46bfe09dd049e95352e04f15991c685409ee0963b7112f79666aff8f08350fba9bf1e280209b50f96871042ce20a6d0a368247413c56bc78a1982d0c3a4573c78ef2826943c227f8b2ce385c52bb8f13e50b129c96a9b8f082d3a055d71e3bca150b055598b04ee760bd0ace3c21e417a169c78516991cc106171c78b169f82aa38f08010540822443a326cc6af63c797428a60af30af985fcc2de61df30ff987a6c10b6091b33a285a4c152614630fd19fa72b98f146304ee5b31e3cb21c790e1c850e4ba660bd0a263d6d0c145a54730a275a31eb2c20a2d32395c31e391e158f0bc782e5c731e547304875bd1e27ca17951f0087c9c294e155b0fad85d6cb3316b47af45964f2968f13e538e287654e80d634789f28509439c66a23042987a5489e57547857984fcc77a616f30df98752c3c5662c10b158eddaa28f65f9272185f5c3bca35293cfc859b44bde0b7336425991e280213e504ae92c1c118a1d950bca822542d2a5c872dd49521ce38a65f92721973cc80f60bc70be38556c16b61fbb0f3d85dec2d0e17470f9387b6c3b760b7b0a4382f14104a6a871a949e7e438127987047a870d4286a1c41051e858643b8635bf0fec8a98c99f656870ef25e61e28021de504ae87ad4136a15750bcc828f43882620d0bec98ccc99f656879f259d92c16e63b71382596cead50f1de50f1b872dc16e63b7138259fcecef755c8789f2859b42c4a64072a43c7c2427ca1c530af6877b437da0a7f05bf8263c11fe72bb0a8582c2c2de61df305e2820943836174b04b787abcce8a5732a583c26fcd20d7307b8259982cfe766e7b3e83c77cca4f55d07840a82854122a5d32ba83c541c16b6148704238289cb20f35b704c65a41e27ca47fb0b369601cc80e1f950ffc94becdc0f17d712529d81e106a761b3c7d853846a52095b046d8556c29b61ddb0fc385e1c3b225c9d0f968547428d974078483883cc50d16407a721997e4f00f17d733fd5601e28021f0909f2851547c021f270aad878ecc28217310f9882422eff7145530a08f802cff735293cfc51fee3bca7efb04b9855cc3ae60b73040a82854122a4dfb30fd9b7eef5f613e4a6fdc4f94c3f61f950ffc9c7ecd3f61f3721bd5a7eea4e60857317d5c7ee37fe52730b67587eeb6b26c8530025fbeee096660b3f9d9b9ec3be64afb357d856fca6f57afb8dfc87fe499f56afbabdd8779295f713e50e7994bee2fae62fb89f290dec392a09950fca90d8299f71e5d0a298560c3b060b8330255e3ee12ba1c53041a85db4ec3661411a948256c39b6155b056d8241c110e0bc70e6385dd4bce61eb50a19828f42a866dc0a9bdc21fca4f6168ea1bddf89411da614120bd8d4a412b61cdb1a84894442ab60adb05e38709c124e1cc731fc8748a82f749d91b0c5f9ee3d6a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b7367756bbe2fae6f6eb577c78ec1676155b056d85d1c3e4e1727296c573be125a41b6b677c50043e12095d0e298568c3b5e344f049385c9c2ab60adb04ad85cec16763529143090dbadedf0aaf04969f892eedf14010f8485d1c118e1cc70aad87d6c15b61e3b0f9d8736c86df1d090584851c414e23fd0a6b7c779427ca095d0a2987ffc120a16c5055287da4cb5e15fd2e7885d643be60b4b3db88216c13e6081504959cebc3bfe17170e9b87fdc3c3e1e5f04bf873fc27fe162527478577c11da1d030a41828f42e8e08c70e638556c3eb60adb0f1d87cec39b628611a948d1c4161251970a5f872c43ade0a850eb28598c29a573afa7479f6bc3c1e0a830ebb5f6be39be0a830faf823fc2d2e1f1f30ab596be137e1f0909f28714c3ffe732f0f928229429ce17570b3b873bc143e1e1f058f8574c3e3e1cf30b1293a3cea8e54f70b77823b4125a68af2e5c8d4a487861def28fb85d2c3be60b0b2cb09dcbc13dd68af89f287e5437f215cf15469bf3c1746344f04938b0dcb09d772fae5c8d4a4878679f90ef78becc2b9e2a8d2c075ccbe69ce095d2297820f4287a1d1704ff93a3c13be092d0476906da8a5f140109f282574f19e7e4f04b4855a43ad20b6905078783c39e6162527479d51ca9ee1d770476824b410024ecf051685ddccf9e5cf3042982e8cdf9e2a8d0edb8becc178e155b0bbd98ccc85821e650fc888c34ba66358d05e885c6489656fcfab6188b343be62c3f2f6759f3e27ca1c530a4a87a5437f21db715469603c10ee08f738e782e8c689e09270a938556c16b609fb0f9387a9c3a8a6da317265c73ead86281d1166877cc16325ecf8bac91bdca8414ecf89f29959c98ee528f0bbb92b3c37f25d770edb52b3eb9e64c7b04298742c16165d3305d1827cc3be6092b0ba595b0cceae6356bc67c500427ca095d0eaa82d5416be1f5f0e7985894c29e4e8f09f28714cea8e54f70a4f823b42eea09070e8382c1c2ab61f5b0a6d87c9c3f8e0b2704299a53c3b9e1bf90a518228c1666298ab4a7caa34b01e146f388b87a7ac29f4e8f04968527afc9f664f0be69d93c125a6b76bb27d3a3c125a13deb327c4f9412ba1c5324278568c3b461c97045b85ffc39e61625366a8249c2ab6095b0b9d8a184b09e4e8f09ef5613e11da352934ec5213e28021f0909f29e63c2e621f3104a4872dc39e6162527479d51ca9ee16d70476949dc145a09d7320387e5437f209090e2b878ec551a155b2c0785d1c71621dd6bcc7c50043e1213e52d8786f842fc208110b4b873cc2c4a768f2747c58b4e9ed768fbaa3953dc2bce08ed3547850b498ed6a8fb14784f9c145a528fa98b9d75ac51f13e504ae9ec3c3f2a1bf90ab38aa34b01e0b670bf38a1b4968e284d041a9c45c2eea09270a9387ad42ab60b5b0ba3876ec2d8e0a3d3bd1981caf61f59b92c1c56c3eb6ee162d3aa3953dc2da20a2d26878737c10fe6d0fb93b84f929a1f13e50fca82154292a1e950eca86fe4d81e1bdf046f82f3c551a580f0e378537c3eda286d14b88a134e22e09270a9385c9c2ab60b5b056d872ec3d4e0b3b34d39b68c8e596c0fb4078ae642a5e2a8d2c0785afc2eda7606ac07dcbdca3ed680f84769afdca3ee73f70ea582d2c2de609f30e15824acf7ee0a051166872b43e097bf7954698bec2f9d6bf7adab98bec2fbd73f78b84947dc3a960b4b0ba59edc42de609f30ef987a2c2896179b0fc587facfb1a0b890f089ed5aa3ef08010f2c8b0fc2eb254210f3191bdc3be6152b3fac95b0a8def1de505658572c3d5652a70b8a5cbde3bca14530ea59edc4459a16f30bb28598c461574f7b0bb9959aa9ef1de5040a8a624f6e2179b042d8516c587e17590b79877cc37e654210f65878ac145616cb1ebb93d6414097b77bdb384f92b6ef6a7735bbc4f94cace66770dfc985dcea8e0bcf2ebbdb4cc2a161d0b0585974cc2de609f30ef98532c1396174b29538b0fca8416177b02692d143be6091b05858562c3fe617f32fc5599de39be54c30b36879b4decd6a778bda949cca4ed72778e799771aa4ef16d13c9b974dcb56e41b73bdb5b1de916e13e4a63bc7794154a1f6932b39d51cae76150b0e8582c2cba6616f304f9877cc3856092b0ba58b0fcbb6d77b789f290edc13ae1cb73323873ccc80e1ff90dfc8215c9d2a1c56a1dbdf35cdb6e1fdeaedbceddca8416db78ef2916dc154a1f693aa39991a8b6f13e528db85b3c3ff266433c038f7faa36f13e50b1298bea836f13e504ae8714c2f061f83049b827fc39e616252beb8748ab56f13e504ae8714cc16e730704b6952dc2f060937051f8533c3ff24940aa5bc25b43fbe17d709f29f35cee6e48b78ffc9990ccff63dfeb05bc7da4b27a5cc10ef982c2c2b165f8abb9bc4f94cc8e0af32e6085bcc3ed2150b0ea7850c4a28e14110fca87654f1f55d378b369982ce0967f3b373d877cca4f66c84bc9bc20042e1215f5298b960dcc8e6660b1db88f9bc4bde7f3b373d9a71c631e14311ee4877cc2c22527b05408214417121e8b0b7986fac2cba6c850edf85f5c27ca7cd72d6b87fe4efb5583789f2859b43f1a75d731eb94f5c126e14cf04ff87fe42c4a255f2bebc2f1c3f8e155b0fad8256c2e763529143093902a7af17d722eb58f5e12da27db0b088244477ee674525ab5d75e28a65b1713589c75a8baf13e53e6b9275c3ff24cd6a4ebd6b5cd9ad71d78ef282a943ed259611ac7854447a165d33043c82d944f523ad914228a892b5af14530ff68707429a65b170b6796d5c3a9d7cd789f285e54eff56cd7ba6b9335ebb8e087eba6bc4f9437f268170b8586fcc10361c5d24a982d3c2a22367914225035e38a6095b0bad8556c3eb60bc70a538fc5aceaf17850f2c51d5e39620908bdabc26c4fc2d5b5789f2873cc8f314b5799539350c549a46a6b1abc7794154a3c08beabc779427ca1fff0dff8700c39e65dc7058d87fe413e61ccf1625824ac154a0884b0abc57f43e060a832b2b821fccd4e76578bb6874faacaf1fbf0a0087c2438a658570b9887cc42962) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d5cc08755416aa17550f738735c39de1f9f052f82d7c2b0213dd0faf822bc293e16250e7982a0c11da1c537d2096584153e1d2d0bba8241c160e155b0a6d85a1c3e4e0b270fc98214c3ec61433043987ecc2d99fa41840085c243e121e5d0a858742c161616f304f9877cc15e6140b0f458532c38561d2b0e0d85e6c3f1609cb0ba5973c4380a29894bc0974cca54e24bf1f85871f410fa1fbd0a3e823a41502d78105c4823243c22092d386185dd43d3e0907058396e442ab614db04e485cec3a761cb1143087d2412120af105b88711428ddd781abba85c232f0317090f848779428a61c530e52826942b4a0b890a69850a41566ad8104938549c2ab60b5b0b9d87c9c3b760afb0fa4850cc143214710fb1876135b031c5304299c05c3ec61e9f0a199527c3e4e0a9f0aad874b5f30309070bba6e6072302087eecc0c74b4a38999818ef282054142a731ee4c0c77942ae61d73040a82854c3f591818f8484f9438a616250e79929fc2bda1bed04198585c386e167f0bbf871243d5e16df0541823b4dafe173f0ef285b45350208152abf66a062e121de509f28257428a6fe01057987bcc2be613f30bf985bcc13e61df30df987fcc2a16178b0ea587b2c15561c4b0fe582cac2b16085b0b158246cb2c2143f0e96acc0477a609a50ad282e2429a60a9d7980870bcf5e253ef05289282412320bd10e949d71c12de163905b8858f43cf214c3658087e54292a49550509828f42e8e1cc70aad82b6c3c761cdb1a948742396035cb933fd8228be6036a7f09f26cc063bca13e50df2969fc2e121de509f29ebc416ca17653e0f99fbc1712222920f787844e78e17bd04e48510cbd0a1cb10a5187e55620214e11a948256c2ab61ddb0443876441719b10184ae82c24d3b21e3b04298556c29c641c4ff00c7795cc028e010e17ad80437ca0b65356f6380627ca1bf926bf6d8063bca651f04d29a37bcc031de509f28542c3a160b0b0b8585bcc13e61df30df98502c3d1614cb0be58706c2f361f8b04e58596c2e965cf1040d90ffc3f2a1bf90e17aa004ba6654df04d2856943c761d3b2a4f8556c29b6143f04ad85d1c160e1d2d308f6a006100217090ef28797437ca52a705b285d94cfde09dd05c4888a43cb21fbd0a3e8784411d209c90540872c428a242ff05908d4a416e25e6704ad50ffe10021de50f2e943fc37ca52a704ee8fc2c38fa087d0fde851f4b72208e9054082084125a14010a29972e46a521c41053890bfc385e1bd9344f850fc145a1511176593cd438b942ff8ef28514c2eca14510a69859e416420a3905b8874cc2a120ba3059d97d9c689d50ff8ef282574ba6609a50ad29527c4b3e143f0e96972e46a5279f904518528c29861dc30aa190704147a13e3183885d1adaff1e713261535feb2c2449f0a1f555fe3bca13e5050a8a624a4e63bd33db885e6c3f36085b0be6828b42de609f30ef9850fc3d961fcb2e789307cb4ff1c2f353fc6fe4f13d4a7f8a0087c243bca13e53a4f82e042fc21fe105a48745c392e1d670af382a0c11da6aef30af9b6fc2ae61d73040a82854531252730bce9edc42f361f9b042d85f342de609f30ef9987ec3d961fcb2e7886fe4983e1566b6dfd40fc8b7e596109f3874b4f0f145bf840085c243bca13e50f2e8514c2a161d0b058585c2c2de609f30ef986fcc28161e8b0a258532c2f961c2b0e958706c2f361e5b044587e2c1396165b0ba5973c41356553f0b8a826942b4a0b890a698967cba7e54df052896fbc94121c950e948246416321d190e2c82d9c16e249552a1082a0427c61e3d050895d0c2f655d3f8ab3824b49a7f687918d08becaaa7f08010b84877943cba1be52953827747e161c7d0fde851f411d20a813d1f86f64eeea7f8b0a21824b4d0f17a3f8b848779428a60b650bb285144171214d30b3c878442c3a0a3904e4874cc3f620ba30e568d13cb686092d2e7984f9aa07f08010b848779427ca1e5d0a2987e5437f215672a6f86f9416ca1765356f8542c3a160b0b0b79827cc3be6140b0f458532c3836179b0fc58272c2e965cf105c48534ccfde52a70f08858743cb209dd04e4823a428fa1cb105408242428a20b7105905ab7e100217093a6f8752c169616f304f987a2c13966edd05c45d37e823e7af0aa6fc7794ca3e09a50ad29bd7cd1bf60df0b798752cfe3e7af0b06fc20042e121e8b0be59227adebf08010b84879742a161d0b058585bcc13e61df30f4585f2c4b3e080b0ba5973c417125bef052882c643a321c593b169508415020b710a9e828448eae14c0b0afc5c243bca13e50a2982bcc3de615f309f985fcc2de609f30ef986fcc3fe6150b0ea587b2c15561c4b0fe582cac2b16085b0b158246cb2c2298909f3874b4f33e3bd304d285694171214d3054e82acccf3e15670dfc9e1e2cf3f13e53d7894fbc14a24a09048c874a417a20b6705b8858e4f0f21e790a4a8530c92aa0a132f4293cb2f33f17090ef28514c38a61e650df29b27c2ace7af105b285d948dee542105c48534c2f7a73c70e1997a1428861d2336e0999042866570520f987c9ad93f13e50dfc93a6ae93f1bef360f5527e3fda0a2d2b595127e3a5a789fae5c8d4a4d13f79f917d95227e17120a5105e8828442c722de4bf8fc20043cba1ecb29f782c643a321c592a1082a043c7a0a113e6082f42e63f29893db88ef4c2f361f9b22f885bcc13e61ecb0fe59307aca3f1de50b8a9edc477a60aab3d7885bcc2f96701eb08fcd4a4dc2d411f840085c243cba7c1f0540851443a320bd10f2c8784429d21c3905c49508413161fbd04f99e082f83f08e9050899d0ad83f76ef0e6f5307e10021e5d2df782c643a321c592a1082a043c7a7b04b80fc20043bca17152df7974cca44a1d190bdc82a0414220bd0b3f7c2c6417725a852a1056fbe10026cc70f2c851446d3153efaef78796428a214e93ae3577be10021de50f2e8752c15567af10f2c85c5429d208e904d29508415021fbd2c10507be2c961d4b278295084f5e14eef8b60890daeddf0a830476973bcb5de) (ReplayFast.packedGroup 6 0x7e99444872246993a2708c448dd21446be5c84d848c21652121d0918f4387b33212309f126b7a0b0439ee087f0fdf8d39c27ca1cf378f085045bfc2159f6108857f43c0617034d08876fc280242330ba387d1c118e1cc70aad82d6c3eb60adb0aed8776c3c7615bb0e7d8701c110e17db043d857ec3c0e1e870f9d8736dd22217cd0a91a31858a2209810ec0bb8857421c511fc8885444fa65f911a24a859b4f6edd9118b369eddc39bde911c630b98459c421de509f285b442a2254c36b90bf504295e15e7046f87db413261593048a85f94398a28610e37acc8437f2f4a105e7798462802166d6b90826043b02ba11996285b442dc19a118f848714c2bda13ed0b3f87abc2dbe42330ba38556c3f0eb6a0e108c5b442a22ffe14e08859b523819c11ec089425518c2ea613e99b50443c5a13e6ea08c779506828ac10e6282abc3c5a0a6f2aea85f7bb0231dbf4630ba9852382081709f28737c2c5a1e6d3fb387e54155e6aef54e0874fbffc31eaf481085b7bbfc314010f848779427ca095d0e2985ed4150608ed7ea087315d3c283e10af686fb42c2e1c370b3f87abc12de15110496850fd40421f952e5cb2c04fb3635295ed060f862a22092d0df7b218428021f0904aea978553c217e10408821243acef52105b36978627ca165704abb930413ae1f952e79af703d3c3151164f06a786fc4a0aaee4f0c2a7c3a5ad7a0f8f0ed3842f9a092d0f848714c2b3e9ee1757085c94114a0a1f4a3067b863e121c530af684fb42cfe1eaf0b6f912543cda166d0b9f879c439c66d7f0e36908cc41e61f86f570d49cc28620b0b0ef9a4b842cda1f6d37ed64b863b7e17d70ef28737c892a834130269eddc398a1523040b82abc3a7e55d50b376d387d74216d172308567c3e121c535870857b427da167f0f5785b7ca98683414810859b5f981b0e18edf8500518c2d1610f0185c0c846617470fa38231c2ab60b5b0fad8576c3c7615bb0e7d8571c3ef61f3b0abda3585b6c209810ec0b2a83b6c313e543308a1842fb2d3210f848779427cafd4105e7852bc398a1bf93bb7871bce0e616e10a72829c44dde619d0484635863bca13e50b36bb884a986fd4105e7852bc2bce1cc50dfc8a18438de14e5041189bbceb82086521e68230ba2c31de509f2b99842cdaee212a61bf504179e14af0af38731437f21c6f0a729a50c50c2d3c134638237bccc313e57530ac9850cc315670af386fe4a9869a618b16918cbd4c313e50b2b85b5dc98209956ba06c98627cafc610f67852bc37f2162d41a09b64bf8c313e5663082f3c37f2687918d091b0b98c3f5c12a61631863e121c530b928229528c3cba10b97791863bca17b50541823b5fa821cc56bd0826fc37de88616430c745c836d88618a0087c2427cadfa167d085f843fc2156705b386fe429ca4e9aefd0c4f942cae1c570dfc934fb9f4313e52ee39f89437f21eceebd0c500412ba1d5505aa87b9c39ae1cef0fcf8297db44208aef5d0c76e437dedda0e5d0c5bbca98683410b36877bc3ce21ce31ada82614846620f30e7d6f6863b869820eed0c76fc3e12095d0e29ab4842bfa0a830f0185c0c2b3e0a3d0ba387d1c118e1cc70aad82d6c3eb60adb0aed8776c3c7615bb0e7d8701c110e1f870bed821ec2bf61e070f4387cec39b686a10af684fb43d5e16df5b50d530d0682166d0b9f879c439c61c6cc350c50042da284214550826043b02ee216550c5b8465898aa18ef2b5c842cda1f6d04c98564ca98644c77ea0852bc2bce08df0bf28731450c21c6f5990bd286280213e50a4a87a543c460a23605085d1412320b99111f820842d021ea10e50858248c5a0b350ee69727477ae089d33167028628020b710b7882bc437e21c41056882ed4ff1a0a410ee6822749959d7218a0084f9516421e810eb38579c143254c30b16a0d048c6617e70f4aa74831643286169908737b664343cd261674c8627ca162d41a0970cc3d2a0aaf3bb79bbcc3a7e9d218f388738c3b09ad218b6885f5c102e8e20fa90c4f9d7b8209270a9382c9c2ab60b5b0a6d85a1c2b0e17470a438211c128e0b07370baf885c24214350eba92dc3c2431c530ace856343b1a1f330b8e6f8863ce21ce3041a8ea33dc43166d0476b3886a98616d6c710c500412bad8210eaa82d543f3e08af6d10859b411da54c30a4f768863bca1c537610a63050682fd410a4f873142eea146f048382c1c2ab614db0f9382c9c3f26dd4104297b08627ca1c9504ca87e543b5217a91430b9d042e76149f0aadbe60308431de5048a9b99d3301d82184dfa2f0330431543051e85d1c2ab609070e7a82bd4136a31c8c810d530c2cda8f40d010c500412ba08ed7de08556c3c7609270fc98214c142614e3051e8731c15b61cdb1a9487424161216f13d307ef0612ba095b0ba39613c3f260853050990ccb17830aaf3f12bd7052381d3c189f29a50cb73a782d0e2a8770c10ca51ccdee0c7e4c10a61c13050987d8c29c6664167607d70627ca166d3577b6704392a09950fca876a42f52e7410e6f7670753821d3f74e0c79b439bda9c18a00822b452e270230f3893bbcc68d91c1aa618737bc3831f0909f285cec3d761f490e7297ab3bd8313e50fca98d9c50c1aec1b95982e239d83095d051e996342e8e31910e9165b0638a6095b0bad8556c3eb60bc70a539af1bb58313e50a2a91d8450c1aac1964093ec4eedd8ac1b733981343be60b0b0ac587aac2bd61feb686060b066f6a13e4fe60d08cc2e7e17470e71879c42ab61f870e36633062e12145323728297417667cb4f260c50043e1208410a2085cc43e626aef0484663062802095d0eaa87d542b0213dd332687a7ba18317090ef29530c2c5a59610f36850c410621e1105c4824a43c522f990e2e63d06dafe54c30f3685cfbae835cc341a08775bce831f0904ae8714c3e9265334ea089bbc11761f9304299c05c15b614e30553850cc2826c3410acf828f3868308f741a0c79b4a985fd419a73873dd1a81dd418fb18b9333a8313e5043287d8cca66344ec6a0c500427ca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbaf18df785f5c28021f09487887b8437c217e1040882e9c10ce08e70b738285c2a2e149704248592510e288514c98ae1442b3a947109f3878b4cbf20bc70be38556c16b616870aa38521c128ee121046a871d42e6a09cd0f6685f0c133990f18a29bd5c43fceaf710fa9828dc2b1e0a610ef2877e48fa9af71c9b8a9dc43eae1f6f04af87c3d10e20a61543869dc62e12fb710f44a14c3f6e3ab7159b885a3c14c213ef6d486adc628ee0ab705308badc8fa9b3718a2982d4d266193718feb82bdc3b3e157f39b287a3c37d61feb0b79877cc15e61c1b0e35adcc3eae3170909f28514c10b20a25633882bb43dda09ed0a0b87f5c15ee1d9f0a3f8594ce6ca1beb0bf58206c2de609f30df982bcc16d616eb044d85c2c3cba1fff3859a41c4107eb8510a6a936542fea5961059e8790b8ce317bf5758856fd34e1ba718b7982bcd70a19a7189f7820042e12ac7104f084f8524e2d0710ef3649c63fda14d50ffa875ac16d616f304f985e6c2fd629893b306b1c710a288716838a46c550e21fdf4a38c79743ffe14d56a58825d42eba14dd05018746ce1e6171ad438c200563621e5cc438c21ac40e63a10d838d3274802dd071b051a41c62802095d0e29878b480f65cf332fcbcec4178e17c704708556c16b638d10eec85d1c3e4e1487051386fa42f8209c10ff4828f48c2e16fd20868ef5c2e666cd4f9d8c50043e121e2d203d973ccd28665f939519f674a38a0bc70be38acbc3882155b05ad8e3443bb20aa10ba387c9c27b61c3b05038521c144e69893cca9f0348c2e1d712e4e99d03e36331d72e806c6c62caa1e550e3a646c6133e14f75c28686c628a61fff0f65878ac3e3621af0442828cc2c85aeb1840085c243bca09310a98874c416621e89051bb8cc43dae1e2d36cd901eccbf272a315978e3443bb20bc70fcb824642ed2155b0ba398414e3465805052b8515c3cae0aa50a62825943e0a3c3304226d2c710a2b850ea58f5345eaa194b18b8484f9428a697310e7682bb42dda1417050b87f5c286e0af70ff78767c28fe157f056f879b42c5a085d0df587fac2de61df305798706c38d6b7310f4782895c261b731b152b6144b7e59731e398b9cc62c5a1cded398c72843d99c73189f28514dba620b530f8b8525c3e6e1d1f05bf8777c3cda16257098a4cc7f262178ef198c7fb429aa573504d68a6245dc20aeaee98c5c2427cad9310f1885a243d120ba70eab820dc15ae16250f36b84c50a630b977c98cfabd72630a613b9a764c6b752e930cc98f6145b521e931fe2882165e262e9c150987c4c63dc21da70fb38705dc26351335728684c7aaa28ed15d18ad8c59c62e6310b7b85fbc173eaa30e718c219c11ce16e755186d8c62b2e0b570a6baa8c3cc63fa3128998789429deaa30fd18c71dca265ba318a8b878dc383e0a7f28996a8c628021f090ef284f9412ba88516ee885cc43e6215490ea4826043b021f890b6b95c9da9a2f55104eb878b4d372669d3ece997e4b9e67879323c9353412120bc70be38ec4410a61f930b2b87254132a155b05ad85dec2c0e16870b1387c9c140e0947350b96d0412ae14c57de8a6e44102a0a152e99850c42822616b04de82cd3f7a31de504ae8714c2bf21ef9042b8715d87a216b90f6c85bf42af20bb53d068544b87a31f593cca98ccc3e723bd6eee8c50043e12095d7f68ac74437c2081105a487a042bced4d17aa884f9c3c5a69b932fc973cc446e17c70429826f416b60a07059a6c74723a216ef289964747a9a2f5512899827bd9da22b2eff68c585c2dbe2b2f6a68bd544287eced18f169b66b1da31f090e29b45456aa2a9514c68857b437da161705cf829fc2dbe88510ef2b5345eaa2143f0f16b1d45b9a23a115e68857e43df21f4f1d00870bb79a3704b39dd773463bca0815050a824543a2a5d3329399eeec2861d4d1840087794f34a5d272c93b7a45c7221d1565c88a62331a3c8d10a8b8707d5ca1c8d1c4288267c102e1f090ef28714d5ca217250f92852942dde8b517aa8827bc3c5ac7515ba89596cba0e699adba8c77942bf21ef90b278e8042b9dc7518a3d829ec2cf6155b0fad8536c2e8e1fc7059399d5316a379a52e939649dbd2209ef0ef2b8e442ae61d73040a82854122a1d152c3c850c42c9e14113b3d7d547ad221de4daa8f15443e11d5518f8485685a2a2f95162a8c55243a92f650fca8ea54512a215170e0f829fd5ca1a951847385fbd62a18951c4288267d82a1b1518f12ab943a2a308670acb871dc2deeae50e0a8ef945bca2b8510b776f94770a216deef28fd94570a215e75728d5c9c71a2da510eec7d946658a57270f1d82cec71a21dd90aad82b6c2e8e172741287694628024f2741288249c2e4e155b056d8256c2e760b3b143082c25e5221d08c128d9a8c12b9fc51d828ba70598a2f4510f8782984113dcc5184f38298438cdf451ca2882bbc14c20b0eca28e614588a20a610ac77114710a2b851053082adb70a36db3040076146e0860800cc28c523c2aee1edf1125a21462be676153ff96c1477f221e6d0b7785b5c2dbe1edf05778279db221bf918a298267d1f221f530f0b9062c3dbd8f918ff384fbd0f221cdeebc8c7fb47b9216110b2e964b4982d8791edc882adc5d6e7734edc8f6a442d1d9b919d089ffcce0965dbae5c8c20c438b61c510ff982a0417164c94f1c8c20042e121e5d3ff99102cfc4e1beb0bf587fac2de609f30ef987a2c3cd61f6b0a7585bac2dea25c968c887ed43e6a08b504ee82a04127a5f550ed685f443d624284e8c8c20043cba1c75128487b543f7a0a810e288e903bd231de50a6a8aadc12ea1d153b309509ca22e1beaeb48d91cdd52215730eb982054142a09150e8a9e2cbb5231de50efc9530bd5236e1526136aa4668e24ca6e548c7794122ac980f948c2a8443a1b2918a00851ec120e5cd90eec8576415ea1cf50e6385f043d4236f0f648c77642bb2cc918bf49fbcb192314010e7a82bd4e872569cca48c7c2427ca0b490533823b4100a0ae12c1c762469d2a669b36997a2479122) (ReplayFast.packedGroup 6 0x86a8c0d4efaa46a528aa8df54c256c39b625110aad82b6d2d820bc704938731c6bd1d6a9840b85f5c125a6d0ed354c20e56121c6a9ebc8850c30d53b09105a77eaa62b42c2a8dd54c51ec41e64af2cd54c4f94100ae130d554c20042c8290a8c554c23b4d3b279f930a092764709e2fa10e9170aa627ca08ed0b1285f5c27caf4a90fca86fbc102e092d20bd7d2a637deb8a8da54c4f942f2e08054254792a629ce170f0476b42a3095317970476ad5437153092d2c1c762a627ca17d7040b86fbc2d1e0b4f04968201560e1d0a98496b82a321531e410ffa782a612bac7512e5cb5ca43bb21527059389ccc16b614db0edd82c1d19221dbd057a75ca7652220f3359c79ca610ce16e7050b8545c292e90910f3376ca63d6e27b715269658356530a2d05bb72ca6e38a2518c594c556c16b60bc704538e37b2653092d4a4878ca62e121fd111cb859455d822ea6de94fa6250452166d409482f5c2fae13e50b1286fbc3f7e09bf78948205d1252178f0e3382c3c2b1e148f0547a1e242b429a60c494c5a0dc261f1298bdf8737c14c213ef0ff3856fc2c5a7b76c094c4f9415f21ff9040282f5c2f7e1ebf4d148227c2dde13df0b6b8579c2dbe14df0abb87b7c15de09e766c48523b345313ef0ff385a3c14c2d22904cf853dd8451d2298f2e8737415ba162d36fd708a721220b4ec114c4f953f1289c90ad0a90a43f2a1d95040287e3c131e170f053385e5d73120a8ed214c4f9438a6a8290ee982afc3f1e16830512add23505313e56014878c43aae08370aeb82e5c2d060a252559700a627cafbc96ee4873b4382e16f70bf782e7c14fe0b7f0b6f8263c2d060a255c2895f9c287e1e2d22cd7ef2627ca1e250fb3871dc29de1fef0e0f8747c3bde16ef0b8785a0c144a1f6d3511ae144afce1e2d04f7777278b92168321198b5d472ea0a67046387d6c3e765ba90fb68a1845c61c5c9add4b67242f2e4ab305477672753924ab30bf3b27235393df890eeb72726e8e61d3ec4e4c4f95fd9216e70a6b853bc173e155f0b4faab243e1dfec98e6f82f5c27ca96c90e518525c3e6e1d1f05bf872fd5592178ecb64c4f943fcef2c90f128239c16ae17ef0a8f857bc161eaac98b4182894100a7472f964c714c2da2162d274596ea4137edf49054787ddc3e7e0b3f0eeb85f9c3bde0abf16bab84c520e217df323996585c0921d4f0fe7be7c410462b2f05048256c3ab6175b206b8879c2ab60b5b0fad8734cf80217fb0fbd87cec294e204eefa4c5a3c2d06b74965a48285c286e1fef3a396dd2612ba1c530ad18768c17a61c97045b82e4c3eda092714e28556c12b62b2ee5a4fcd24102e9648f9a4c50043e1217310f98852c42a9215970f1b826043f121f6d2b93960651a921e2d04eb635262bea64732cb0b812410ae1c5764a485d1c6f42155b0ea18701c3f0e1e470e9a8acc3929313e51c588e51412121c9504ae8208c65860b23051e85d0c2d321ed9045c98cccc42e1f7b0aad82d6c380e1d351245659278c9286490e0f9d1cb8c931c773e3561927e092d4493a3987c2438a617250f9285294289209ef159782384c8e6596170248256c3ab6164f0ae78556c16b61ddb0ebd87dec17220ab90fac98ccba89388493a398593c3eda2b2f0fa18256c39b6155b056d82f1c124e1cc712b06212760921de4f824c7db54091b0498afca0124a4e6704af024f01243bc9a0498df78d1b380931ef926a1601263bca15f929399949bbf131f6d5aa867e2610b215bf09f7a9e242f4e1e970abb877942c5a1df95ef869e27ce62fb890e6f61e27f312346cfdc4c77943bf20a6179c48739c3eae1d9f04af9c71be713170949c485a24ee699389d1c487c5ce9a9a3898ff3a762387131de522219b8543a2a4b4527136762614c2da90f6c4c58b42dadad898b168579b9b1313e5057c876543ff2140504a7ac2442b421f6d3811be62668e24232dcc4c7db46a9a2e3121197a62612ba1c530456b8a24394615a30ed18225c2e6e140f0a8f8557c3afe0aff09ef879b56c1213e56d4887e3c2d060a25040282e4c2c5a1d27442887d6c3f8ed4b1049f878b4294608a30fa18208c159e092f1f99949cdb121e2898b848779427ca14537204857f42d061e03211985d1c118e155b0fad82f1c3e76f3090ec4878942ece08e70aab82d5c28ee1f6f0bf78207c123e1c8905448794c2aa60aef0587879b414c21df90b1693a2c2c4a28614b8485354e68a0975048a871ac65c27660cb84c77943dde9b090b6287314165e17af0f16acc8336137d65272a958d4dfe63bdf25627cc262f7e0bd7040085c25aa1217010f80827842bc213e10ac48785c140209e70e33879b43bca1df96bf8754262b7e1de56b0482be43a2a21b70ef2a64243bf23208cc84c77943cda26f10ef2877e58211f1098e0d8586c2de61df30df58562cf2a9c1098ef282add6c12162d2e538eecc391e1ef90fa1878b46a7e150edb04c58b56961d609f50487c3c3d1e0ab70a47879b42c5a88514438a682770a26ff2f504fa70564120af70ecfb502415bdb2098e6f820043cbab4096a04871a414d20a610aac8752c2e9616f30ef985e6c5312162d373d6d02614c271c6ea04c298506819409841694f93c81313e576f882be43ff208050dfc8737c2e121e6d09f7b40242d120b970b16ae4c3a013c0090f8b85e3c2c5addf0e004c20042e1287f10b8087c0413c215e109f0856243c2e0a010e33b5fc62c5a0a610fe8a49c494167722c3f8f6fc428fe162d49b876fc63cbab3f10e6e82b742b1e162d0530933eb67e3162d71f874fc63bca16c525c678fc710a288715ef8a77c47da2a870def8c2addbbe30a6123ea677c770a2408af6f8e52c42cda09bf43788737bebe31ed1049c6d7c62e761f3b0aad87d6c28f6175b04638df23f3e33a010a3d829ec2ab61f5b0b9d85dec2e8e1f27040387f1d43e228614778687c63e1213e50e2987c5428ca1c650fa4850cc3f861cd13fd963bc627ca1c533bd987153ade3147b053d8556c3eb617471c9461bc62c5abaf0fd78c2a9480e5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b0b45b61442cba2fbf04ba879d4143a0ad5054082ec43a4244d50eac8705413f241a4f26ce5da43faefe5939b261367e1b298d8fc6cc29dc3dee1c0f71b4663663ffe15ff0a9b8587c3cfefb68f86cf31a42e3ea788e86cc7ffd4ab2bf5957acb036614ee161f663485c7b7eb314010fff85e05d9d21716d7acc7ffd19d21fff4bac8797d98d21f5ecbaccd39c27caa4e9572cb31a59cb2fce94d2c852dc109e1cb7047f87c7ccee664730e12ae144b94ee0491de4854bc2d9e2a9f1d00ad7c428f60a7b14308556c3eb6177b0f938201c3f8e371ed2acc744c17aec958c2acc4f958b32d1990a2a87254132a26ef224e725662f7eb15909f7bd96362b373652cb9ae9c437d5e159b321b49a428f63f736b787f96637d616f305798706db0a2279ed72cf31a43efdce59e63486ffb1cb3cc690f7f7d9663bca0b73592c7596639ee1fff05df8dac589d1c6598f3699ecc2d7e63b3224e7696798d208fecd2cc4f9598d208050427729663ffe1cf7627482efb64b31d13482c873dc2faea7e90acf826fc37de168f040bb416427c9ec59d3f48299b58b314a71c309c79b18b3140104ad87b1c3882159904fe7916627caa789682c8763b08b308c576cc7e16628a6158b05c5877cc3fe6b0e92aa1b95a438b63cded82cc731c5901d0598e12bb66320b3166d0ab6875b412da0a2d0edf877942b521cf70acf826fc27cafb990e1286fbc102e17d766cc79e6612ba1dd90aec85fa463cdfb998beb8205c37decb98cdccc4f94104a1e71058472e663bca13e576cc82314104add99697485a3c155e16f91b25a57a53bd1dd998edca8ba42d1ded9984f8876fd9b331de55b8c827143d8a0ac5764c870b42adab7e8e2ccc79c57332449d68cc6e6663e1213e50e2985d1c118eb3190aad87d6c2dc628dee8ccc50043e1213e50ace88d7de03232750a3d871ec14f6167b0aad82d6c3eb614db04ad85cec11f61f27057d8201c2c8e71e714309465c29da1e710b0482bc42de21f490e2087e9437d26be6f14cc5db55521a2998a00857643bb29c990f4c86fa450019c99f64882573d9331fff484c82efc3f7e38c90b478737c3d060aaf0b37b126646bef0190a3d829ec2ab61f5b04ad87c9c3f8e71e711787c2663ffe15df057082e3b213334570e6f782662cdaf7190fdf949051e3234e70b4787a0c9e4e0aaf2653892931e3338c91a737dc6668ae5240db8cc7ffde632166d0ab6825b4494a0bbf0fdf8737d963215a10570a77a42d1dcb199a388af95c9d1f319c40ca5463663314010f8485d1c118e1cc70aad87d6c15b61e3b0e7d87cec39b61609057885bc43e921c410df488f7b2a331fff0fdf82efc39be0a2d53f48779427ca168f040282b843d0615a92bf3991cc7cde25df3f0d820043cba14530fff87fb575d2165d0df585fac3fd616f304f9877cc3d161e6b0fb5853ac2f361e5b0fc582dac2dd6089b0b8d897250fd2422761d48580c10fa147d0fde8724c14c61fa305578534d28321ef504969390d555271e70540b62a42a222396ca0cc7794aee6149d0df282d343da2e328dc0cc5db457ca63b33c549bd1cfd31c8198e16a406310331c2d5bf47c06612ba38d1664887763203380191df09389c7cde6e9cc00cc79743d16158b0b79877cc10d615f30b0d8b7bcdd3a7772dbf4c77942b5257e75c288ac7b4fd31de50ad4bfda30fd31e5d0ff6aeba4844e09dd043e87ef439261fa30ef287ffc3fca15f920e097dcc3c86259f0f7a9fa937bd313df057087e3b3bd31de50efc877942b520a2d217393b9c120a63d6caf4c892c15e61ef30af985bcc13e61df30a8585e2c15561dab0eb586fac3e361c8b0e2587f2c1656149b0ac582b2c10b61de50a298241532d23d5705b2829442e2ad3f10f5284f6429a61e7936d382a74158684e8dd74c7fb4d84ddae9aef39c82b35d31de545748743c3d8a084ec574c7794138a16c505d774ba62b6e152f0a87a8ba63bca1df91953afda3f9d3cc6904ff6f3a638e216713a21673a6afce224af674f31a42d2dace9ca0498dd399d3156d4ec4633a7bed21ff6fa74c5db468e22c811fd3653a64496527af274cb2046931a4e9e63485ffb89d3cc69043f613a610027a430e948248429e198e9c474b43a58cd2092d0ebb623a63bca0b736fb46c3a62c36d568e874c77943f1adf690e8982714f086ff698516afda6afceed68efb4ee5a43c1d9f698ef282054142ab269373363da63ffe8d690aef6dda63cbaf5690a2965da7b6d2c76961b4beda38ed31fff41b48577bf6d3e36975b4ad1a3b6d31fff65b4854dbd6d31fff42b482c5b96d3836971b4b0da598d285690a5bad1a3c6d31fa704cbad1a386d30a61158f60da63aee09e7056b99dcd1ad2ed698ef2877e444967306c6b4f31a437bdf5698ff185f8ccfcdd5698acd99d141525e5698f2e8586cb98e5542c2b4f31a4152df969baf382a4b72d31d134534765a7b0a253e4ccb4c5c243bca1453112587e843de615f304f9877cc27d6158b04b58216c17121ef50b529fa94122233f31de98290ca5822feadb34c7e7437d67c550b7982bcdb0a1c669cec4877943c2a3be155348562ce582d850d534c77942a2a55acc534c73dc6d62cc68d934cef4db0a1d26989f285fe584d1e26989f284fe4e345c26993e48576304d394690ef27f1a63bca67730b2ea33042e2a09a51bcc731a627ca1cf30acfb91a368d367736c28b0e2328d309f95354791a63b7ebd290bda82a0c137ed868dc34cbf2428f5d8698fdf82f5c3fce1ebf09f7853dc3bca13e50f2ebeaa52f521cdd0a8b878dc383e16250476a6aa42b1e1df90496bcea4da1e1c3f05169b7eb2f5313e569d496ea5d7529ba90b8782b84100ae4a8cdd4e4ca59751eba98bcb82b856951cba98476a6aa42d1df3a98476b7b050351d3a98ef2821643bf21bef4ed470ea6145a531734e3991cc5312c6a8ced4c4f95ad521f950eca87fe411dae7290496877943cba145360d482a8c13461f370eae82374399e7e2540d4856bc58961e3f0b62828b42a227d571755706a6133e) (ReplayFast.packedGroup 6 0x95b0bad8736c2ab61f5b056d82f1c294e1cc71f008da33eb0b099f52c28545c3c6e0aff68426961628021f090ef284f9438a6a6850df085f843fc208110ba48219c392e0ae10af3878b4a04e16150afc87be5850a1e670ab385f9c3e8667ad111b9f66c9d361e35048e87b948ad1a685fd428565c281ed084fd42c2b843bca17d7684284f7c565e095b0aad9409c178e15f90f7c82b3c9cf6092ee142ff7e5e2126e9cfe42c745c126e2b2f04ad8556c178e1e2d12af632163bca13e50f418736413be156d640c828fc565e1e2d04ad8556ca04e1d7b05e3857e43e4614cf0aca8a98ba10b1bef5d82642172bb209eef042c28f43c321cfd0fa185c8bfe0b14010ef287b14158a172f0fd788d7db5d2147b0e3d8556c16b609fb057da7ce43d3216f10aa26ec16137e8a04ed82c77942bf2eb05dc289409b560b140104ae8256c39b65a610aad82b6c3e8615430add851ec120e0bc70e63828f411461cfd0a7e82764ad3a08f4da82c221c290e155b05ad85a1c2e8e1c7b0a838b923720b095d0aa1876f41319e9058ee185b33520b14010add8221c131a158d0fa18550c13821e18d082c5004e4161be93a1c87d1c38820b5b0e50b42435c0bb8512df9738163bca095d0f6282b143d5e096f514c88d7c38f60a3d05ad8550c286a485ccd02e5764287dea058e9689464106a7506c502c267dc409f2058a298724c3d5a09b31da0788162f7ecc056b2c708163e4e14a70aad87d6c28f6175b0463b89a3580b08c563dc7301629ee15bf4aeca5013680b27096a02c8a3db301940589f287095d00a1fdee202c77943d8a0ac50e57829bce3cee890f402e2fe43a5a1e830570bc0164eaeb005a7219186c7c0271e70f938529c2ab61f5b0add851ec118e1dd90aec8df2480358ff98ef28514c2e2a14450f528a19bcff30af30af985fcc2de61df30ff986fac3d36085b048d9ba7529f18bf989f2827c4384acf79427ca37e43bca1ef90afcab7e3fbf33a113ff9ae14590f2203f2df96b7e6169e58a30417637e63bca1e5d0a29b7de55df21edd055185a8c3d46ce590eef8744cb8d615a10430ae14415e616f30f8582bac3d363e7f044987b14158a08750ad782dbcd142b5d90e5f6bbe629ee8ef8e77cf166429d98ef9e2748744c3bca159d0e6f971ac2b42b8510579857cc2fe616f30ef987fcc37d61e9b042d8246cdd3a94f90f6282b15a9f2449d0ba38231c2ab61f5b052387cec50c20aaf3bb7853b58b32166eea7cf93e4155d94f9fcb485a4bc9f31e2d32fc9f06cca0984f98ef282dcc102a0a15048a874554872cc690dffa3da477a65d335c289c7ec3e86b8510a18850443c5a401cefbcc59b4a482cc69632ca3da39ef313e504b9873cc7c021f270a538556c3eb6147b0bad8231c565e449d3082b49a5c4d215d90eec824642ed2580516998fccd06f2166d33d960de63bcae17904a7852bc38de1bdf05e782a94298a09650b8a96e2cba664b85055585aac2b5616f304f987fcc29161e8b0e9585e6c111609cb04f58506cd2aa75b2f0bcc77948796ce79521c82ebc2ede16cf0a97ae144298afaf0e73cc20043bca1e5d423cb89e42cd21e690bae82edc3f6e15b70f5b82594154a171550d885aac2de609f30be58272debe21c78f13cee14415e61ef30af985fcd10a216f304f9877cc3fe60aab0f7586fac3d3613eb0ac58216c12366e9d6c3c611e63bca1ec50562874bbb0f3fc69054985a4d6ed21c4ee43cc21ac37d61e9b04ba85974155a1692f03cc4f9438a6095b0bad8556c3eb60bc70a5382c8c3f860bc30a199680438ca4100ebdcc7a6c70367f3af3dcf2ca4a38a3528e3dcc7795777215c5652c6eee63ffeb2b951dc851a43f4e0997053b825dc3dee1ff70e07ba6e5bed1a3b98fffb56e553721e250fb38755c38ee14ef0ff78787c3a3ee9b95adcf31a43e3dd5b98fff87b84174e0867047385b9c142e17170a4bbb3a5d3731d13482c6a6e63bcad6590e89827143d8a156d04b6b74e54d72beb90e7685e7d3571beb9fb5ca6ae4382e08370b7b85fbc16fef658fb5cc2b9c11ae1e7704778757decb1a6b98f188769c2b2e0b570a1b87cddecb19ab9f04c8245c2c6e1df70a0f871fd5e71b2b9840085c243ffeccb90440852043d12098904cb854dc166e95d9565cf31a4296dccb98ef284f943ffedf390e768505c142e1437057b87bdc3fde1d9f0bcf871fc3cfe1d7f572c8744c138a1ec5056287a3c2d5e1e6f0402a88e415be1c2d64ac77ce6145acf38cf9cc710437d26c38d79cc5bfd08b1cf39c11cb5ce5acb1f7399125b0ea36e731fff606c75ce63bca09c50f6282b1429ee13e50fffa98e53272dd394aec8728c292e1f370e078747c3abe0b7f0b7f857fc2f1e1ddf0e5fae4e42b5ddd3989f287ffc14aa16e70a6b825dc29de0b9f0a2f8597c2abe089f0f8787cbc2d3eb939840282b85abb19939840085c243cba1fed0b2e85fac3fd609f30ef98222c16d616eb471ca57642caa09550aaa824043fea5ee104d6638e63cba1453055185a8c3aba08dd1094698e627ca1fff0f128239c16ae0a77047785fbc283e161f0a8f82c3c165e17af05778201544730ae10f41b126304731de50bdab3765187209c55c1c851dc3edea5d8c61cc7ffd4872a5d904bb8597dc873cc690baf690e63ffe14690bfbb31a42c1db8398ef284f943ffe1d130f6282b14563e15a159ecadf654bb2146904338565c38ee1e770b7b877dc2fee140f055b87ddc176ef3d90fdb6df6627ca1fff052a85b9c29ae09770a7782e7c28be165f0aaf85a7c3e1e086f0f97bcf66100a8558d9ecc20043cba76610a6a87fac3be61c6b0a7ba97643caa15550a3a87c4ca9a9cdd98f2e85b743dbaa5d8daece1565abb31e83714c6576617ae1fe77b2c697662f6a1fe70b848779428a6d0d97c6ca1364138a140360ec824942a4a091f0530877943bf27ec4e0ecc20043bca1e5d0a29b936415461ea304d18754c166e1d5d046e8f9fca9aa50a10f4d8266c2b361d9b05cd85bcc13e61df30df987fcc15e6088b0f25824ac3fd6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4050a0087c2427ca095d5af286f84102217e7041a85db42eeac1a50f5a918ec147a1f730a798550c766df5e58a16b19936bcbc1a50bebb97932bcbece51125797966a527657370b7179628f63f735d547e797454a2c810f8185d1c298e1cc70aad8536c15b61e3b048387e1c384e17870e6db6b0508c9fee5ef72a9fa43fbddee5fb728e63c425e1e835b72828b42fbdf6e5c502a05936dcb13e50e12ae0632dcb1c2d52ec79b9798d21cb6d372d40d4e66a36e14a7c7eb9612ba1c3d527476b96105a9aa56cb47ab9637ba1fdd7bd272b964da2095cc572c58b5b049f2e58516850b525c9d2e5f672a4d9325cba2e50b4778b96ab8208f4d172c7794138aece57e72c2d3d26ca082eee72c753d26ca1fcef672c5c243bca1e5d0a2982bcc3de615f30bf997b1c2de609f30ef987fcc15561beb0e4d87a6c27d6085b048d99d14dc061693054982774f7ce1be3395a8758bfecb1de50f2e85c3c2c9e15cf04e2828b4285a93650579857cc2fe616f30ef987fcc3e16178b0f4d8216c123667453b539b80c2d260a930e3087e84fc05936591259da9cd8ba593d33a284ff4a1421df30f0582c2c2b1615cb04159269beacbe56562b2ad6e58cca170ef2b2f69658cca098ee2b2e059598d29a590e5b85ffc2d9e9d89413486f7d39d2224b0a9fa214578ca16bf4574879c594c98165e332bf9963f1efa64df32c205d4cc9de65e0d2a60953931ee658ef2b6c15d60a1e670b0a87be52f4a1567168b912734ccb1dbf7d32719963bca09c566527e9963bcab26504e285f5c27ca28c97932729962edaaac13b207c997760a168ed932c5f5d84c9d26589f2820143d0697a4d132f614559d1c26589f2b1194100aaca4de32c2bcc3de615f3442885bcc13e61df3055587bac37d613eb0ac58216df8d1c465dd82ab29308cb08350bb687dd537326fc6cc32c500412ba1fe74bd2851a412d215690eb482da428ce09970ecb859dc12ee1ef704fb86f743fbad7a57bd2878b56f49f7a5cc7485adb6f4b982504ec75e972bb21776cbd2c500412bae1a5052a8755416aa17550f738235c39ae1e770e7785e7c3f3e93a54aec82a7b274b1e2d7ed2823d4120e88250e837f696293ee7f976d2b3294111deda589f2870943bcab8516142b6c14a04e1e9f0f2787be5304a1f430ee787764c68237370e5c82f1c2ab6173b0f938a1847c022837317978696102e17d75752706962e8e08c70aad87d6c178e14a71f00997e35d4be6a50eab871dc29de1fef6652a5a97a10a170ef352ff29439da08370b7b82e7d760acca504c766a9615e615f30bf985bcc3be61ff30df587a6d714992a5d2ec820fbc54b1429142068a963a5a27572f3d60a9629ee95d8fe52fa2943d7e099f0a7b82f5d594b168f6652c77943bf2d7b976b482bcc2be617f30b79877cc3fe61beb5c52c216c123667454a7c7a2963d7e90a4d452c79d412ea0a930b49825f4117a7e20c852c2f5d1409e0a58fab8767d7609c0a58b848779427ca14530e12be094124a15250e9285d9c28ee1f6f6912acc942bfa1e83224e82bbc118eba250fad857e43df214a705278273c7c0258a2d992c779427ca1c53431282cbdbc4a3e017292857e43df20a4f04e787d0c4ba6b5f105e1a80943f865a0178d8794963bca1e5d0fff85c5498820aab0b5587aac14c616f304f9877cc3836092b0b8d8566c110a1c930b49874f410fa6e9d0b01778963bca1f2761028556c139e147b0f7c877642e2a4c410bb485aac14c626f6c312f93e5f44bac591f006e89698821de50b8a82aac3d5616f30ef982bcc38d69a08e912c77943d8a0ac5059785ebd044b159d0f169f675704a1e83224e85d1c118e1cc70aad87d6c15b60a470f9d8736c50c2cef928cb7e0963fced084dc12e60954531d8258ad0b0093304b147b1fb9901eb504b147b053da20962ab61f5b0f9387f1c7c021e2d382e680963e86e078e012c4f9428a61fff4be28728c3aa60b530f8b8525c3e6e16ff0aff82015a10997c58fffb4d142bfa0ad9046cafd15218af3c5047382d5c283e161f0a8fae313e78b099f1a7387a0dfb8a99c50fb385d5c163e84c4fee2c50043e121de50f7085f843fc20867050b8545c3a2e1c970af3912743e8e0b5b281387dec3df242c10ab366717138a1da7048b8225d718989c58f8487795ad8a1d490acb850dc3c6e0937045b85b5c893a1e2d2813857e43df208570e2bbdb163e8608231cdf75b163bca13e50e29a13143ba6140f0ebf82bfc27be1e2d0ab082384565e095b0ead85d6ca04e155b05ad87d6c2c2a15f90f7c852ec178e1f7b0f9dbf7e4159e092f143082afc3e8608230f9182a542b2ae784c262e631438feb8c5a24e9f6cc398d98c584ae8714da10a09830bc187e0c10861df74642643162cda156d04b6bc264692e1e831f2b6fd17188af14565a2bdd142ada82450f41bc263ee8b099f5da2856fd528adb454f228565c13aec9590b6b6ed163d06c144eda2c20042e1217010ac4a8513968b1fff0b0f87a0d048a8a44e9a2c4f943ffea4454622bc515da8a0b570b0f8547c100a9e44f6a2f55142b2e14d70a1b878dd2bb209d6eaa2c4f94384a0ae1412298dcca6e6099f6d22820153c8a0aff54a2c503c3afe95d9049f7c5163c4a1c770a7787fbc383e9084d0a2e57643bcdc1458fff85fdc3cfe14ff4aec858fb3c8b13e50e298709415c2824545228267cc6e653736d22a8914130617d30efbb9164147dda458fff85fdc12fe14ff76cc858fb148b17670a3b87dbc103e1eef52ac82bbb448b637329b9aec13048b156d044f82b7c13ce0aef0f6f855ddecb208dec622c219c11ce16e7050b8545d2bb213e6d222c4f942bea1bef5fc2855b412daf0990402af7a5608ad04505708579b608b0ae10b6b7411612ba1c53402285e0c928209dec022c26fd680a5240dfc2c4f943ffe97850f708769c382e0917058b8225c100aa384cbc2fee1469cde7858e7c873448ae6bce93d807ee1627ca08057e42ace15eb0a1ced050b850dc3afea384d9c2c239c16ae17ef0a8fa8e16565e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154f0be7b19d4391de6758afabe9d34cebf2e57ab2719d7ebca5ec749b27e9d62d1e5ec70fc6bf39334eb5e7b0bb68e9a354eb14f7453a729d62bfaf274c53ac267d64e9f2758b16a619364eb159f693ac7c243bca1c5353da82314138a1ec5056285a3db0ea15ed0ef686fb42c2e1c370f57825bda10a63c30f4182b859c0aa2995c34a3453b0eb14010f84af995a0ea1be10bf082045976aad88e83affed42cae095776c487a0c15c2de64ffdafded59f6a8ae515978558448ae4e42e7dac58b53b6a14aefbdae0ed43d062709780265ed7076ac7e4f3dae2145d609a7b5e18a822b5bb6a09bf4ddab6ed62c5ac284cddac737d076a0817223c72ed612ba1e8360d2be855876a0a3d0aa1850d5b429c3b58ee19f9eb076b1cdb6a0282b6d60b1ddb5d6daa64533b6b82250e377b6d62c5a148ed6dac5ed58b6a15fd0f4185a3cbd8e1de50efc8892ccd4dc5b5840bbef54137e27576a02a84d413e2c1a534a185f5c1002140104aeb6b042d1e5ec77c2ca8cd4cbf20bc70be387f1c104e155b05ad87d6c29b61f270e5d8521c128e16c70a9d8501d7e6a0a3d0b1e8550c286a08f504da871041482e7d50540853343e9ab1350ef2859bc3bf2224b0b8c99a9c9fb613fd0e0d8286c2c361e1b285085bcc13e61df30df9879643e160aab0ed582bac3d360b2b042d873ac2ed20bd512e482ef4174668a10ed6bc8142a0a8ff8df9ac50042e121f090ef287ad411ea08d50e1a8710478421df91125858249fb61cb10e0d8786c2de61bf30575873ac4b921dad04d68298c283a0aaf715282e23466b140109f287dcc29e63e010f938229c2ab60b5b04438791c178e1e870ea38271dd26a1eb50ee199c0411ea1e0d0e1abd0d43881e93584ae828f4cb1a1435717285c8b626b4e7370e089acc3d22178cd09ac4f94172a1795044a85a54c6ce08250a0084f9412ba17d760d29b85ccbf20bc70be38556c16b61ebb0b438551c3d8e16270f93872ec290e09470b638289c3d4e0bc5040487025606a14350e1a855d4147a15e30e208770de86a1e0d6c1a7d0d628021f090e29856751a2a09cd0e50872a413fa087304ce760d63e12160d0486872cc10521f4904689b033606b14010f848257438a608f504da87ad438820913051e8550dcfaa14cd046687d342d525c170fa49ea742865e7d58a0087634be8209c105de7ef5628021f0909f2b69542e621f3104588752413021d810fc4829244eaec5e560d28709412ba15d90eeca5b55cf3217e9051e87bf439fabed505e385f1c3f8e155b05ad87d6c37b616870aa382bec144e153b0b6884f9438a6159d0568877342c12099d04ca8734c3dc60984df6ac4f942e4608a30aca8f8043e4e155b0e7d8709c56de0984cb6ac257536aad8d56e6a828f43dfa16990e7e823d4151a168d0b9182f1c2f8e155b05ad879ec3b760b7b04a387f643c325a0d04dc7735627ca095d0ace8550c3b7a13e96d0aae35416b617c70a51931b429e6155b0f2385c7371ab13db72aa7635627ca095d0e29854343a1a160d334e989b411ea08cd0a6687bf4fb3a17230e18828f4178e17c709f48556c16b61fbb04fd8589c27b609472e968734c2c121e130e4a82d14727e1f98cdaac4f9562aad3550aad878ec6fa214550b0474d5612ba1e7b0f938f804b90a7d9d0be382d6c27b61dbb05bd8521d4aaa0a3d0aa1876f427d2178d72aac5b443b21a55589f2825742bba1efd0b4c8786411ea1fd90fa182434137209950b046c55612baa6550aad86f6c2d0e1f271f00919842f8e0b5b0edd8521d720a0a3d0f0c87bf42d321cfd5a8a82b441399a65584ae856ec110e0bc75c82b8213b4ab1f090e29bc95437da2757688a84f93e4ab1f0904ae8714c2da2945504ad8756c39b6d405518a8556c16b60adb0af6877b428f608870f438731da62994558f8484f9438a6e7950af689d5d8bcac1a5542a87f14e109a85589f2bc154384ae158f82ac4f9412bacf950bca8f8042bb21dd90f93950142ab60a3d0add87bf5d72a08f4e7cac4f958f2a155b0f9388d24384a5e04f3cac4f94384ae394e3cac56ec178e3dff2330bae55162a67f0f5cac500412ba14350e1a828f438821e190acc82763c72b1f090e29b46549fd68d951be4b856428f61ded0aadad41519298d958a0087c2438a617470fa38231c2ab60b5b0fad851ec3d0e14a70aec877647c021de90ef687104136aa730e8cafbc55c52a174704638556c3eb61ddb0add851ec120e0bc70a53857643bb25405798a850043e121c350e2087864e04eaa950a5182e347c021c490ec86aa563e121c535082877b4cb1a71e70e398228bc52b8c950aad856ec28f609070aec87765b5d254050f0c870d552098c958a0087c2412ba1c530b43b6254286a1c35051e87105a12a7026ec4ac7c2412ba1c5304c6856342a860a3d704ab42578bca1ded468a782562802095d0aec8776595ca1efd0b7e8270518b1ef1584ae8221c290e1c870aad82d6c3eb617470e3d8541c2f8e0bbb0aec87765b5d254050f0c828f4386a8b15de8a823d3e62b08f53a1caa413a62b1dd95c82a34541479a315c18a84f93862b09bf7c8a60c562f2a1fc555826f45627ca095d0f7e853f471a217950451634563d6ae904fa8ae7624131db51589f285a44e54e7e550a438515416b65480fc8ae6855c22ae9154c8af9cc57cc9e9158b4784f943d062757488a85f5da22b1c255802644562faeb404f08ac50043e121be10bf08204414ce17e75f32ab624106a1e836d0a8550c1686095d60d299904147a1eb504e6be8562d0e8b290f4376856cd3a1d8ccd0ac50043e121de5042caef942bfa94150df0820442fce9d890af38b204106a17470aad8221c3b1a1f430f33827e5ebca95e53b5375057d9caa264ca0ac50043e121de54ec4877e5ebcaece511258737c59021f0304819179c2e8e08c70e638556c3eb60adb0f1d856ec3af616a70abd8529c39b676a7363ea1f942edac7e50b9887cc410ae6117196b71f966a52f9e4c3f2c753ded8a1fceddf2c9d5dd7ca9d890e6f7af962f6a) (ReplayFast.packedGroup 6 0xcb2d84008220429020b377c1674cb63bcad6590e8985b443bf224a57e96c737d7a5b13e56b2c8744d2a5a17cd6a96bb8b5245a1d954bda754b63bceabccca96c4f95acb2c12d0ef3aa0b43f2a08550eca87fe437f2922d0aa785f3d8c5a15a12c9e93a543be60b0b3699704b627ca1d2d7716a48b43b2a1fe764167b8b6f9ae6c776f60b9ee5ec5b13e56b2c8744c3b2a6e06f316c28b42a22862ce316cd1c47489862d8f2eb5964b2c2150b058585bcc3be61c1b0ba599d1466366ef105ac648b659024fb11a38688b62806162d0ef2ad335acb20b730efc82984f26a76235372630b627ca0805485285f35705ad6590e89858b52f6a0ad6fc16f60b5705bd7cd0f6b760b7acb21d1344167a0b62b7ea82d84cfb20b63d7ef02cc416c74b52f69f02d8bdfac0b7805a1d2d0df7b59643a2697b4e016c24b43bcab4cd6b2c82dcc6d62abcd4be6b5f3413de1c8f0570b7b93af9b95d96b2c65f363bcad65905b9a9fa43bcab4cd6b2c82dcc13de50e77f726af363bcad65905b9ba6e43fbdb3cd8f848779438a6b4cd0e76857b427da1bed04198705c2c2e08370e1b85bdc13ee17ef05cf87e7c14fe167f05bf85dfc15a6173f0ad484f95acb281cd04028263d359ad1cd667485b7ba39bd6590e8985db4106a1d2d7b6660737acb28acd0bb6bbb343a5a9a04f766f59643a269acd041abdb378d9a155b04ad85d1c6a522c81750271b37acb21d13044387e1c384e5906cd66c7795acb20b73592c850fb159b1de56b2c8744c16e616df0ab6bd455760a17cd0e16a77d4287ddccd8ef2ad335acb21d1305b9857d43a5ac314da66c22b5c99a096d6b2c793363bca1fff7a26825cc16e60815050a824543a2a0b155faca90e56deab739467487ffd529a80cd472c853fb019bbd4d1a73beb955972cc69572cb6965cdcace59721ca21443ebe7b712e998a6251dea179b4fb485bcd1ed28b4d09f287fe4449671fac5a6c2005fa9a1d2d1125b2604286215fd0bac9f614ee89fd4dfb9c854fb7a9b1fff0be6b95342bfe1dff0a9b874dc3c3e165f0f2f825fd1299e54dfd72ab2e598d2da597372b3965c872b5b90fafbc533529b1fff7e74873fb129b34e778a6f31a55cb27b711de98a6243f36145b04f986fcc3f9616cb7b268213c5732162d5a2686f7bec9b13e54fb486f7c5732864d0ffca07d42d9d864d89f28892d952282690afe8b2043e0609030b6785d642e8e08c76d609fa5c3e8617690aad87d6c2ede460d0ebd85fec2af60bc50e329accbe89b13ef4a266d13627cad44d8402b9bd3289b17090a2987ffd451a1ced057685bb43dda1417050b87f5c286e0af70f7b87fbc3b3e179f0a3f871fc3cfe157f0ebfaae35971a1de509f2856a428ba1beb0bf587fac2de609f30ef982bcc383616eb0ba58566d251af38d0fe285abb571bfd8d44c672e363bca15a9572c7ce363bca1e5d0f628298c39261ead0b49854f566e9fd8d8ad08dac55cb2145d0e8986fac3fd616f30ef982bcc3836174b0acdbe635251a08594be27e63627ca17cd49468963c2c5a08057bda82b7b131b1de50ad4b4633631b162d5b34746375cb2145d0df587fac2de61df305798706c2e961c6b0acda9a342f9a928d0f16820fd254aac05693282b7b4d1bea8d041fab0152dca0adf12c7b49952519ea8d89f2a4a34100af7b5056f9ba742c5aae04c946c7a3c436e94e8d146c7795fdea08c50b0a8785469ce1fbf0ef284f9438a6908d04198705c2c2e08370e1b827dc3f3e0a7f0b3f82dfdb4b2ff0d0e8982714287e098f0402b42142f9aaa74c846ee5a5dbea15bf4046702362f9ad074c046c2f5d7e19ff0d8afaab0137e1b1f090ef284f9438a616d17e8685c943e4a08a50fb38539c2eae1c770a77873bc143e1d1f5adc827143d8a0ac568fa85c3c2e5e1faf0b778201415c21e83514c8867dfe09fd0d843f8779427ca1e5d04e287b14158ae90d0b6e87c5c292e1f370eaf85bfc2f1e0805710285f34145ad0750f1f7a436100213e5570687c043dc21da705738245c38ce08056f0685f34145ad0750ef377837b04adb450afab02935c1b13e504aea8834107a1d17049b877dc28be1d8f0ab7826bda3ea080504ef82b843d06092d12af82f1c3f8e155b0fad8256c14f63088d106c4f95301a17cd7a06820143e1e0ab74152b47d4391e1d2d0a477d037481a0a550b738535dc14a1f0ed206e0a943c5a8c45054f8723c13ae9404cc06c4f95401aeff504338565c3cee0ab70402a28153beaab28d006c4f9414aa16e70a6b87c3c100acb7545027bfd627cad1f545fa87e5410aa14950f4a820143ff21bf94d748223c2f2e0a670a47a99d42b424fb1537a9c31b17eb9df563dc872bdceea8d750e478237c13ae0ae10f41be894fd32c404cefac57d554e9edf58a008779427ca095d0a34825a42ad21fa704cb859dc12ee13f70dfb8703c3c1ec1f504e285adc100ad1f50ebb874b523e9d1f58b16b9ed323eb0ae10f41a60942db1c1f5e3dc85ddb03eb224b41347fbd63bca15a905eb87efc2f7e14f76b7ab29631deb9a5968428213b6deb1fa775b475bd63a2615bf7dba79bd6384af7b4d37ac257429c21d611a948256c3ab6175b046d8736c2ab60b5b0fad8536c15b61ddb0add873ec120e08870f2382f1c384e16a704dd8569c3e7614a70a7d8731db1ea2b6f0a118550d2d820a3d050c88644e6e1d8f58f848257438a61d2336e08770c28660a3d0a1a90f04163a1f490ec8b8484119a0acd0e6685dd43fe216a8d7bac7ffc29ce17570b3b873bc143e96a50f0f79dd628021f810e8bb49d427cdfb758ff3aadd376eb13e50e3382015b04ac0a4d5bac267de6e9cb758516aa9d4393df375feba8d39b66eb1e5d0df587fac2de61df30e0d8566cefcdfd75ef3aa0a95aaea1dbf0fef878b437deb274c6bac73bc153e1e2d553a755d62802095d04b4855a42cee09f70dfb85ddd12eac9750f41b6ed43aedc975d412941eb12eb140104ae825a42ad21d6905b48519c3b2e167704fb86fddd5c9de7589f282be4100a1ff90dfcb99d5ecb2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa1f058f877bd13da1e1504e285c3c100ad0850b168567d505a16eecff6f5fb4112e173767f6cdac5d2d98fed8f8482d24392ed7ed8a008779427cad6590e8982dcd13da08c50f0a82714158a1ec57f86bf7b42f021ee105d38745c14ce13e70402878b564e9fded84008779427cad6590e8982dcc2b3e1cf77cf682c043b4e09170e338779d76ea080560467e7b7699a159f74b6878c42c6e15d7461682e5b13db36b1040085c243ffeb4cd05ebb2bb43dc21da70fd387d9c382e0917058b8225c140214890df3aabb413ceed6d0ef387795acb21d1305b98567dd5da162d5dba7abb7445ad658d576c567d8759caed8fdf873dc69ce1c5359e6b0bb43fa61d1774b670bb7beda08594ec48779427cab4cd6b2c82dcc2b3eb8ed74b685d5c3bde16ef5816877e5994a1ff90dfcbfd9371db1f0909f28567c169215e76076857d5b99a0af90ffc86fe43cced7ad0ab3703b63bcad65905b9bb16427cddf6d8f8484f942b3ef36d4db6820154eda0b490af3b7335af9a13e6d3b6ed3342b3ee96d0bab877bd605a16eecdb6ed3342b3e148f053385c3db2d9f36dc9b68299c2e1ee96cc9b6c50043e1213e50402be5b437c217e10ff082d25ead9ed6d8ef2b596416e615f54b727d5b63bcad6590e8982dcc2b3e162d6c12b9fe5dcc9f96df4b6858b55ee9d96d8bcbb0eb4151de96d8e7baa5b62fae1fbf0edf8779427cad6590e8982dcc2b3eb26d7d36a79b43b2a08056856679b774da1de55a66b59643a260b730acf855b52dca1c8f5d82a2b942f9adee4fd36f8eb574dbd6597536a576411bdea6dda66b59642b3ea3ad4aec85f7b64db1de509f2ad335acb20b730acf857d570da17b551d6874b508da0a8f04e2877e588daf5e56e66bb3943ff21bf96e72711b62b3eebacc236c4f942b3ed44cdc36c779427cad65905b98567d575a0af90402850143ff21bf97fd68523ddb6a156d7f327feb63bcab4cd6b2c8567c138ac7ad0a6f8253c179e9bad6bd6c7795acb20b737af2b4b938f5b1de56b2c82dcc2adadae56a0a66eb62cdafd2cf5d6c59b5a659abad8e6f87795acb21d1305b9855b43c5a9df4f1d6f33a5acb1a3ad89f7b0eb63bca13e56b2c827c42edaaf2d057c87e5410aa1d950402850143ff21bf94916856fd935a0ab70ad482715de5a0b776d948568440cdc9ad8b848779428a6d65905b9a6ab415da16ed0a0b87f5c3b3e157f0ba787a3c285e15a904e2a1ab43a5a9a750ad0964f43be61feb7b16851730d5b083f731685684125af4e8cd56c20042e121de56b2cbe2b416021f0104f0857843e2e1c670ad482715d65a1de56b2c82dcc2bea9a750ad082f442a160b0b0b79877cc3836174b0acdaf4b4c165f8ad8bdf8267c17ae092d0ef2b59643a260b7348569d81da15bed990e47642b63bcad65904e287795acb21d1305b99d81d6e321fdef796c74b4ec0daf2d8f2eb5cb415ba1e17051bba0b3ae5b1ebf0400b59643a26cb2d559685c043e021f174416bacb7af9a1de6d596c53dd5059) (ReplayFast.packedGroup 4 0x839dda66b59642b3e949d0ab6aca743c6215d761d682b5beb3bb4cd6b2c8567d293a156d594e8260c2a2e1e3709fb8707c15fe1f3f51d687b7b933b081744cec6fbd699ad6590acfa52742adab29d574e8769c3f4e0917044b86f9d475a09e6d74eeca75ed3a1ef767f67da77653a17d7534e875fc6d62a96cd34ee1a746d62f29cc34eed335acb2159f4a4e855b5653a1c7f059fa8eb415bdf29df4b6aca763ffeb3cd04bf64a763ffeb4cd6b2c8567d293a156d0a348219c2b2e1c770b7b877dc2fee140f0fbbb0eb42aed949d8a7b8267c27def89ce24ec567d475a0aeefc4ecd39d679a15bf0a29ad3351a3a1ca30ea987c5c292e0b370f9b8703c3a3e16ff0e5faabb43bbe1de509f2ad335acb20b73598e8f9fc3d3616f30f458ef85dadabb1d040290e042f1dbb1d8ef2ad335acb20b7321c08567c2f1e162d68426cc763bca13e56b2c8744c16e6159f046287854138a0ac50f6285e3c16de8e1d0ad7634762e121de509f28514d699ad6590e8982dcc2b3ee41d057685bb4282e0a170feb850dc3dee1fef0e3f875fc167eaaed056fad874118a1e1504e282b143d8a1e8f0f3785abd1c3b08054572ad7636c3b1de509f2b596416e6ba1d057c82015631a1e8edd0ee2875c75a1de56b2c82dcc2a2ab18cc50ec77943d1e15a90ef287975acb21d1305b98567c28ba8ae50df587fad94ea16f30ef982bcc38d6159b0b16ae1455149e41dc7f68779427cab4cd6b2c8567d3fda1f670eab85d5c2cee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15eefc2ec7ffd253a0bbf7aceb417560ba0ba70b738525d9339b05dcfcea8173a0bb1d570a778747d9339a05de7ceb5e743f4e099704bb8703d5d399f9d8e5185cdc2abe899ce7cec245c2c6e145f0b7faba73af3bb4cd6b2c8567d293a156d594ea0e75973a899d0a6b85a7d875a089ee5ceed335acb2159f4a4e855b5653a1f370e5fb0eb43bbd) (ReplayFast.packedGroup 0 0xfffad335acb2949d0ab6aca75f0ba1e25047382d5c14ee141f0b0f8547d893a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 43 ||| neg 48 ||| neg 76 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 43 ||| neg 48 ||| neg 76 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 43 ||| neg 48 ||| neg 76 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b76 : f 76 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 86, 97, 153, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 43 ||| neg 48 ||| neg 76 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 153 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h86, h97, h153, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b43 b48 b76 b103 b107
