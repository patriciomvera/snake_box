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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 20342374506501))) (.fork (leaf 37935634358277) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 21442020368391) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 79791760605869319544422404) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43432789794823) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 122713866717087114120544390) (leaf 48929945346069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846101)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 125736550106432867944038544))))) (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528894275589) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127548389367904913555996806))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402121) (leaf 128104984289417))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317))) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64325255864341) (leaf 33538661720085))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 34638307680279)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))))) (.fork (.fork (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469)))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57730333745221)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 137826103698209809360273604))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 51132458639373))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087))) (.fork (leaf 61029271330891) (.fork (leaf 52232104501263) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131405532717199) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 53331750395921) (leaf 53331750363153))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473)))))) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589))))) (.fork (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134704738771093))) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699514015)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153))) (.fork (leaf 70925010313297) (.fork (leaf 70925010280529) (leaf 106389051217826615441096736)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15772475619))) (.fork (leaf 15772442819) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 64328208785445))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)))))) (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 141303419363561)) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554777) (.fork (leaf 136905775554745) (leaf 136905775325369)))) (.fork (.fork (leaf 136905641107641) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304358904001) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))))) (.fork (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4440461) (leaf 4424081))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11274616843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))))) (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13690953804))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))))) (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff953809b54d79445a595e70af9e8a2b072783a381dc607c203e221f18af223dea1ffe0fdb6be315f290e715ee2af6ecdaa6bca22d383b4553809b548f9b2bca22d2caf380bf3039a03a9c1df40f8607f983f3dab641f6a1cbe0f7e2bce15ec10e7c077a077d81e0abcd536a9af288b4e074f03b48af42d4e026d523e6caf288b4b2bce03f880fccd5b21f654daa6bca22d38af380eceaf350fff2a888fe7aa70136a9af288b4b05a7156e4763c3bbc1f3407beaf1f0f9b2ad907ba8c2a354440fd80a5f45c3a31fda9c04daa433095d6d185e06180645039b80e700756075781e041f1c07fa03210321c1fa4d71603ee21da1129405102b5d8763d0d848d8646c3a3629199406660667819a80cc80cf306b101b001abe0d67067911e94aa7ab1f21eb382c580b80a4c116ed090b463fb5380ae8085aa05ab01cc01cc60e9f03a881de80f800fe207f501f99ae2c0fb247652297d9b54866104a5017010d648cca033202c6e61055380ae620e3a075f83b481d8e8e77076701c701cec0eb62adca4384ad7655e3ad5f0a5f66d5225280a2004004485a3ffca9c0074e2b8a21108110c0887071b81c781c9c0e620733839ad1cde0e5b6b8b0395914becdaa433082c6e85ec3e6c0ac556c61fbc07780c2a21901aa225708464d839a8abc60ece6b56a265eb55d5b89132e487f052fa14c19b54866107cd95bccadee8e8f07bb354e913b650d044ef8277a8bc55380ad5a0ec7473bd5b98243214c11f360491072bb5b9915bc54e742750277c13bc07226ae18e47852fb36a90cc24d4d1cb50486429823e6cad9056cd427815b5d09220e576a739550c72d43e6cada68e8f2a9d0f76aa7003e6cad560ec7473b956c03b1553801f360f12439003c3ab40d5aecad880f0e2b338f138200a12190a6084f02b592222c088c088e0248d6ba856f51a8852fb36a918d6066107cd82c6ca1704e05a28b56ae2b559550cab7e3b1a16374c92accc8562ad15569d2aa195a9dabae3eda14becdaa463581984ad3ed64a696822c4e78f43a68ab9e3eba0ac4568a4230817e0aa860a5f42e221901a9c0568c45fd017f80ea807e86b05159c913b41e6a1f3654e7ac9f0fff2a7003e6cacfe078e43c601c801e1c0f1b073f956c43c54615114becdaa463581984aa225677456f4d97ab388297d08c209db07bf1578eb32c12190a608f9b0248839a81cb4d4e742750277cab6c1c8aabc756feabae1f629b548c6b2b1f9597516960b4e1dfa956e49804297da9c04daa4635819841f3655d42aa19593da4a6d4e72b2522c4c7c281d8aa9c00f9b07d723a68ab641f7a14bed4e026d5231ac0cc20f9b2929b539c16260f12474bcf168200a12190a6085c44320353809b548f9b05fd017f817fc075405cd81fa11d9c8b4e2aeb83ed9abee0f1b42fc1550c0fc4d60a02c802a9c354e8e1a470da1c391b360d9e0368036680db406e206d5037e80dc811d90579a2bd931108b6a040b81078124c84d444d32150414ec05121d8b89968200a3e6c0fc48590055386a9d1c348e1b43872366c1b3c06d006cd037e81be611d9057b215a9114e92d614be85306a70136a90cc255b626518f85108705218263701e691eb68b131ef8146500fc485210553954b924cc14c19b5484ea02780277c13bc1add2a890297d9b54866128d1512ba6d5221c81636de1214becdaa433082c6c9c0b3c7e14bed4e026d5231ac0cc20f9b05a5946a01e26d0da68d182c4e8e34297d9b548661290c51a0852fb36a918d6066105a58163a9d643e6c1d6c556a0ec50a5f66d521984169d53aa0f7c07ec0485a297d0a608c7f66d5231ac0cc2559442d502d580e600e9f077901f380fe80eca4bf595501129405100275013c013be05c0478ba1e611ace8438aa950a5f429822e1d9b5486612ab522e5c0b980e6e03ab01da1aa80894a05a70144009d404f004ef827783b1e8f1e479b23d1d0d848d8746c5337a508700cca0667819a8162e066406798358819c6069a06b3833c8aa9084845830090a87779559c0e9d555a08008a5f4298336a90810071c44a501440aab20e3f4278017e0aa928590aa854daa46358265df35414c1aa8084ea02780277c13bc10e107cd1544814becdaa4330d2e68667b243aa8f072c852fb36a90cc20a73428f426b856f551ea75c02a9e902c3e681fac07eeaa750a5f66d521984d8cd54b515bc059026d5231ac271e0f7e052fb36a918d606610870d2d082f552cf858f04384aa24551d052fb53809b548c6b0330954781d8c87bc0789b47190bf1379e9b9b36aa14becdaa43308265c143e4c6e052fb36a918d606611f388ec689724daa852fa190116a6064e073101d401de60ef607bf83e780fa00fe303f903fac0fec094b0765a297d9b548c6b033082d380a2054f32a7483ecd9e3ccc8d058994b403f04297d0a60cdaa4330813a809e009df03c623cc998dceffe9b54cf1a452fb53809b548c6b033082b780b214952164e54dd42d24daa852fa3ffca9108cbe03308299814d40a6e029c029c89b864dd129cf1375c98d00fff2a4a953299b5a1fe2a952185468d31376c983e4daf28d3936b89ba4464203eb09f146a5011ef69d02362d98a00cca2626352cd0a6089df0bf3ba178200352a90b2017e72138211990bd404d056d52dbba6ec0fca87ff82c4ca93c07fc07fd03aa81d560f8a07d181f481fcf524ea34c4ddb260f93698a34e4dae26e9137880fad524a1ffe4c6a1fe51854660f936bc2bec548a03c824be9163654871f7717e71a988ed383df54858298213c29c34242d18fe8fff2a0a22d4c0b540b5605ab81cc01cc60e9f03a883bc80ef407c003e703e7c0fe00fe207f321fd01fd4545b6a2d2297d0a60894b02e021ac91acc8d67466501998199e066406b581ab01a1e0d872a0b35160144e3d5ea8a150e614be894b9b5f0a5f45c3a14380c4206384599231cd0ba54c0a10be10e126d7a170118d606b246b3a3328199e066406b58343c1b0e54402a0b2265e84b414c1162654164ce1a2c6c09e052bc1f650a5f44a5936bd0b8086b246b3a3328199e066406b58343c0d420d872a1222c4ca82c858e07dfb43649bca51311f65541d07dfb3794a3500fb24ce1944c6a0b414c1a82c84f0295e03ec9632c0b1b9e370f174c4a4c67852fb4e9d14260a6b029b061511fbc0a5f429821901a7ec864e073101cc80ea00752077b01f401fc607f207f593699a7e40c6b050f81f810f1884f0279222c4e969530f4a75607ec03a753f1856f4de5852fb4fb59bc485101d7f0fdf452fa14c1170e8510050f94f69172e0e6e039c03abc0fa807fa078f213c09e308b13058d14afc7e3c1c701d9c053069e322c4ca79a84f0078781da8a1b053a80789a164078954f211514072a0749942fc787d43600b1c3b1a0a60d3bc29daa38f81cf60ee603b5213c09e32d3ac92890530454501ca81d260f0f427814c1678cc14c1a75c84f004ef827780f100720a5cd53ac26f28ec6856f52d2852fa3c1d0a203ada16374ae614be894b03a703f780fdc0eef29cecda2a6d293c903c841c7a625431ac0fd80fff2983b4c99162653814221038dc0e3c0e4e0729839881cce0e6b69c60f9a871fc14c109e00b1a058d81cb11cacd2bc694f017e00a8211d99dc30f9a294d14a901efc04014243214c10b888fff29ab2255812ae095a039f03bd81df60efe440d03ba91dac84f002fc14d7918740621076f2289c09a48dc746cf01b601bbc04fc44fb224c8479c14c19afe528669aa81dd91dbcd0ab051384d2a9aa1854a99b8b8787ed014c1a69c8720427802c6a98e414c1a68e84ea02780277c13bc0788a5cd5345458d52f4858d14b440fc00e9a0789a3eb90bf00b87597404764a50cd32807a9a188408e452e055d5a19910cd08cca06690355c0d840d56031c249100bbc0b3642e9519d82982289e73643e68a6134c8e1fff4c8aa6313af20e500e8f03b903dcc1f0e50e21f1504014208839a8a59c396a0800890b429823ffc110c0887038f0394c1cce0e6b471fa13c0a170511842fc50bd84cb8f9aa952439781f354c0e163452d21f2d52fb30a90b8743592359d19940ccf06b58361df43d4bc4a1b00eb607ed03ef90b1c0f7ea5a10f7307cba163a969414c109d404f004ef82778a5ce4dac03cb23cfda5ca3c4e15bd4b8ea3454542a4303c3fa2bb0f165e1f82bea8cb42e1d4ace4c23431c219d919dc85de0665019984ab48d5303560174824882cda1dde0f9a07cdd2ce9ed5b06d852fb4ae114260510050f83c591d960401424334519a57e888b02230223ca55f21fa1cee52bc058d8762a94f017e023b3399e8c853c7ea4a88b27294da3f5ca5648b1b9e6107d8694f0397e953417110bf050ef291894a9c173e8c0a02aa522f860db9e7874f047669514f0fc992f498e1e2cbc3f264b9498c3b24368d9d6e86d2991d528aa4a15297294a91e9693c4159017acc6c6170e866446672334d19940ccf033501b081b1c06b828580c73a936a17a80bf052711e2d0b87693c2aead118c066446672334d65a40cca0667819a80d840d8e035c519e92b3895a418e48c7352ad218780c42c776787e0a5f44ed85f9ded343f5c30da05bc287790369a4b2900f438b2366c1c0c2d4a27c625670cce219d919940d6b06c58b6e4995e25694ab52d0b438721b401c0e05bc16a50fd7291714914a49e470ba28d0f164298217e030da5246074f148209cc485419dc30e9e9d71040142432222c088c088f039021cb9a28cc87e4553817e0a45e8c0a030301711a1de20dc05cfa1578161e8dfe649f8dff98c90af6a915321fca276d1f20fb15228243f87d883b23328c15f40a5f472f948741d3609db021c0f7c0a329485e154e04381e9283d59a3483cbe162f44ee1216853066518f4940908890a43d523cb9181e052110d9214441eceb5b159883de58553947f50bf0186d275b815a925b884014243214c19e1a1712a3968f1668f0347c80ec8cca307ab22c5c087051a41e928f2f82f5040a514be8b1704ed946502fce3df01ed58267d09a0af8828f0a26bc181e327b26431b969ed4075c852fa14c1983e09db0769b30400870079c62308303c1ebed1a44290840a517d405f21f0401c1960048d9b0719a053a8a41307c0f208ed3421c4c2ca8d4a67093392856202fc0cba0a37c0b1a0fbd51bc1fb512fb829821504198c100f438b238bd1b3606d006e301be01c340e0f026a2494823ea344702b52c5f1155683729e3345220b19372e983e3ace0b888b9e98cd0c0f494b0b1ba1710b1a058bd19fa8ca515da8cc8f16a6578b9a85c3a3ffc173499100be10a5f450f946501e5ed15d0f43090b452fa2e1d18fe86644665a333919a6bc3f066501998199e066a069901ac80d7c06c206b1836380d702db91969031cd18e48b9a5f28018b85f1a312e14be8b87478721e510f3c8a1f058d02c5ca2ba866446672334d19940ccf03350339819f406c206c701ae05b723da85969031cd18e48438043532d38bf38f6a163e8324356dca2f5c4b300ccf03370338c19ec068c068fbdb4a8a6b3789a2763c3aa2904c1f26d2a1e7198203b4ea2760f1fa2730e5fa2790a5f679093c7d0e448a6b04eb944151c8e986263190fdaa2730a5f450fd0d0852fb44c9143e0e9e02982489ca1b43c5a1d3d44ba0a6084f002fc510582983446509e14346a1a0499b475bb3af07bc8abab43322332d199c8cca03330333c1a640d5e03590358c19ec0d8e985350daa1a3040142e223978a20a84a804ab0255c09580e7a03b903b9c0ef40ef62883344210b1d441e98be3b5aa156269a9b9a1dda080285c46878a2a280a900a92074903b981ee60f9f03e8143e09b9a3e5e0b1c50f342b521be1a15237ce0f94ce0598390e5f074f50e883832383d1b3606d0070d038bc201eb42ea1c28746077103dc80f8050d027920f0ea86b22d4c0ea00ef307cf14368a1a01e32132f3c8a9b963efe15bc0eef9b9b50c207eb03e681dde074e078b2297d13b64de9262421991199c8cd346650333c0cd406b206c701ae05b7337c2132e0fd603a74f1983a401f3a7914daf81cac84644338342be85bc217e851c19c119c6867246650333c19a40d8ba15b4caf785f0cca06b5b19686c381ad26f8437192f46e7721b3606d0038b01c38201e058e63df0530463fa3ffca12c8c2f06450322c1cdc0738075781fe80ff884f09e490fff2816217a8134609a2282234118a116872603e2217e27be43e6830a885f82841941c11c9c0e8f07c7d0488200a121914be84420223022381c7c0e63039a039a81ce40e5758c6238391b3c3cc643760275c49a6391e0800890b452fb4179110c0887048b0399808c886704671a19c919940ccf06690362c1b0e06b49f1f0486452fb412d09200e7b03a883a9c0ea80758074bac6310b1c3cc644ed0275c0e828742460781840dcb541211f74c5fc1da54f8227934f2485a582d38c28d3f0ca0245030281f33f2d0bf0f7f21f34503503f614054a0684fd6473d83a699b6a3a5e0bf13f6e0800890b44078245a7f843ffc0f8885f827e5cfd1829823ffc9f7a4fc32809140891d1c07c443e3013c2806d40711cf60e9303a883a9c9b9a3a6aa0180f9a280b940211fe740560a6084f09fb7078007f5137343f2428ac1dc40f7203e003e1a791d4021169c17e90c5e21d9a6f0c3ffc9fee877003dc03dfc0f8207c203e223ddd1d7ccfd166e5847651b3e86d007178403dfb94100112168f9a27f7a203c122c0e6626e6872ca7eb247651b348d9f46d1a366c0da006d2070d038bc0e104fdb67ef22fcc0ef80fe226e687e2a79222d4c2022440a1ffe077e07f301fe09b9a3f1a1ffe368f279293c88985c3b3e0e4c077003dc01f041eeecdb70f750b4b07c983ec81cac07ba03ed01dd09b583eba1c7c0e4f03950398c0e684dcd1cb5053047bf13ec5169c3dfc427803b4877ea3bf3076703f5c9d7082c20800890b452fa14c11ffe4f8d44078102008840886044381228122c0e370731039981cce0e6b4737813c09d700e564232219c119c6867246650333c19a40d6b06c58361c0d68319626f82144038e461510a6084f0279713e049ef68b53073181d441fd44eb8238d0fb2872783a381efe07c6275c120f83dd43e689eec8734075383fce79241005090c8a5f4298219019e8c888b022302238111e0492071f039c89eac0e5742c70f31914d609da04eb93cc00e448e4743972303c61d2187c5ca42e501155c05b4052daa2b852fa16401c7485100ca606d589d783de45e9781cb913b40b86455381c8916bc0c0f71b74f43473d81e0279253cd19e800e9e9e490a5f43ac03b4923b2bde446cd2276813ae0d9b079ba1e911c34e7961d3c4f2447dd33c78769537d5903ac65a1cd407542793a36691b360e1a02c71aa788eccf2582fc1306076743dfa791537343de43f5e78cc297d13b44644798d0a5f42880158a71bd1911baa537343f043e689e2c92e498cb0a5f672a01fb89e22866198cb4daa463583bbc0fd93bc665e24e625e5b01578157c054002a0829d80824ad0b470d2386d1b360d9e06d9836ec0e0c0da606fd0384823ea0b9f5cb623028114c05dc449321671256d3bbd15bd37366a020530675d13ad89d688a1302a093b989c303eba9d7ac27402c8061b49dba1d920b782d0b4387284a5684d3af09d9486644665a3339199406660667834c81abc06b206b1833d81b1c0b8645af13b1114be89da98532bab0ca60f4bc91440b8645af03f2d1e5eb49345538303c0ad4b19297fb3f5c1d8d37611b8fce8d82fc13aa47d744765336109d20fb0913123b30a5f674433aa49d4a85100287014303442876243af21642733417e06318ce1b4cd78e0f852fb3a380ec4ce1b4807a1c591c5e8d9b0368037181b3e0e0f026a2269d6f60125226180b4801ea48f2b4b8e83cf99cdc1eca0b21399e5756199c4cd18dc5d25062e1a14be8fae4763217e00a204e810807bf5c852fa1c591c5e8d9b0368037181b3e0e0f026a2269d6f60125226180b4801ea687964b8e83cfd1ecc851c1afdc004a6952f80c5ae62cd65b4dad768c36ce628d5593215634097a31b8d32e81c8ea403d7c0607164717a366c0da006e006e30383c09a889a74929390782b10d40414be8530670f01fb09bf48c6b0330938349c3ece18429e029f80a82100f466301c591c5c8e2f46cd836780da00dc606e901bb01b3e0e0f18c64e36a702cc20852fb389914d609d704ed1381498400eba43ae330c1181e20685a918d98512d649042f6b0a5f5c64b384910be4e055f0181438d10cdae9b304297d9b5c86619c334e1843ee281503b4538440fb0ce0d052fb38499b0f38168c88e32614be8a6b1e9fb383140a81d6a14bece0526100275c13b40eba5a80075c83322333919a68cca0667819a80d6406c206c701ae0632d37c2983e07fe26262678c8cfc3b4e217237612322137bd35d8dd52987c31ce1a7e06b2036102b3d170c859618e706c24c19399a88eca66c1fb84297d9bb485109b454c1f1f2517eb0bf6862ec7bf20ebe03b44daca60f8eb287651375a6d545f9e60143ffe6e343bbc1d7c076003b44dcda60f8fab87ff812a00efccc1f1e0d074e072f4dac82b1039781ffe4db726dfa3b8c0f88cc1f0f91040147ff8104098d21cda1ffe4c680c2a336bc983e4dae07591367c769c31ac0e9c07ee26d901efa6d64b9bd6cd2c7770d654c1f1fdd4c1f0ffd4c1f1fed0a5f4330cd9b83bc03ffc1fb690e198cb4c1f1fdf0530660f813c03c843ffc0ef04c651fb70fbb4cf1816309912dd7218d6138f0c2a21de01d3c053066c4a13c013bc4c6e052fa67081e14894b1f420d87c913cabab1d6f0a5f66c3214403b241d9114be894a264683f5c1f364d7e458d4936a51b0121914be853043203358d0a340a36058d0fa1098dc3bfb44eb8f9486c3e1abb078721e790908bd2f0308023d899e0bd4507b121448098931921fb4053066aa239c816343e8426370d87c35764d32478faf4bc0a244cf05ea28f6ea6a61353498dc05304789334c90a82fdda98dc1c8208028486452fa14c1132e4ce5269b222381cae8b1a1dfdadb5813ae3f7243912391d14fc05410543881cd0c201eb3647f05306699215047eb81f627ce8cd2f42c54c1387cd83f7899f28b5f058d4d1d82e2332d87c062d7302b52b5d9185c870645d90366c995c8dc6025b04d482002242d170ebe520d0806aec6d4a4c6c45c321ac91acc99a346650199819e6068006a30354c1a9406ac056d8491079c04a5c05cd220590bbc08460211018e1120e861e02380245d34dc27b4127f4ce644f382c686d4a2bab1b0f86aec6d4a3d2f063fa2e190b84b30505b186a4d21d48cca032c01af9b375338c7ab417a87d08f87a16343e521b0f86840357636a515d58ccb47fc21ae3433d2199819d631bf42f502c68170e8c7f5b8ba2e190b700b630324219600b744c7e05cd22ee8575625f30797a12115852047e4210840680fb0b65c08ec813511b8c8d9b038301c58201e49660df08df646cd81b481b34070606e5cc6b8d580c7fa652a366c0e0c0716080786ab1246a0e1b5989056a837b01be252d4f93927c6866446672334d19940ccf033501b081b1c06b816dccc8b863fa33d90cf88ccf03351316565eccc4243641aae8384102982c61322663ec31c97ca031ce14be894a1b52c7a583080eba8200a269d09a8cc7f4263012d8801517a82e24fd205c3c163098f010a91e76268418cb42e1d19e68cf646650333c1a7e0cce06b7068d4632cdb2e14be894b98a70b5f79bb3e0e6f614c1f1fef4c1f0e754c511dfd17e773c54c1f1ffd4c1f1fbf0530452b0283d139e97f51bc74c5b262c330f0163c3baa14be866198a30d6e98890a5f457d13145143e32d7458d0fa12624530f4783c297d14cc0a6a2618bdda87ff931147dbc3ffc987e39ae14be89db0bf3ba9ba60f8fbb86c38b6e463942e1d1adc3c2f65ed4c1f1ce73e0b18e50c6b9867487f452fa14d82152cc35467b2936a321c297d14dec3060ef010e1983f15f68c8705304277350d87ff917f07dbc297d143c09db78010a5f5b5282e19851c0a73428f1304852fa11c81436242a8f4b17f20a608cc707cdcc1983b0a1f298f4add721fb5305e8bf83eda920c856205f703f5e608cda945c5b303e1fbd302608712d1e14beabab08938623927b08a6b7a5f074e072f03f580f7c0eef253712fe03b242c6883363cb55b0f847be584c1005157c056802092229c2be4297d97ba8b4603f60e94d1d3c0f9a072f81fb81efc4be0450f02c7877c40fbe452fa14c108c209db058d12d1c921a0f2f44efbfbc829823c5909e0fdea08c24b1007cd01005090c8a5f429832e5109d4053805358276813ae09db25cf92eed103e088b02230223809220738039721c810e448e474c31016a014541395198fa812016263fbc1cb50b1e25d012ed91ef6ca7472bf04014243214c19660053065d385dd50f14b2e502d40cd2114f43ffd0ce10fee8789c14c11454453642d403cb90f40b2e596170f8e962d0530439a03a9c1f0c0fcf4799a3d191e3485a80515063bdfbcc1fb014becb4644cb828781cbe07ee029832d1c78008b1325c1a3ded94e8490242d40277da4bc14c1970089df1e5f42702230900111634487d25baa3a6d1d348e8742d40dbadfc0414c196d88a7a028a03d4d0f2487aa56e3816a1ffed2da872be1f7a5b8e040142982b42d6dd631e6070d2386d1b360d9e03730376c1bfc0706038b01b601b740dd306ef038280e3427d703d523cb90a420c0f12062929541b0081702aa094215a9e8a7710c920d584d7c4f48243214c196728491039c01cb90e4085a80515013c0163c2da422fd872287bf02c7808028486429832c58960e45fa25952235c11b6091a074da39fd145514fe0a60cb1e03c5216a066908a13053d100113384adc71ffe915083c2414c1145445366587216a0163445801c8f07de829823abc1fa48f1e42d4013c229b43df80fdd2c326b561a3372e107ec961147ac08ec900ba3200466858f4b0482982277c8bf1266e0a608e9e07cd0397c94fa257b128d0668c6df03c58254622c681f7cca942579213c0632011d9723b0a5f429823c5913b644611e4f03d5995d089df227a0f2f8485a12190a608b87643e8b42d1c348e1b46cd836780e2c071a255aa199119968cce4669a33280ccc0ccf0335033680ce0067606830b6551a160cf6035c024290908b2fe05dd0245d11c605c045cd224d8126e049c023e023dc16bc05b016aaa2499118e95f644c3a148884947e5678504aa5433b233b919de8cca03330333c19e6068006a98362c19b606ac034d04911e3fc1001170e999c44852121119e68cf6447183328199e081646830b6551adc084e05dd0b5545cd4297d0a608a7f0515014501e2c8f5644edc120852fa14c16e3e49362002224291f7c84ea04ed811c85b8e2d0b478b23d591454b5ce14be853045098285c143624d943da23d5909e1160a14be85304509828a81e1c89db9297085f252f22c4c0ec88f7e072f83a780a60ca634515010e078b414c11634043807df327c878b43e680fdd29660800882792cf0ab20ad50a5f42983283109d4053804ed8276813ae4a2c251a9290494888a2a058f12781575205a8074d81cb81e5cb9020fbd078a4789a16a24a0c14c19474499c4515117390f148e7f7efb0b4602d4106891f9e3e84575705304320219301e1c8f7b43cf228a80b50337e2ef90b272510a2d7c94443a5305c321ac91994066415d5c9a3a50f0530829832854943a8a2a1e2d3a5324f88aeac1cee0ec6471d03add72441d720a608728074783c390f7887944515016405752e40a939649e945939280c940cba5293fb4a041d29c9faa4f2053085a3127f493f48f86075fb19095d5c10e02fce87668c85053064f88aeac8b9c0e770763238e893d43ade09e0e47a0a60c642439a03a9c1e3487e14515013c1c8fd2748163c43390298327811d1e0f0e4515013c24eac14c193b48a7f051501e2992803c4e0a60acd1427801e298bec3c4e0e5007bc42c8495b821c10688163c0ec64763a3afc77e24b722f4a07ec0298326f95756b6a545a30e94d1d3c0f1642780397c1efcfdea8b9c49b820d1014c18b8e0ebf93390400459382d7c74a6361f24cd1268d089818660c23a20a8934a91ef46c5a363d19940cd203520351d6dac2e193448429293360e77075f838e81d6e875c458f4767858f2cd18a0d053082002242d14bec96623ac924ec27b086b246b3233280ccc0cf303400353c19ce0d4a06bf0364892ea8897022501188122e984745b981090108c093f457fa29884f688adf05710329d0c44124404758b3382002242d170e9866046532591308e88b2020a020a8122e8b374575a2e9d835c20a85734297d14dd24b60d648d66435a233280ccc0cd20679833ec0ce5246a0b88c65716761253509a887144715a5c281b3c0da2037081be88bc48bb70ad945f54bd22ce0852fa14c1144c051407b123d399287067616343bae14cc0a6a6b53059016e412dc86cd836781c340e2e35590d574356233280ccc0d666f510b4a1b528aeac921a0b5f05a502e196d4a361f7a5f0a5f43300299814d4053808f7ad4a01b1686c64364233280ccc066a067d01a040cf8491a444b8fa5e48ac242d11949866045910a50c23c100112168462044b81128122e98474423093f852fa32fc0cc00a660535014e06a50d6f690e819de920305c44c408640a27a0794829832264916a885f247d213c091de3c4a91ee8fba44390ed29b5e123d068f523ca1eec88721d7f48ee45f78568510e43ade0a60c8ce2472a28a891c48e37074981d4491c03a5e1e2e0f12458dc8cc8298228aa46fc2c6e462cdaf8918848da47d922c6e38d5233116262ba9058d83e4c0ee807da03dd01d891634352f63d80fae83ee221c83b4522dc6d7c05306462a28a88b9c88721e25369e91850e5744390e3aa45f83b1d10e43ebe9170077403ed01d895756b602219cb4978439076487c9a21c83b0522b91ca4074807d303e4d163646740ec107d843a702e1d18fec8a546450322c0b8c0b1b6c850e5e058d917f03b24297d13b4489c5b2ab816852fa275d97fc297d13b436557a15099703f601ef8911e8e3b039e01dd114be8b1b04edc7b7a38581f6114be89db0439922151ca4074803e703e99e53c242d910489125f0f488047372f60872f021ce2ffc2c6c72bc1b691b6c8db746cd81b400da40e1a0707838c9b6a417110c80c84d4617830d8186e0e6f075701e000f8c0fa707f503fcc1f748b472406014c18bfe0f1f45f7828a809e00c7b458d838a98c8406d0038711d300fc8858e061721859181e0610079ba1e912e3a36558b1b47ea42f502fbc6a30870646cd83868907a8726074583e2c0f748786443982c6c8bf83afa0fdc074e02002242d9056880f020402218110e088a048b03998100c0e56471fa2d1c14be89db8f9907ec052fb202d09d405380c4a0297d904409db234d0a5f45a38441814be89db902f0d6b46b723328199e06b2067b2f20852fa1da890180b1b1e8f05dd51e2689d7060781638363c3c2a16371d6a90020f0f078b81da81e248b47058d919088ed246446eb7429523fe23bc80f9c47eb1f6507d8420022e1d8fd847eb44a90254c10e604ce43432343d19940ccf06c5847bc1636e79a10e6f29e10e709f20a60c7b442750277c09e009de03ec2242d168e07be23ee224481cfc8b1b8cc347d8473703c7916371eda0800890b63e3a203c08100886044382228122c0e660403038fd16360873046531dd46f62d3a68f8887f0058dc78485c3b1ef50b940b96078d22c6c10e6e80a1636464223b491edc8f6a90d08ed7076a4439af6ea32237dba38ba2d181fae47a70fb10e1a5cee0366c0e0cd84e1b8c86e446cd81b400e0c497216360f7e8f4936e308010c7f63b2039788f348c8e075303c6910e60a5f44edaf6ea3c211e490e9007b807d303c3d8ed208738ed7090b63c7a244e331d1e288f0c0f16443981efa2ffc1dc00ed488730c492f6e863fa322e37ec3a7c1de407ce03fa0b9bd1e2e86b246b3a3328199e066406b581a86387433280cc9191216be0a96057321a911a948cca03330362c1acc11ef4be5040063b30b87869fa5df885ccc641fa1c2a2c0a8c2b2a8e34475723a6adaf86d78087203b001d680ecc0ebe2321464486a9af3d035542e1d18fe8b9702e60322c1cdc075602e302e488dee1da28e961d928cc1192e0800890b45c3a31fd0c80c71b44098234811a608d604890244c1d4c04060483319a40cec8cef433c21d3119940ccf0669033780d3c0d8b06718359c0d4411ef1a7682e190b84a04645af016c00890058e1685a19211c348cae06cd81c58193c86061c6da1529a8243979bbb41cc01d3e07f48e21470c439803a7c0fe80fb245a382c6c1d94b6c76efd2e1a2321b754a38522c6c3ec42e1d18fec6f345cb8173019160e6e03ab01718172407dc45a391bf03b45198878f4297d8dee0f1e5a630dbb17c3c265c10e40a5f47ffb72e82002242d0a60876445a511a308dc288120409823481d4c0e966372a28aa35d4297d1cfc843a04edaf7fa35e0100112168a5f6368a203c0810088604438222809140e660403039591c7e843a69f746c945c3a31fd0b940c8e03ed23c690874dcf28ce8b4c3232111b081f260f1243ba13e38200221b810cc043a03b503c3c40b414c114551a3e0800890b6347a234811a608d604890244c0e8c0ea6020303a598ce6c669042f81d31120c86764677233bd199406660667833781b1606ac06718359c23de34ed05c321709408c8b5e02c70112059ee31921b75815f118fc854a061d0b36a3412217c1cbd19d208008e6203a803bcc1efe0f9e07f183ecd6780c6426dc74673233ea39980fb488726efd0e5e233ca1ee96d3cddfa8c844674443903e4c0ee8aeae6efc1f620800890b44690235812260746075303a598cd2464e0e990b5f054b0be19166691ef484e0d57873f2677010e6be1e08008a5f57168f43c79ec460f231aa14e08c7647be1b8c86e446e52366c0da00da2038301c381c56bd3a0b1c39dc232504d4a3038a5f82c70e77059f036eb0864ad41c2e24d7b82004cb58200433395d3edd8616be1247022502e196148ff4a119686c84457819a8102c867c5d7704004485a2e1d6ec2376a5e77a1ac91acc8d67466501998199e0cf306a30353c1aa606ac056d049108c2e8ac602ad02ad81734881645d18bd4c166c84644473ad78820022e1d159491b3454d82eec102c88af208d0a5f454b06239159e853812f92f33583181aca6c3e45fd465f8198014cc0a6a0537014e1adec297d13b6cc825d42f33e0b4cddfa8bf03f7e14be8a6e84e115a122f398549d4011fe8200a37180df02cac426a2269d0ad88ad74384220fc10bc441e09a889a744b7373682982331c0ef00f9b07ed45de8200a2b5d0ad8acd663270fde22e0117388b980e3a02982489c1efc0eb747eb917496321170a59a28b46076322c69b3c414c114543ade1d960e3a075f814c18b8c84f01d6f427422e103add1ceee47649b88e7723b30a5f62a12284c14dc0a1b050b915448b6e0e5f8b2104014243214c111ae046c046d0236c123e091a073fa3a291d0e84f0229f83a6d77c2459a074d22d7c8b42177c197d07428298219011c348e1b46cd836780de1164a0a6086405685b0a8c1c348e1b46cd836780e2c0dde72eb053062c5a13c126ccbb24727ad49e8b0a8b4605a50d25c1ef6451c0f1524d962bf8d96e2b0d16005753157a63204766090c86404519028cc0a340f4e47b1315cd23b2887f06cd2366da4ac171157521aab08ef2b5cc21a686e446172366c0da006f006df037a82bde11d645cfa17601766ddfe65d011d91c8ec55c96b986aad6bb515601ea6be84058d38fb96b98b5d92ef81aab079d23d99163508860a60873203a901e310f588f6a4278115051694429d42e22e51823b22d730d55938c87ebc5409caf8fce874f453e82d42b118298313f81efc4521072f8489c8a640f164298228a859a2acec23b3053042d40db588a4ea51a0cd1914601e2c8fbe47ab228a969ac14c10f1487de4515109d023b2e456168c0e5f02982489c1e2c853045150b345775a47660800890b452fa14707fc204721989ad4f1121486764677233280ccc0cf30340033ec1a7430651b882245d6e0c8c461e4f2f0b9105c058a0aa30a5f465f8198014cc0a6a1a94113d916fcb3ce0a60922784e1099707bf113c16be061521fbe85306233a284c14fe0a76028a0289888d844ce224b311d014be8fff0767a3ad81cee0e3a03b083b481d9c3db843af22fb80a3804ae21e50efb8163c41e507632f2ec7734435a8957090b452fa31fd83163dda1838af6e10ebc8ccf028e012b82b740cf6068981a300d340d8e210ea26ac14e689b64527829380c90891743280125013e48d264693a33280ccc066406b58343999a43ffc893285ea13ee2333c19c60cf6034d01ac01ace0d8e08f7912690ac40bee0767b11c43d750a2624b51248892cc18b0ec90fff07dba3d4988661d8a0ac4448e475b311c476f4297d1ffe44740767a39dc1c740761076903b387b70875e428e012b877dc43ca0add10794163c0eba47632ef8879762dc821e43086088da3b1e1ffe4471223707ae852fa14708795067a88663d5a812ed24e1ffe0fe74765a1eb1831710ce1fae0e9e07ff90d988792c4601fb709e7833d0a5f42e2219011fbc444b45fd02fec1d9c8a1e20c582d288866414243f423d6d17dc3f80471521b400e1c0b1e184f443d42f502fb849b227dc46678338c19ec069a03580359c1b1c11ef214487d883bc067790ac443e8220422d28885e87cc621982c7998ec297d13ce051c21e5418a9d29a10010a608b1e1df10d25d13bc0fbe43d0a2c684be6c19b0226109cc5d9217f109ab019c119c48ce3498a8f78d19940666066782de80b6413640347033581a1e27dc611bac28d133404be047f85f356b74205a0ec243fe459382c7877c40ec652f9a338d199e06ae169f090b452fa31fd1d8ec0dd076322c684be6c19b0226109ed16be36550338219c914c40cca06690d75d19e60d62035a4267852fa2878324c8a16071d01d840ebcbbad058f0e94d080285c446298fe01750034934713a1c511b360d9e038001c181c260702059310db915a4083b055590e7c209412ba0fc50f183b25070115bcd9e214be8a1e20c590ef514cc0a6a19958d4a04be70b86828c0e5f07ed100116dac0b13058b8f63c0ef043494c2a22fb81fbc439d598e8473475000f5646298fe011c4e871446cd836780e000706038102c985370c36a1f7d0b9f442ba4d287cd83d591f96a51a0cd18f278870a421f463f2366c18a40e1a052fa14c11f7cc29c16e2a1ed113bc07a15e232149812f60cca8467053042e22389d1c548d9b036801c181c260716038706ab113bc07a153f2af0690ba0095f05cfadb690abc097a04bd893483da4100515a685a0455f18958200a2a9c42aa18950b410b46072f8297d86a418a821aa83aed0a3804ae21adaf76a0fc4cc800ec4bbee20d13081d8430ded28316435020cf0f5684f383f6a1a7cdbe219cc3ffc1fbc0fdb43bc10d1d17dc3fef19900762852fa1184664042ac458982c68162e0764450f10b847b1e42ff53f2b0ce085c41f6208008a5f45c3a31fd4a3419a321720f0691714095f1e4f0db69097c097b1e5322059126c0528022c0199119968cce4afb233280ccc0ccf051b828f80ce00676036081b3019ec0d8e0324249d4118e8c6302e021120196c8b5e060910c2c84943efa090c8530438b238c91b3606d2036e038681b6e0616449321509e51414c17fde8fbe47cd81e8513bc177c43080f78830da0e1a470da366c1b3c06e203730375c1bb60706038b038d81bbc0e12038d01358856a09e68587095e1e2f3c1b82d40fcb852fa3ffc0cc00a6605350dbe023de95f613e28362d0d8c8d8f46650199819a40ce6033b034181a2c06bc1837a34780d14090a42423094c13562d8616c681808c69d0b050a74f696090cb53d4d8c2577c728084ca4555092c808c0300e027d223bc493414c10b888a5603080d4f5363084c80555092c96c4cd954346635ab21520d9e10ec48ade02c841b69cb88a5f8378237891b360d9e070d038b98f7cf0083f0418f918fc8c67031a0313c18a420dc85270b470fb135e6122f05c445cfac1600e0c90c1184f090b463fab9d80b84865a5f13090b452facc81163625f305a38119911968896048ba1278127613050b830b4766410a5f52f9a2c686a50b655028f028fa132416416e3c297d14cc0a6a84bb0a5f465f8198014cc0a6a742b04004485a33cc0d1d098a0b82953b0487305a85af82c69af64245d08b008c74449826cc9ed447bd4f8a15f606c5a1b194ffa8cca0333034581a3c040045c3b08dd12fc04be04cd0953d102c8ba25aa10400463fa1901118e889304d98205919968cce43330333c1a3c0d8e02732192118240cae064f2313de61c10017840899b445712e9a117a266d115c095f79810400452fa2e1d0d0c0d3213f2a266d14e6895f04af014784a9e881645dda5319cc0868cda93c1c180e2cb2c25da8903144d5a1384665cc1521216c2074343234391a1ea7c5466501998199e0cf303400362c19f60d6718328245d112d06820800899b4d7d813414a9e8c4620fea333c0d282ca1669f0a5f468981a300d343d2214e70a5f4533047bd4f8a0d8b46c72363d35f604d046650333c19a4254f468b034980d22068a0c762b2782794297d18fe95ba20eb21a191a1ca7c5466501998149e0d1206c58345c135636ca0c910400452fa2e1d6abc899b4d7d825fc4a9e881645d10226c13768d16468ba1a3119940666066781a401a6606940c798a73873b83b381d8cc1bb4635c19f829823b4d198e3b955dee9a33829822d186f6811001ad5868cc702c399a1cf32333c73c40ece076323b4d83448cc71c9e8e77913be09de73df0ed342d40ec7823a40dc89c7be4183f70ff64831461520800890b46c5a36390d908cca0667819a80ce00cce033e0232d248e04665edb091786650d5382d33314829830511150c09de04ef9060116263fea42b101699bd2cffbd0ac4077820bd83e6e0b64242d14be85ea05f703d290f38a7e55aac81470095c27dc53e2a333c0a500cf67b530fde07ed105a0828c3cbe168c0b4a07bf0242d14be8c7f60a382be81f7c8b1a1fe58fef90ce08ce24339233280ccc0cd20679835181b160d3a06a5035e81a6c06b4056d819217fac09174529829cd0a383cbe1faeef8a35f02bd282030f7e07ed41419ff70fb687ef03f5c0a60c1204807a331c0e2c8e2f478381f580e740d9b036801b800df00e1a0707904b87fdc3eee0ac43e08058f04e3c5fec1af815e90f935820212fa43ce2303c80181885797304004485a2e1d820685ea1ff7a2fb8271e2ff60d7c01341133e8962025802e690982081643322333919940ccf033b033d812148484446f827ac122e849c66270fdf43bc40df852fa2e1d0a3804ae0d7d8cc4d81f004d0606a254f8485a297d6b52b57805270245d11be40e304cda1a191a1c8d0f4344233280ccc0ccf066901a401a4e069a033c190e84ff0140813dc990709050e5f074f40d682c83be2852fa28e97f6417110ad88ad742aa12b687cd9014a069c2e8e05142be8810a40cd458982c787fda1f620a60be3e1ff7a158881668b4605a510301692eb493453b02898812eeeca14be8c7f43ef23cb9163425f342260ff2c0a3819c449618192114a4d4a214beaff60d7c0af48813e4004458d01e59811687de428e012b813f6251246230cc4d09a0b34f5e912333c689c14c10b5034975a49a29d8144c408b5e0ca10050c20177c470d2366c0dc40dd70d8c297b930f2083b115604ca8485a297d170e8f6643cb2f579aaf414c10b1c36eb1f1f0ffbd79762d0b42b10ee681c348e1b57fb06be057a40d9b06cf01b981bae0700038301c580e040e12038d0135880ce85a813ebaacbd14f4eb0a80c084720485233b90ccc0d271a968f2f852fa2e1d1e5c851c025706bec6db4b31345cd225e814962d8d5a9e813883d041005090c853042e2219017fd832e51ff7a1588800640065ef1061b4181e20485e5d838691c368e1e46cd836781b4406e203730375c0e0c0716071b01b841ba60e1206f58ee685fec1af820061006114f4053e029d01490148e0c9e44932307816ee30071eb70ff61173e89ae02aa026f90bb888a7031d01049157cf8d2080285c45ecca13810c20045404538c3380824bfe30dcc02af882a41005170e85c444ad85f507fd22e6a7cd63a530dab3a968298216a0663e8a7a05130ffd90802986d060784b71154e215518453daa9f1f0f11c578cb493438721b401c54fe9a0fb085a6664105a66eb93d1c42d302c783ec41740173e897742af02aa8107415aa0802b55f7af90d8b46c721b2119940ccf0335019d8199ccc86169cf93a0cbca0560c2d05b2044b8170526c2fdba0800890b4d2f8245d0b8284560ae986b2852fa31fd0c820b63051d8ff10248ed79619c4a4d6052fa2d8c147618f46baf25f3197f879183a70397c14be8e5e07778fde81e2c89db16d7814c17f000f565fc602c787c7c3497451301ed16926bfa60797a56e8ce2410050b88abc65ed0038691c368d9b06cf037dc1bfc0700038301c480db007020709015b8164c2bcb09d002e7d0abc0ad34587a15580854459214be988e5f33a19c114740a3b0665069b86bd8bef003320fc19f90414c118a6051418fd0438072f83c59163cb19e2e14100b5b4d95c79f41a265c0bf00f9a077781ef80fd80fd67ed50b8747ff815d124922b9a14bebf5c4509829ac0a200eb203ff039cc25f40fca439d04e3c7d082bab72390b87463fafd290c300c32073701d580b8c0b9203ff23f1d30968b1a05a7033283b1e866415d5b69a83a703979fa3418e1174631ca7d10138f1f9f0fbe95e3238690e1c8d9b036815ed82002297d16343e841b6b0d87c7ca43d2f0c5f2121127b00b8642e12275c0b70113c433d2199819be3f2908d3a046820021128102c8421047d0397c0a6087b4428938ec82002297d18fe8fff0324243a91b1686c646c7222c8199406660667819c00d500d7b06670623908c8bebe44eb811280ae0060c440b2157057fc100112168a5f45c3a33cc0d000d6b06c58245d11640a530c5c8f84d6d9c88164c6d8304c08940b9a423222a7c0964581212168a5f463fafa5c7d38beab4665019c00cec0d260c47214c80a683ed74665a33390ccc0ccf0354033d81b1c09174324222c8195efafa0800890b45c3a31fd7d7810ea448ba32bc0cf48cf643330333c19d606a806b70faf9115e081644710120908fc8630028082e69096427ba08c885700b030400463fa22c808c8844a02b80205911ee13e44340a1a090ccc0cd20363035480c908caf0b03090b45c3a31fd19e60680034f0353c1b1609174324222c8195e18b902c122f1855d417050d648cca0332033cdf49c242d18fe8b7305b910e682002242d14be891745b9864bd0b82844a0cbda20590a6464a6271efa1a504e31ce57568fbe458d36a5820022e1d49983e2c07cd0f9d112a40953071d85fb41dd6876a5f10a2c680870da227ce487f07c933e23078b2f9b57bf204387c7904381f3422c687df4297d3176f856271ef936311c983f03382338919c6b528466501998199e0664067981a000d200d8b066b033ec1a4e0d0f0c79860f077f05f860cecb6d319df0b8758d90c7f97fb3d7d852fa276c7c303c167c7f073003fa03c5d31280fee4ce185fac7c5ab9be14be89db1ad5be33837c25e9091ac100112168a5f446901d581d64890a44edbdf08c368ad39cf32e6686f681a331c0b0333dcfec10e1efbc297d0e4c077003c321f211eee8b1a021c0276ccabc1f851634f87614be843804ed899b95d5bd3a873303a981e348ff645a73e14873701d587bc81ffa13b6f05a0870f84212168cf316bc1601852fa276ddfdc171117ce05f6173f0c7f45c3243642e142fa8184c06110309017c92844403d0e2c8e2f46cd81b401b8c0e0f5a530fff0767a2d387fdc3ac9169c39da6d1006b246b3a3328199e0d6b06c3b9e2833b219e119e4a1b84665033480cd40d6b0344036285b72f48e08f89492169cefee270217060db48db646dba366c0da006d2070d0383d2fa4100114be8b874533029a823dea7c50afb0362d1b1c8d8f46650333c19a40d06069f835b860e2333416db01341133eb08245bf0f6f91064096317888acb820022e1d102c8967421402eb8565c14c10a283aee08ac044a102d090b452fac80914c4051e048ba1160118e889379072fb6611935230825303e122f31fa18fa323b82d227c28243214c10c808a5b052d3072838b238bd1b3606d0070d0383c6a30af1a135c3d7c44dfa57a91ad688a704ad8332812ee85d049a9068646872343d0d10a57b066501998199e0cd20679835881abe0d67033c0c78412148484583027c596dcbd5185c3a38691c368d9b06cf01b980dc209ae0af5226fd12b608a70bea0d4384bbc12190a60854445238249908c030e713a7090b4361236291994066a0332033cc19e43d530909051c0d7e012b866268b9a44cda293813fc357805d18bd7048bc11f06620245e170e8c7f4d750bfd818e48c734310030f817348bc7031706b4032442c686d4a361f1b7d2f4bc6dcab0a614be89da04eb83cad6a003cfa18fe8b1a1b528d87c35763d2f02e122e19660a0c72432c10ea8200235991ace926e0cd181998199e37170673833bdb13c297d09d8efe679c6267e170e8ba616c6ad6e44cdc17a879d8469a16263d135b528f4550ac43d1047733cd0858f01f29e884f4450b1c3e5e163c058e7a0f0d3f4350a3328199e0d67798311000d198d6adcf041001170ebcdc03ec2f3e1095009530775aba846d4a36d80c462f36517de38c11e0d0fbe5b52bcd086b5a35b919940ccf0359033d81b1cb9da217237611bb3b75485c3aba846d4a2eae05c32170935268cca069faea785c3a31cd6b6431ca170e8a9e05d18b328d5ca61f8298227786feed86608008b87458f81f6179a089530c46244006b56e57a2200e36a217237ae6ea90b87454b02b290ab4203e05cd22e8d7af4e05822001a33728306060c338c27858b37a8852fa19c01a6424d45ccc08c7829822789e5bc403d6216c9fe78ae14c223b2f2ce1634361f1197053042890e475201e87164717a366c0da00dc60707813515a4043261636deea121689174679a934033d4242965fc046e0ca485c08485a297d170e8c7f4487011c016c437184485217010cec8cee4677a2dd90cb40cca03330333c0c820d5306bf01a6824880a735e12228e81756189208008816444f212f9e104100112168a5f463fa245d60ca0a73451b8f1b80b80849e093aac1dc118e8652044f220b85994100118fe864045af016c00c908cae064f218180cac8c3a1e2ea1158102caf5953330154128941001118ebc2c040b220b97acc2c5dbb54f1250a780a7e02a082a1c201e9b070717a38c90da006d206cf836dc2526de9a5b8e3be55b0932e8661b090b467981a401a54091744f1811f09efc2e1d18fe866446672334d19940ccf033501b081b1c06b816dc831cd18e48c3f030f3198861f8b9a852fa11c17f6c23dc24ea0484491b30a383382338d19940ccf333d047005b1024295eac2cce133684e444d9013606a50231e1126944e6a842e1e66180b1a1b10079182002242d14be880f020402218110e0e660737039cd0e388e3f4330810e0118e86704671a3328199e0d6b730725f3458d361f8de3ba96821c0efed63e80b17643f1a331ad5b9e498fa321f8c5c8647911be24be1cee8b4e1d670e3a45a7073a82982b72114feea020cc886684afb2332819a406860693093510d2463ce0a6089e216e392939def938f873ba2d2874dc3a781cbe05305dea0e9595a16b2e8053d028a85a129293757505304275029ec14fe04f004ef0277c775a10e11de4aea01d29ceeb10e0c8e0f46cd81b401c4e0e330717818f918fc8fd61d29a190125b8b51006298217c193c9926063385fcc0fd807be078b23cbd0f4287b44add0f5688e6ba5389c4aeea5154ee94e080285c44569ae94d0abc0abe05cfa104918140628041d031f90bb8871446cf0e12829822d1874ac938f453d3aba82982ea7114260a7f02a00150414ec0a7a1d5e8ee1c753c32e80ce00d6adccbc14c1728c0a26028a0eb005b902d0b59788dbac1c348e1b46cd836781b660dbb037101b981bae0dfe038001c181c260716071b01b601b7406e106e9837e80e040e12038881c6876c48ea707578ea5873bc1005090c85c443202eb990b50063c063b8ed250abc0abe02b402e7d082488fe060501771083c18714c3e22c18160e0584032f0251925a41005090c86405d7c815a976600c9e460f0197916ee3b1602dc02499161ebb0304558459111968837020e019c909348cd205af01ad05bfc1005090c8606032b22d780b6c0926449b0ec890842042a042b05e785da6251a080285c448b2220e86a4605dc026b02e7d18360bd344c9a1181ca041005090c85c4460f0c2880cbc8b7704932ec0c22c88837041d01070093485781a918177036241385173f040142e2261e410ae09ae05e982e7d181405dc5807b5128200a12190b888aaa02aa011e808248b9f460d82f4d10b6085a0587a2bbc15dc0576032b012686002249a080285c443202b42575842d131d6902b4d15540554020922e7d08540857060d82c3d17a68576063b03198ae7410050b88864042af02b48157c0b9f48b2220dc1074187c42ee22c18160e0626063b30a58200aeaa432043f8c1fd63a961d970b4609c7a3f5c5b902d0b470d2386d1b360d9e038001c180e2c0702070901c681d3c040143202b42574a68aa71a8802b4d42aa193a064f2157822c88c1e1284220e9b0a43fbd752a3b2e1faeea46702c37b41ccd0e799199ee78a224eea4a14be866105a70d6adc92414c174888b461d278e94474ac89de04ef84e3d1d3c3a8443f70d954797ce94d154e11cd1d3f21be12f484aca080084014485a297d18fe8ad350aa82acc08248826040b21d911e2c87ee0797a93640f4284be1a93a22b80ce08ce2433924aac1994066606690335c1b160cfb069b0214d11fe08f7048ba22580a3c092f4539a2d9926acb42d271ea83107e5a2d283b2414c1198e4e3e0a60ba381d24a331c1fec8b4e0ecd076645a702d281fecb4971f9f0a5f5d0a232f8197e066003308299814d40a6e1d1bae8e05930b5ee740e14c20a608b8747ff8e85513bc09df1d0ca171817240f1e479b23d1d6a4e876843382338919c68672466501998199e0cd206798357c19de0d76035a0c7c817bc11a416ff36550893875c83ff0d9543ce4b2616bac14c1220038161ad58ded0733439e646678e628730e39fd5d028331dcf04277813bee80a0a6089de04efb9f985c3a31fd0bf40bf602fe381492660e4901d6eb9e21da739ef4338219c919940cd2067981ad00b848f1648af8764852fae7a572488a1e09482e0483c243ae96a4e1d720abc2c3e19ec43ee181e621614be851072490a5f450fb5b887bf016381fbc077873b50dc65b7486e487cd8121914be86405ce0a3a78738685ac05ad016b80e640feb0765ae695724885101c9e8284c143c0fef47e72e5180b50d2465b8e0e5f732f39ae1685a38691c368d9b06cf01bc00e2c0dde1cda0e6a51caea0491c75040142432235c08d808da1cc00e77839901d481fd60fb35caf37bb9caf01fb81e2caee50fb108cb4233222ac08903948460783cc96a4e07a243080e524bbe41b0921fc361e09b429ce14beb9845cc5a3a9c0ecc91d91c922286c142e0a1307ad2e40c7b5c3a79cb84297d1e34b9710ecd0a5f478f2e5c43b449365cb6c343c1b0ed6e2727a3f2e14be853043202e49114260510050d8285c1d668e8747452c6bc193c852c06338a12850f392483f70e581142639240ec9040142e222a9c0ad4855e055f047d4173e8412421023028167617721efce48e0b50d25e0a6087ec1c9b8e5391426051205138e37572a639525c6487dc9c6487749ca081d890f64ac291ea50f7e1c9c23fac1f66b77e1d9712840b110c2e4bc80af786cd2bf651b360c1b070d06169c5838be8308027493382185a0ce086724665033480d6877427266e4da1f4ce4a2724687dc502487688200214c1198e392d42050e2843ba42e1d72528b971c5087dc9c93adee87c9ce2840ec4b73e0ca618be8777b92082c80b71dc814e471c6fc16405b8e3902722b38fb058f0c64023b239165c810fbe87df2b7205a168e1a470da1c395ae60d9b06cf01b400e0c06e103720432509a8ad2408fa812f1155415aa3556c68240908e1a43872366c0da007060372214d82002242d6c3e1250092385e041196846642250205908420456048badc5d0b700401458f0c64023b20412492d21c191b360dc6070d013512ef8096a0f2307d8502487648298228a9b37cc6482be41001121699b91c69ad87c11969247714d040045c3a20590894054c023322b29159e867045df2ed2852fa19844be011001c0b0e3011dfe377e0eb51a5a1dd738b003f70c6587036a5fd4567ab81519c6867246650333c19a406c006c381ad0715a170a170e8b9205c5387f852fa2e1d18fe8b9a45d5831b9705e31ce084c045605652245d3084be0a0a6085c4465f029f80a820cc70807a97c0220007164717a366c0da00da706e3038681b3e0e0f18c60e058710ab65f502481da06cc08c0f1035225ad03d42e1d70d48b9205c982e286cde8a5f45c3a31fd17ac25fd45672dd6c19c48ce3433922f180ccc0ccf0669035f81b0e06b40637231c9170c865135230401452fa2e1d0b88b84f5b2fa81240ed0075a05cd2e06d632c05d00210897f5159e8b9f4220a338d1756083a0667813491b0e098e0639a14303af4100114be8b87463fad43409a8ad290864a256c12f42d200b468e0b97048880e05cd2c6584bfa8acf5702a338d0ce48bab06650333c19a406c006c381ad018dc8c7342e1219609254297d1ede8f5f478301e711e948526028e014286a26d49e14beb81b476ba3b691dbe876e4293014300a38e03608008b87440b22e69632cb9d21ad69a311add0f335c000f4682002232d08cc845604498816852fa29cd5b668d32469b234dd19940cd20335033cc0ce40d6a090185c2852fabb246a4e86704671233280ccc24e8468b92e88200214c1170e8c7f47ff813a86fb685ca05cb017e817ec05fc0323032380ff084f004ef0277c1e348f464799abb245da03527440b219c1115c0cca613b05304c2a213c013bc09df1be8a31fd191e0ef203e7379a8485a297d18feb7bc428b028b80a30077003dc0243c09100c86032203c9d1e76878657002b7745e3a8a6e1ba62dfb9bdd37b69772878c820022e1d151605465ecd37b257b0876a8343243f8687cbb9478b4bd3c52fc13515180269e170eaea1054b068ad15948ba26db70cf306c5ae7682c8ad428298231fd09d404f004ef0277c6f328c8f077901f380fe02ee51e2f379543dc03e88224edb866f2687706e730a5f45c3a31fd6f0c85fc0647081251e668f46478d2bb2414cc0a6a5bd107be17a636ee852fa19840a2037781b94377d902909f687eb3776852fa2e1d18fe851018e7a08d852fa1441bafc1001170eb75c4545815180f700fa20565234fd19940d8b08f7b6e185c32170916e4dc9e1ad68d6e46650333c0d640d8e69db0cce48092f25852fa1984419ec65a0f7cdcf60800b7544567a35ad15360cca17028816820022e1d159e8ace454d82a68102c8ab7173506644665a334d199406660335034fc0d640d63035c02b3d0b848a9717388b769b4e0a5f9b2ea31ac6dee37386de30ef7678109971b9ab3c084c70b9f852fa2e1d1ffe0b9605c5817201f9ea0494537014e0378e1bc956b68bdf9b8fb72685b992568cd18dbe0121490b905c32238c165cbd7e0cec8cef46650333c1b160d6708f79dd09b8824e98679a19f11994066a035901b2023de170a121686764677233280ccc0cf306a981ab0122e85925eab090b4239024290cec8cee46650199819e60d5303560245d0b244142170c9b56665b19ae14bf0b271b78a265c67808b8745c5b64e852fadbb913b6be1e14beb68e429c20498713a38a91b3606d0038b01c398f7c1709666e19da10dc0866102d040045c3a2a2c0a8c07b80da88aca85df0b9a852fa13b04cdc1a196da6343e1634194c24a1351835590cca0667833cc1b160d675d490c7f432422dc927046c245cd4297d0c020a3e136f0400474f83bc80f9c2e6f47d921ac910dc08662ba70e564439071c873b221c874b410016d60076603b401d680ec0076247632589410c6da9a6d5c88721f2704004439058940860077403ee01f681f5c881643322333919940ccf0359033d81b1cba920f7488721d7d05106cdf17a41b8d06c246c3a362919940ccf0335033cc1ace0cf21b3a244f1b3b41f39b34c3c491e3c0f1a078b83c3c1cfcce020800890b43432343d0d108cca06678334819e60d67033c0b9bc6ce8b67644852234889e439d81d94d89614beb6720b850a5f45c32b9bc0cc20eb23381365f1f770b874639218e13b1e0ba318970e9f077901fc00fe80fee5737a3ec935dc3efe3d6a100634b4817a1d640ed34ce02049858f32e582d4063bc239a2cd142c80d301a55c297d197e06600533029a814dc352859e70400452fa2e1d1ffe20494537014e0224e9bc705cb017206c686f2608008a5f45c3a3ffc0b980e6e05c901da10fb8a0494537014e037929bc705efa35cd0d748d7646bba33280ccc0ccf0669033cc19ce0ce3033c080ec3cbe205a0ecc076803ae21c701d8c92504338219c919940cd206798362d97c41dd00fb40fae479f2d7e8bc0c3028dfcc297d10be2bab44630b4c424a4350d04d3a13511ea48f2b479f2b4801436051c03d921498afb41991199c8cca066781ac819ec0d8e6be705266be3067043392332819a40cf306c581ad00b1c2ea41f5d15f65757053046638fdf84358218c40b419c10ce48cca0669069b80d68170611345ef6121684664465a62386b9a893b048ba33cd0cf48cca033301ac81ac60b760b83090b4338219c96a508cca0669033cc0d680917449f05c182002242d14be8a734afb034c90d348cca0667833cc19de0917449b811580904882b102d0466492381128c744226cc95c13884d5c2e1d5b7218d5597b231c9133e85d6616f040056dc8c36c09a0899f44179927833b243f8677c100114beb52053e2857d86b268cca033b034981a64357f4539a238823de88164363225fc0ccc099b4ceda34ac09e8b6d208008a5f46950362c23de33134539a34cd0d34866606678349c19de357f4471023fc102c897f04cda13d0503c1001090488fa040b212c01336850013dd040045c3a33cd0cf48cf6466501998199e06760343034981a560cce03488d57931e6254f526a22efc0bbc04b0040b223e8090484f41417352330f50b8742682267d57ae89626a2f090b452fa31fd0a4c097b0add0d481133e8a3a051d81a1919940cf3068901a381a540d8b048ba26a80c90847c04e5232bc283494494a9e895e04cd02eed2a6c18404e7c297d18feb53105c3217090b601d6d493a8332824ac8d3222030a5f453319ab858d0b42c7d74297d095c051c1289231184f94d47852fc100108cc88cb4449adba8200a20e8106e13824f8a15f657af067043392332819a40d8b069b15a2888485c48669a13000cd406b8173515fb14bf0401441d097682da031393d7417405cd410050b8889a7426a2262c131447c618fc863e45e91257856522b3d177c2aee163ec67e181e058e18bd21150114ec62a69f209db69e10b5f054b02b990d488d4a4665019981ad606a05b7134c908f78d3a4232431fd170c85c242d810a5852fa2e1d1ffe067046712338d0ce4ad9f466501998199e0cd2054d035ac1a0e0d1706bd0343c0d4206b405cd2b6d8159c8b8642f2016c0133e84ce43010299c1434280612cf0d8b4665019c023243c790ed0843a0fb90786475f210e83dd410050b88b49a46cd81c18256415c7438a238ad1b3c0da2038101c301b9404d4486f82ecc08248608441f01558845c1005210012b209ca8571d0c2887144715ace1d1b3c0da20555818a01c240dca02ee2437c8f84389c688e8c4e18fd0fd707bf2a47836f0379c8eb415b10aaccb6e090c8a5f43202d10116a605ac02d7039880ea00f7f07cf03f8c1fd6064a064b81e3112963478442f8cdf8185c86165a2203ecd10e43b2e68e0b37848ec83b2d1f6685a6058d8449d02ac297d1e6489da1a2cad1a123b23443458d8fb38200acdf8185c861646050ce1d0e0c8d9b06e301bf01c4e04d44b8ba1078155e15ea0fc08b1a12f9a19c10ce48cca0669033cc1b1606b417522d10c66fc0c2e430b2d1101f6685a61d9705c446e30385cafecccd55b2447641d96b3801f6733bf442f8cd2123b210e11a0d0242d14be8c7f5a140cff114560516028c0b6905ba228310793a3ddd185c89da0226097cd17feb10a0800890b44690234c0e8c0e96473b2b6905ba205a603a021d31120c914b4be704004485a297d101e088604438111011140e4e0403039595b482dd1141882c6c0e42872c46172119113b40bff0671219981a0e0d1706a50a01909b8851c0c208966852fa2e1d18feb3e119e3a1728172c05fa05fb819181f0c07da56d20b3e05ba22831058d83ccd0fc28c2e430b227682e78aeb70713a3d191b3662a614be8b87463fa3ffc172e05cc064503e380b8c0b9203b421f715b482dd1058d816981e6c8fc744ed097cd49d88ce345370333c37928d7617bf2a4747b901f001eec8ebf458d81698224e8126548e840042432297d0c808a2b0519814681c9c0746077103dc80f800f8607c7019301e1cb36544a58cd351636337803ca2147013b4337e06172185917fe0c1219c4221ac10c6081643322333919940ccf068b0344c67208dc646e52366c1b4407060715908884d3a135112f4095b04dda26dd112c2531135733801d7f05c4484422e7d1c568bcf06d1037284d3c16982f4293b21c34870e46cd81b400e0c0712668105c44b85031f90c7cb33943832366c1b8c0e1a04d3a1351185c861645e7825a8181e0c12080d21084bb3410050b888f7659a10a6c10c2c870647072366c1b3c06f80713837881c4c056c456ba18f90aac0bce020922178085cccda0d2206942bab334707a72314c5a5297be18fd0f0e548f0706567c2366c1e9c8e272b2d283155150f7682e221b901c5409a7431f24ecc17a431aa59da924624a50cca35270a0f18d50d9b5725040045c3ab6d8338a04d05364899f8227301e83592c7a86b3c297d14cc0a6a08f7a57d81b1686c84665019a80cec067c35c70b1b5dcb053044efada48200a17110a900a9203d422b4d18a606fa49c10c7e858daf4c98f70a5f8559236786f74100112149b000909129365e93308435a233480ce4cbfe66040b1a0ae6aea485c32170916c649d619e68cca033802c68bc0c242d1214848442381138858d0cbdcbc0c1ad175244b345c3435b81b0ecb9a65d032f11971ad69836d236d91b6e8d9b036801b481c340e0f07191aac86cfa66bc88bcb6e4639c367d335e6a861b568dae46cd81b481b340716070f8403d7f5c100515ae92e3455f1002996a87768433a09a995a210e075b4cb045cd431fd0cc88cce46650333c1a640d5e035901b081b1c0c734639230ec187e064857de819602e042e1d18fe897e0317017802358a531432901878187c0651044b011d8497c100112168a5f42982ca5109d409df04ef01db11db6894b1921ac7d063f48ccf16dca2f5c19c60cf6034601ae14b30066a06698c8090a3c0917422c0231d09b4089316bb899b852fac929135e0c0f192e03b6d13ac327f04a5814c164f685ea16dca30b91c368d9e06e9813790a420ede57fb0eb68298229f8201ea06b09bd040045c3a31fd4e96325e13dd0be7409a0899f44bf012f817348d6b435c233280cd40cfa035f01b0819a60c73440b212c0105e04160625a19480ca2092f602f040059280b87829821840647e0c2b470d2386d1b360d9e06eb8374c139e853a09bd2fb602682267d0bac0963025f24eb852fa1db109d832434667833d82152c9061adc2db94fb931f4190f8eb68298214f0201e9883139f090b452fa2e1d18fea7dc53dd0be744f9c27ad0667898300d30069a0358036381734b1ac06b5a1ad914e68cca033301b0850040c73432429e89127c9fc2170eb21513dd0be744c1804d045cd212b81ad68cca4b152db945eb835ad0d6c8d6e52ad033280ccc0ccf033b035780d640d63067b036381214848458d60c1816e6c10015b9ab017444b0231d115c09c716c3081693ee2333c19ec10a918fa0c2313f2c2f6c4b20c1661216890a4cce2f5a967d06408539a57d81a64869a46650333c19e60cef35c70deb57fe2368817c60e1e5a170a5f451f0147816ce93b6170e8c7f45c5018b80c90a7ec46c5a36390d908cca0667819a80cec0cce33490c7f58d326ba817ac0c724639ac6fc0c5c0c3e03242362d1b1c8cca0667819d8199c6b8e170e8c7f4679a33d90cf88cca0667819a80d840d6e0364031c918e68c3e6333255a45ed2569829822918189e27de14be8c7f451f014780c908b67604d0b8757fb06ba8632c0b9a43100c7398c62d3198840c3d863181aac438b26bc187fc18800c90862e17350b8745ed02f585cd420fc25e41bf1621c37ea1b469117436901c200b888be661d504014243214c10c20317c470d2366c1b3406da06eb81049124c88be04c5197c861522f98d91cc5b461f2b0ee4615a30b91b360e0f430802fac1ba406d0106e2373d6d8410050a6085c44320238691c368d9b06cf036680db406e606eb837bc1bfc0706038b036e81ba60dee06fd01c6862303126189aa1840628404e044b5025ac23d6041245cfa7bdd13a68be6053b0296c42160c9e42be21959424e859e0ab104864298219010a740a4702920274d124c8c9e44c50262c16ee05611625040142e221901135c309849f0026f9193c896a04b58307816ee041245cfa158058941005624009ae184c226f9117c614e080284864298222fc08c004124493225a9845c10050a608a77029f026fd09c089ae44b5047ac0c206e361b360d9e070db0f9838c226b91b441ba20e0c8e0f43842366c0da006d206d5836d81b46c3be1c5e8e32436801b481b3e0db761df0706038b0403d877438691c3e8d9b0369036680db40dae0d51ad6982e2230ad185c8bcb05f58b9f8298229f9036c1005090c853043202291c0a480926464f2c00516ee3007042d99c7863fa1a190d108cca06690362c0d880c7346392317818be0648461da5988243214c10c808a5a052d824990db48db746cd81b481c340e320c318c2b820022e1d0950071e073d03b8c1dce077a077d01e0585b42f1c5cd442a519e68cf6467ba3328199e0cd20343034fc199c0d6e16db01341133eb07c05cd2bf3d2b8c197864f461083594c280485c16181616197a19e60680049f89178200219900d1c0816425f09cb8243214c11c348e1b46cd836780db406e606e982499135c0a47137f27ba5f3b0a4709c10dd246e9a366c1b3c0706070d8bf1d183630ae170ea7dc183d0c1f01734afcf12cf040053350b87820026745096095c614be8c7f5832816e84b1829ce600c249a1adc2db64fb9067603430267d5f10134212168a5f449502d88147e0a3a5af3090b424e024ec127c2fc40b81090b463fa1270122e892b02e0219685bb4bed93f8c17110c808c0a0303187f8485a297d18fe8fff0257014702b74301e44870c0f90bdc2db646b5a35bd19940cd2069301af0605a8692030121940aeac242d18fea7dc53f2abf8d199e068646872576d0d180cca03330194013768690069381250d75c297d0d0c0d1606990266d5da884e214e7090b46b5a35b919940ccf0359033d85d0e170212168a5f580b8b6d84fb8a7e54667afe58485a297d1ad68d6e46650333c1a640cf621090454137f04864298219010a440a4604932327916ee4e5a193c86060627816d832b48371284419011b76071604a322ddc64f4379d1bd68d9b06d101c181c3cbf1e1ad68d6e435c23328199e066a033b033d819a66b8e0a3c0b62125f1045430b21c1920b60d9b06d5ad69867b0420d3e2c242d14be8c7f53ee29ff4199e0648467b01a6814a49ed60b888d9a46d1a366c0da40e1a038402e7d0be80c0a185d040045c3a1a200d44099f4268217901064159a0b88ad0b42fa0b9f8485a297d18fe8b7b05b1016c02eee245e12168a5f463fa192116ce8cb204970a738485a297d18fe868646872343d0d108cca03330333c19a40d8b06af81a681ace06c40639a31c918760648432c032c80b808a7344970b678485a297d18fe86864687a1a214b308cca0667833484c108d62034d01b100c820c7343290194414e685c0449f0b7696e2040083a72f6e92f922d7c152c10521acd06700359074dc2334297d170e8a1e0485219d90cf08cca0669035ac0d1006a216db01341133e8acf456722eb9788c1001170eaf614545815180f9c0fa207d302b291a7e8cca06c5847bc88043bbc0fdcbd423d4a2b2a4be4909a5dab08df1677090a84958b67847182429166c909719dd0b620238059a820022a6c10562cda0fd8bb9614dcbcc218fcaced0c7d0a5f450f0bbcc5e3a2f3005c32170922d42f3e5788233280d0c2f16506f9b1b82002ba18102c9b1b489e2332819dc867846b58199819a42db6069d01a2174e4297d14cc0a6a08f7a9f141b168d8e46650333c1a7e0d6e5e2d0664466723328199e06b206c702e195d3c170a0cc88cd34665019a80d0c0d3f035c02e1d5b6c2dc004cfa2b390bc82e6a0800890b452fa31fd19e60d6b06c58b6d823de0b8642e12bbfc122e8b660497019210cb4bbde0800890b452fa31fd121c093e0d372329814e6a7c5034d2b9ac268410010d648d6746650333c0cc80d6b068781a845b6c0acf5760013411064205a0800ae68176b2b8685cde86b246b3a1ad119940ccf0669019900d4206721701081697590400854b2da5825719dd82dc0b7f866501a7855dc14c113be0f3344af0224c08cc932d09b9090b43322333919940ccf0338033d808cc910511970400468781a84133e8428159d090b42332232d1124b5e22f02932949e0211600a9863fe5c56081646672ba7d2f842e1d0d648d6746650333c0cc806a10d8482b3d152e2e6a12168c7f48f79a0786b726841199e5efe121690ad18ff04004485a297d170e8c7f4567a2b39156e042804cfa133914dc0bae02e122e1917348d6e4d080333c154c8d8e215b05ba122f040045c3a33cd19ec8cca066781a181a7e0cce06b7020595b6c0acf456722adc0850b81e23de2e73170d054e159f11ef089b85c285c3ab6d96dbc242d18fe85aa05ab0b7f84190333c0d422b3e5cb8ae1a16db235ad1adc8cca066781ac819ec0d8e08f787be45c34100112168c7f5726a16a816ac0b7f46b3a1ad1199e0cd20350819c8159e882e08cd0400452fa2e1d5c748a6e12fea44000ce08ce356cfa2b3919940ccf02a7020c81ad60d0f05cd21790267410015c6aad9f4417020c8bfbc100114be846652fea105814cc0a6a13e284d0833825df902ecb8985c0a8cca06b58362d709c242d5b6c8d6b46b72652119940ccf033801ac81b1c046648f79b718485a31fd0b540b5603f802dfd4ab6b6da08008b8748f7897f522000ce356cfa2b39199e0428055b8343c17348bae099d04004338034fc11968426159d053044ef0277c1e76ade81e4f0b8743322332d19a68cca0333019a81a7e0d5e03590358c0d700b8642e12b6d816ce8acf454d06bbc5cd410015bc2081656c32224c1a2e904c08cd04be04570232d2eda13920800adb6458d835ad0d708cca0335019c01a2c0cd30465ab6196dd4a0c459f0061656d0121b852fa19845b728a734aea0d6b8c3806f886d1a405969dcb3d4617412111214884e0417881685c3a1a181a7e04d045d70acf820b08168457081689eb0b8796db0acf8d6f8b9a96cb8b87856d8ae696158b87852fa29cd31202e1a135c4f821c4e8e2a46cd81b400e0cb3c20800867003430232d1096267e16be2cca59f02831030b240992f065cf2170e86704671a3328199e0d6b035082b3d0bdc05ec173505c4470d2386d1b360d9e0383038485aa62e7e170e895f026822e884dbc2e7d18140c520bb9095e044989b692fe0b5091b568dae46cd81b480e0c0716070f921b968d81fb16bac189059bc22c848bc12f840b4b5d0869c1fb96b34366cc51c38690e1c8d9b036801c180dc8b59e1ae68d774665033492bb410055ab6121a23b2b4a62bec11ef46c5a1b211994066a033b019f01dde07644cce0fcb8d87811a1119e845c045d043882094626512be266e0aa80c0a06292d1e844989bb8243214c10c808c0f029081511424021260dd7a849c189e092642970c9e8200a1219361e120102342233d4bfe249a1b348d9f46cd81b401c340e2f24372d271698a47655a4c366a575210d346cd81c582436870e436801b902192a8c009a9070646cd83869685c10050aa8096f1669056a8200a56682e2417400bb8895b49a904004485a23481d4c075608f7a362d35fc39da0b888640460501818173e8c5a064f2319863d4185951f030ba080285c4470d21c391b3606d006cd01c181be6056c456ba155015540b9f455f8412830b240f06174b33c320441d018140606106e061682332224c112c63a20e2c070e2205190709f12cd90b8905c446cd2368d4bd88d9b0369038681c4e0708030b231f959ae18fa0b888c7e431f2b2cd1be686d0038701859185c85e632fb04014864a1351096c085e082506405661a1c191c1e8d9b0368038681c4e0e2f030b230b918fc863e432a106982e22b2b11b360716165c238a91c5686d006d101c380df4431e18fc863e48408b2cd2bc0185a0b88856c56528ad782e22190118fcaca30c7d05c4437c0389c0ad88ad7463f218f90bb405e8173f0c520627908c84f9225fc11d4205a170e84ae0add0935113560ba233bb053047ff82c9c58d007fc073583aa81d56077e03e203e8c1fce07f807fda47bd2bec05a806c5a1b211994066a033b019f058d42c7c428a03b3d35c61eba1ffe0ecf48daa242935c60b1a023701eb91f8c8c530553831f91c4e871446cd836780e0007022b770fff15d58ecf87cd2c648298263bc1454ab1612168530463fab03d14560a2f028c01c981d16077007bf81f041f1607c842d40b05458a28a2a16208786941881859185c973c45ff8389d1b360706038b0486c204c0f774793a11304be6932d1375053045c3a28980a280ebe43d821e99584a2c29433b233b90cf08cca0333033481a540d6b069381a2031d82bd745cd21778177e14120800890a424222388d7fc2e1d0cc88ccb4669a33280ccc066a0343034981a5606b80c7602e690980099f42ef050482982217c558a8a2a075f210e03c3414c1170e8c7f55df22e580bf405fc073301cd01d4c0ea707c303f8c171605c807fb216a057e42ac55597828a80a280766478d23d6908701af815e20af18799c242d0a60885f0c7783c69548e8a26028a01d991ed68f5a4d7c0af790cc88cce46650333c0cec0cf6155b890a87ff8af5d17bc8d7346bba332819a46bce0800899f4268225fc0960205a1a2c8d174665019980cc80cf306771ae382e2219012ed40c7a465b95e1830b2a42c61743ffc2ee404d044dba2f792968345e0800890b55d9a234811a6075608f7a362d1994067604838e769595a217c57480e73078301ff82bec0ed34200210c1596436691b468d9b036901c20869c19010b502b8a473101cc80ea40ef307f581928565e15f6030b230b9571c2b9246cd8ad902fce1e321b340706084424a554dc414c114540ecb49f1878c82002242d56f284420443811101c6e0e4e07370acbc23de8d8b4363233280ccc0d16068f2a3782982190156ae8728074783b881f1c0c960afb0acbc56d68a2a075fa4f8c7874ada42fce3c3a0c2c8c2e55b22366c1b34a9aa080285c446e301be01c2e04d444d3a4b7015ae8bb305e78217820341822548e853045c3a31fd144c0a2a028a0acf90b9806180619018680ed08f1e47af21ed927c686644665a33280ccc0d260695827bd0998141208008b8748f7a57d81b168cca069301af856628952025502e3c2e7a1dba565a17e71d6f0e1a4c3daa2a89f18f16821a08168200a12190a60aaff446b8236c123e0490071b839ec1d5e091a0759a47bd2bec05a806c5a1b211994066a033b019f056228514073ba6b8c743c19010b782831030b230b92e788e27438a2366c1b3c0706038b01c081c14121b0bb502cfd19562dbe170e8c7f5534a17300c300c32030d039b80e700f8e07f581718172407fe42d40ab410cec8cee4677a33280ccc0ccf0332033cc1a540d2706718ab60506206164b9e2389d1b360706038b0486c204c0fc752f98f368298228980a28076843db23d79141498db09f10530555a01da10908890a5562a28a80a280f1e47af2aa1d55e4a0c40c2c973c4713a38ad1b360da2038301be89714242d0a608a2603b421ed9090888df023e091788e3a63bc0ed084004485a3ffc0908890a55438aa350cc88cce46650333c19b406700673034180d0c0d1606b9893511a260bde04178267d55220f5e4bb80237c122e893708daa231d16347e560a608514153d2a0c4922c14c135c60f5e428a0a0c454e4185a08008fff0679a33d919940ccf0343035cc49a88cce05ef020bc3226205a121689e704772259d092809ba44d5a2718463c14c135c60f5e428a047342e788e2746cd81c194d84121923dea7c50afb0362d0d8c8d8e46c7a1b21199406660667833480cd40670033b034580d3806a4068f034ac0d220d6e03450351c0cf82a3c42210124409240e3e039d216a054882831030b2a900b9e414c10a280e3a4d718e4a8713a366c0e0c0716208b04004485aa891110c0887118f0640430b230b918240bff02730a0181c8c8721460f83038181619b8193d0e1a43872366c0da0070606f9a9b882982a721543c8ef307f7a14514b54a83c1e0c0ed342002242d0a609ae30242224291ebe851107b7a23e808f81b0a102d05304513028a80a2805a80c510a540222e29f602002100553f28aa7091f8855408248826040b21d9135c60484447d0f4b94f383add53c4a74e121687064707a366c0da006f8070d038bc0c2c8c2e54e62a780122ea8f814f126b8c0908890a47a9a2c6888743b191634491e1216890e14e781d791d6ea9d345538855440901a1e03ae23ae9505c9f721d8c8b1a0c742627c23346b8c0908847c1e97040142b622b5d0aac92d61216a98b44870a6845372870646cd838681c4e061647efa16a02e788c7e4771295194db8fdf891c840182d40a6c40c2ca9b04844264a86cd43df9418c185921108e274715238ad1b3606d006d101c581b7c0dea037d04b89252611d6208b0ef307f7a16a052de061646172a60021108e274715a366c1b440d9a037d0a4bc0fc092e254b923b2d0b7c18e84ff908cb8485a245d124e2968477983fbd0b50296f030b230b952fa870646cd8389d4b6442211c4e8e2b46cd836881b3406fa149781f8121d412e248ec81e311634665a0e1c86d00715031f918a607ac4d718ecb82432190151a4292842d40a4b11466051a07710325852b4870e4368038a94a941859185c8c1205ff8a5390e0c8d9b0713831f918a60f4e4d718ebf88442389d0e288e2b46cd836781b440d9a037801c301b9406fa149781ef121d4293c078728535407c17115212079444d50302c205c0b9f43cf21798179e09ca4284025ec7b141711154e0c0a452f2831030b25cf1314a389e0c808f9207830a3d80c2c8c2e45ff8a4611c1e86d00717832790c0c0c0e07e5297cc3ce444090e2c8e2f46cd81b401b3e28f91412aa4041f9490ea148481e71181c0c0b41b90b87542a09f71089c0adb04dda2ba9174c4c0a170ea80e502402ee80f388b9a44af822584ddc4764869c181818148372090c85304320238691c368e1e46cd836781b4406da06ed81c581bbc071a06f582499193ca8dd429f03b4d33809ae3097d23d7d0c0c814e0a608ed34d71824291ebe846e0523031580a8889f7452b89e6832021930192428ac545e03c18504c8e1a43872366c0da00d9a038301b9023b209a7426a2a1b9080285c4425b025b88f3c17110b5028310c7781859185c8c1a0b9e2389d1c568d9b06d101c180df40b9f45d9056c8200a14c10b8885bc0c510a09550fe853e1441216a0506206164617230682e788e27438a238ad1b360d9e06d10376c0e0c0716036c037780e040e0a037d05da84bde0b9f48130a07016de0bb205d9827980b44856c44fb01070479410011216a8221da7285d04d50a1b00f38a8264243214c11c348e1e46cd836880db40deb0493214b80a88852107afa6b8c769c16a05062061646090307c2e788e2746cd81c180e2c1026140e01e451e4c897b1395064044d78a13c1fbe85a808e68a0c40c2c8cbb509910ea02270162815d694ec329b071646cd83869413414c10b888fdf42d40a07050620616460d05cf11c4e871447152366c1b3c06d006ed81c181bbc06f206f5027982ed40b9f42a2217401494a7d649a9107409caa4300dcb42e1d12f615ba04cda278c174c050442ef0b9a860f0616875ba10011216848444852237809280816442508c78633818f91c4e871447152366c1b3c06d0038301c300e1c121b061724ec0304417110e2c8e2f46cd81b401c340e0f08360c2e82002242d110c044413750a5f463fa34cc1b0c27b614e70b8746c5a363919940ccf0343035b84fb8899f42682391912fc4c0e12be1342170e8c7f4328830ed2aec31fd0c908d8b466501af80d840c4b18e704d044af81001170e84d044cfa257812fc04be4f8d0cce0687835b809a0895f4f8905a8212504004200a256c12bc04fc440b211e00842104a08008b8742682267d12bc095f0260025fc4afc2e6a2b50297e170ea58b17350b2713b8296404ef427bb471d81cf1283c1d393dbc2e1d0d64a5701acf0f9a4f5b0cb218e5133f122f090b452fa31fd127c0a530ade85c08303065682002242d170ea79d53088267d4c188bc704430221c4e2c31ca14be8c7f4324214a8147c29ce0800890b45c3a31fd4b300b9a42682267d1ad686b646b7212b8199406660667819d80d840d0b068f0363818e48c73530fa1878165e06484485032c8195e0c5e12f2a221c0888080b0273098785c3a2e5c0b980e6e03ab02e484b30255a0268212b92f2c1001170e8c7f536289d2d172e06180619839b80eac05c605c90763d4b3006c246c32361d09a0899f466501998199e066406798336c1a0e06ac067181a681ace2663533302d8816be0816444f0212c463c100112168a5f45c3a31fd4e3a88130469011a811ac08071389a1b091b0c86c446650199819a40d6b06c58365c1a0e0d27069d01ab00d1006a202682267d4e280b3642cd22eb80b600b5f05cd2259d0c90855142f202f1c0bc404f845672298816f632da0800890b5388a2218110e08061389a361d199e9502187e65fa18e68c3f4d1f0b87535809c211994068603610267d18e48bc74caf0c7f4332033cc1aa60d6b06c589b884dfc0c7353639aad820022e1d1b0c8d87436221998199e0cd2066d81ab019c6068802682267d4dcc081642608212c4c840b9a461f82eb8166e9f95118f04004417820c80b242cce0800890b452fa2e1d18fe8b6202d80245d0c908a531363a36191b0e86c443330333c19a40d2e034d01a2014e684d044cfa148112c404b012b88b9a8639218b932bc297d18fe8eff0c5121a191a1c8d0f4344233280ccc0ccf06690362c1a5c069a06b381b1018e48c73430f018853384100112168a5f45c3a31fd15160a8f07d302028171c268f4361236191b0e86c4466501998199e0cd206798362c1a0e06ac034d01a2009a08967431082cd91664892b04f5816c13224297d18fe8c724639a18780c42267c04b3813410d0c8d0e4687a33280ccc0ccf06c5834b80d340d674ce10a5f463fa34191a0e8684466501998199e0d8b0699835981a5e064846590196014e685c045b1052085d70258c0acc8428102d04004417820c859b4100112168a5f42e0216691664841804b3a11d013d60917449f0a738485a297d170e8c7f4639a987d187e061e031082d8817348d6b46b723328199e06960699033d81b1c6412122e99010c91090b45c3a2d7c4c3e86c246c321b111b149abb46650199819a4066a02c50199019e60d4606b58339c1a9406ac0344033c833380adb05cd2134112c40c3f05d702ea812c60b37457521250475c2e1d18fe8c724639a30fc0c3c0b9a46b5a35b919940ccf03590363821b017020d10a6084669018780d8831ce170e899f52c5a2f1cd21c31fd0d0c86884665033481b1606c40324218b863941140116e104a163681da0db490c106db236dd0da006d20707838c92f7c38c890dc2c6892842d7c0b182e1a163668ce2052486e0dcc0dd730dd0d9a46d1a366c0da40e1a0384040a46174100112168a5f45c3a31fd4b3004d044cfa25784b7c8cca069901ac80d841d8f0639231cd1734861e035b235b90d7086660667819a80d020cf606c70334c0c908816465901960109c084b0539a1701127e092e122f040045c3a31fd0cc80d6206b58205917348428030c030cc190e1d8f46c32361d0d88866606678334819ce0d3a03560359c0d44259b52d10154516362b3a12168b5f05c3217014994858a04870b76859922cd916c423ae170e868643442332819a40d6b03620763c5cd430fc12be0c73504984d0851f064892ba0400820022e1d0cec06860d6ca95840908890a426822e69109c082f035c220590cd4334e0d0c86884665033480cc80cf3033c199c82682267d12bc04c1102d0cca0667835ac1a1e0d8705cd295784cfc30fc18e686c246c5233280cd406640679a4e185c3a1b0835b28bc718e505c045cd26bb035942e1d4a468cca033b01b083b1e0b9a46b721ae1199e066a4a4d0b8747ff99128200294fd19940664067981a38102c999c4457033bd13968ccf04d90338c463c10010ce006760485211c04a6208164cce222b80cf488c74333026c81a3c272e12168a5f4665a33390ccc0ccf068f033d8122e8458029409ce867b0334ccce4837c48bc2e1d0cc80cf306b58667117348cf24ec7a19a86c5435891ac68cca0333019d81996067a333908e32e350b87526a233280cc80cf306b58667117348678503c97d48dd185c4820022e1d12a4095303b803bc81dee0eff03ad23c191ddc899e43432343d0d108cca0667833481ace067803620242918e68470030f02cbc34dc1702220080de102c9a4218e704701215090b452fa33cc0d1c0917429401160273433c8cce431fd1b160d97065b0648876b039fc94a4333c6674297d1e2c8a1e0ec9066619f70a520c910fff3245061009d10c1b031a0bd38665019980cec0ceb35b518aa0d6e87908361236191994066606a98339c0d58203e0475859a8485a2e1d127405ba0242233c90cd40d8a0ec7818e118e685de0c650abe0825092642db0c9e8200a17110974083a11740b9f8200a2bcd0af8883702b521610160c08fe128d040142982171113be0521124ca255809580ef6077d81e0844fa137a090c864051ab08d98492085ac02d701f400fec83ee080285c45202091a115240a9303a503ea81036223452188114808a8231312382366c0e2c100f10242386d0e1c8d9e036801b601bf40e0a036a037cc46e4056a4220223cd18e414c10b7806fc03820386815e6a04846630b6e8200a12190a6085bc1217a235c11b407580206024684862244f42a08289c0a28225e5024211480e1c86d0036a037cc1c0e044005a9056c8298227dd09f48972025a0910d1b360e1a038808121198e0cc60c5905c4438301c58173e900f1024248fc1c36870e46cf01b401bf40e0a036a08da40af8855e0229230b8377289ec6ef410050a6085c443202903040908cc702a084c0041e08c2f061b018700f000fa707f983ff947642418437728e9d1b3608a7309b04015208227d9097004124479a36691b3636be0b888640461b018704fbc10051c348e1b46cd836781b340dd30dc784128200a14c1081c081e040b88fd10a820514102421c390da00df30703816f0157c0b5215a7053051d00812118548cc7029e02a1c198c23e50807a1c591b3606f8055f084c8569c297d0b8886404617830d80c38078007d383fcc1fa68ffe42d208ec8129623d246fda8ed40da00ddf13ef04014243216f0477886ee46ef2377d1b360d9e036801b681b760df207058249916dc0af3455f022f81614056a442b0946852fa27d909680f1f450f8276c47503b4a1bf686d006d908f3852fa1150474e09f6425a03b4935ba0f1f44a50276c08708e920ddca1ca46cd86e684fba27d908dc095b4373048642e2219011c348e1b4387238791b360d9e0368036881b3406da03730376c1bfc0706038b01b601ba60dde06fd038281be60deb11c0230d80c3809f74479a1150126615f208028530480788db514ee0abe02b5210a8090ca0d81066a2c4908a804a1124d064042de02bd915e6845446cf053042a228480157c847a0c8085bc06550b6e82e2219010b7805fe05ff0326819261aa7470da36781ba60dfa0705026fd15e6845416dd04014243217110c808b27119d2173817f605fe05ff032680ea81aa7470d2386d1b360d9e06cd01b681bfc0dd304dfa229c08a80412449322af8117c2c3e080285c45149a1148114e0454114a88c2915240a9307d5020784626232a437c283906f9c15a915a6a31b46cd81c58201e2048470da1c391b3c06d006ef037e80da88c62096827ea1b4e06ee037e0110115e684b402ce02ce84fd414c10a820a27102421c390da006d406f9811002b5414c145b2854002a0829d8144e2048470d2386d0e1c8d9b06cf01b401b3406da06dd81c181c260716070901c680da80df31029883781fbc040142e221901193c8b9f5173a10380880055e0ad50401424321049124c8401432023068157e056a442b010a810ae0946432e0bd387ef01005090c86405151a38691c368e1e46cd836781b440d9a036d01b880dcc0dfe03830384c0e2c0dd306ef01c681b7e0deb08078814c193ca2ba0209224994318841e0802848642e2216f011ae08da02070123809f48972025a02e7d1834094f4557055e15a7053043202151130f00cba02960264c0abc2f4e40908c2a4807a1c591c5e871846cd81b401b440dd2070781ba106c42e7d179c2b4e0fa007f642050486429821901451085ac03a901f400fec20404663815050d941005090ca2341120a235c11b4075802060103844bc227746e92374d1b360d9e038b0386d0704138112e4226e46cd81bb81c3409f746152315906e417110dcc0706038b084cc173e900f061528105247e0e1b46cf015781bbc0ad342ce09f78298217110a8005410513881211c348e1b43872387d1b360d9e036801b480dcc070606e981b501be60dae04dfa1381135c897205cfa15780ad48440445d88ce8200a14c1441e222d42a0881211c348e1b46cd836781b340dd30dcc84128200a171115260faa1049261f12f461bf20802a2220270212e008248d9a46cfa366c0da00e1a06e7a14c8200a17110c808dd246e9a1ba91b360d9e0368036680e2c0e1b06ef8104940908478025c0403d186c27ea0802881e10f7087e841e02048470da49500a608e1a46cd836680db406e606ff01c180e2c0e3608078854514ee85f60a608541053b0812135420e1a470da366c1b3c06e603830374d0c9c14c10b888640461b0187043ae8541053b081211c348e1b43872366c1b3c06d003730375c1ba60df304dfa2af8135c98790ad521c510e3a366c0dcc21ca04fba85311ba68dd646cf01b481be406fe43770ddf50a621b4037541bb8437a27de1c36870e46cf01b401bbc0dfa06f9886ec4fbc1be00df82155459d057c8485219d90cf08cca0669035ac0d1063560a60a10210a922a1c14ee20484d50838691c36870e46cd836780da006da0373037f80e000706038b038d80db006e106e981c080e3406e406f988534431407aa50c9084cd06ac1005090c88a7022a01049124c84a00250a17f8200a1219154e217d4453811500824892642500128442d2a0d8055f0b128200a12190b88864044dfa1381408289ae42da02da8193c8926430802ddc09400b12505c82af8173e897308250401424321901114e04540209223c8124c84a0025082c98157c0b1242b522c392f648c1e0579032790c541686080292dc42160ad390a58f56832028105413e05b4193d11d924a5208e137f213207e5a2a9c41e0040143202812135420e1a470da1c391b360d9e036801c580e340df3102984b7115a68c9e42160827d114e104a42601712420e20f0425909bf4270226b912e440aa0b782048438721b401c0e2d4a08a8126a0c8088f3422a01381413e09f32b9d210b0479a1148200a121930e288a7022a01049124ca0d8045f01288589412190a60864042de0842c124c8b6e452b832a8bf34190108a805b6104f8c9e8243214c10c80a0f01057a0488243219010b5805ae07e721eb1154e0af3437e237e90dfc8d9b06cf01b480dcc0706070d83759072c403d0e2c8e2f438c2366c0da00da206e9038681c1e06e8106c0c2a86cd81b400e2c070e0807a04888090d6e84b90315c2ee417110c808c1e060d987f82e22306c0c2082ce080289bf427028335135c84b837190d6b4daa0d6e8200a17110c288e1a470da366c1b3c0d9a03730375c0e0c0dd304dfa1381135c8972025c0274d173e89920825048642e22128009420b1242f4065e84d702e7d12e4137a16961f621c348e1b470f2366c1b3c0da2036d01c580e340deb102981511193c852e104fa1150493461e041328d9e06e70374cd85c21bc40b414c10c8086f4070d815111976185221361a22080285c442a402a4c57b462144d746d5837448cee4677a19e119e486660667833480cd40d7e06b381a881b140b864567a31cd0ca20bab18972078173f0cd20d11058e060d8c2a888002b3939ce2b3e0802848644458223809240e7204dfa403d212a374a0e2c8d9b0200a369c1b8c0dd2026921351363a04e0442b8229c220c812c763419c10ce48cca0669033cc0d6811e50b8513661c35085f40950872409305b426cb06ee46ef2366c1b3c0d9a06e386a8c26a421c816361b51406f0c0f02c80c2e8485a297d08cc846444eb9b3d82c802a9c181e5e4a170e8c7f461985928200224293fe4082b08c90400452fa2e1d1ffe1d6b4f3e02b29177c1fd5420107fb0403286704671a19c932988cca0667833480a200a1e034f0362c1aec06b405efa2e190b848b8b02e31c2582002242d14bea00d45358232d08cc882b04490245d126e049e2f1d1b1b4665033780d3c2005023227fc93ff465a60800890b441582248121489174677a333c1ace05c245b98abb852fa7fc919de8ccf06b387be50b8489d73fdb090b44852121111bc0937122f1f2f121704004485a297d19e6867a4665019980ce0067603590337c1a7c05c24feba29ac13ae090a4242220ac12741f2e08c908cb457f0abb8f7507f4519e69f722ed70400452fa2e1d1ffe1f9305c321ac91acc8d67435a233280ccc0ccf06690199019d40d2a06c58336c1af40d920677835d80ce411530fd8a29ac0a2008cb45efa1098171e205a0800890b452fa2e1d18fe8fff0f52a242909088953025503bdc1dfe080e05c78443917be8532029a02768180e1f950232224dc08fc8504431b03178d2c4242d0928227a0800890b45c3a7d183eae994c0dab06c6d09c21f1c466503bdc1dfe080e05c7833781b161f240fbc81191092c089e466da199819dc0d663579090b4fa522438125608b64485244dcd924100114be8b8747ff833cd0cf48cf64fa2233280ccc0ccf04eb833680ce006760359035cc1a7c0cce0465a1709084c1f2d440b21440143c0b8f17bf090b452fa2e1d3e8c194c0dab07c71171e0eda44eb8232d08cc84960485a787c122e849e0b850a5f450f1f1782002242d14be8cf3433d233d9199406660667833680ce0067603590337c1a7c0cce02e127cb514d608cb42130127815fc22da0800890b452fa7c711214880e049582aed15fc493612168a5f44ed0480c1196846642e121258f0fc100114be88164f7a2109890e4100112168a5f45c3a3ffc14d60510050d868cc3df28ccf033a033bc1aec0bdf45c581718171e0816442781098120c88cb4495819c10ce488ee4665033483ada5de219c60d6721f10486449321178ecdc100112169ea5440b233b9084c066602322336c092c227a14be8b8747ff87b590ce08ce343392653119940ccf066901440143c0d76035a02f7d170c85c245c581718d49c100112168a5f47ff87abd0cec8cef433c233c919940ccf0669019a819e6069e06b58359c1aee0d8a05c3217090b641a5f48a80245d14d60b73055da20383d640bdf4ec781fb0d2a4110522c2104a13166cd2170e8b8b02e31e9282002297d170e9ea245c787a9514d61a330465a109840b4100136ac1b87090904004f4706d580908884f040b23bdc1dfe1e9243592359d19940ccf0679835d822a67966170c85c24d49a3328d01c100114be8fff053581440143c1a330465a119917be8426044b835cd102c9e1f066503bdc1dfe6a5608008a5f45c3a1748158c1d8b0f1ca2a580a981e534359235991ace8cca03330333c0cc80cf30673833bc1aec11530f2c820593cbe8a6b0465a1199112e787e0800890b44852121135c6084a315b0b8747ff83bdc1dfe0b930d2d0bdf82002242d14be8b8642e122b8c0b6404664232229ac13ae049e0dab0245d19e6867a4665019980cec0cdf024222128102c88b6477b83bfc9ec4100112168a5f4ed78782d13b41a330465a1199112c1e1f05c32170921ea849e0679a19e919940666033b01a7019d60aa64597024191094455e0800890b452fa2e1d1ffe06b246b3a3328199e0cf30677835d8122e9153022b024dc102c848445c9814405efc100112168a5f45c3a778514d60510050f068cc119684664ef5877cd1acc8d6743330333c19b611b3444f22e4c09280816442509068485a2e190b848496087aa227919e68cca19b50cee4677a1998199e0cdb069d0359c113c8aa645b10b86820026d583b988cca067987718102c8ef7077f8773919dc8cef43330333c1a740d67055322e193ada170a12149c1c09090676034e01ac812148aa645970b8682002242d3b7a090a4242223dc10940917424a04648485a33b919de866606678336c1a740d67055322e1916c40917444f011582324100112168a5f420101060105c04664232229ac13ae090a433b233bd19940ccf066f0359c0b84849e057d08b68243214c10b888d9a036d0375c0e0c092648f582e7d14b4060e13a70b87463fa1860186418e20800890b452fa2e1d0ce08ce24671a19c932988cca03330333c19a40510050b8287819d40d3a067781ad023668b8642e12172017241d6d0d4982a9935c204023a0f0b6202d81a6e82002242d14be8ace4567a2acc0a941cd90ea3074851534054e0ea5a19c119c48ce343392653119940666066783348143606640673833bc0d68081645c32213c120c892b11dd0a5f4e73a29ac13b41b5637030400452fa2a580a981d360e73a29ac36ac1ba2440b233bd084c0ccf02322359c15c62e1a08008a5f43382338919c686724ca6233280ccc0ccf06690286c0cc80ce7067781ad0102c8b864427816c811dc241a08008a5f4e72874150ce08ce343392653119940ccf0669029ac142e06640675033bc0d6805c24e8582059393a084f120d04004485a100808300906449d047e82002297d39ce8a6b04ed0275c36ac1b3c4db806e8919940cee4677a1a780ccc0ccf066d834e81ace0b8642e126e1839da840215770400440b22a99084c0b62044f04648200268cce6dc100114be8cf3467b23328199e06700d9e2333814d608cb4ddb046682002242d14be8b8747ff812a012a604aa071f039ec1dc40ee6077983bdc0ef8077e477f81e000808080e05c782e4c385e1c7245358285c14361c830e57233cd0cf48cca0333019c00d3806b206758232d154c8b8642e122cb8093c455e12169c964e4ea1ac91acc86b446650199819a4069e069d019c835c288cb42380245d11642aee170c85c24597043d5154c8ce243330d3a8485a241939180b8642e1243d51274067048aba33286754242d0d6486b446650334819d406720465a24dc23f4242d152c1bca4359235990d688cca03330334819e60ce703390232d08cc8897048ba23b8bd14297d0a60994c04852121138c20ed74e0fa277c38b81bca4e1201ac91db48cca04eb833cc8874297d24a009da0d9e261088874100514be853044d78277c383e9a5a0de523c190d648cc705f18332819e60d2a0d93044390ed4853204eb828a81db4860e04c5870c417a68e134385238591b360d9e0368037181c3406ce06e7038b81bb4100b42692185112d4195608250c5b031a1bcb833b233bd19940ccf067981a781b160d6705c321709226e2aee121484844dfc0704515bc1b3c4665033cc3832866606b31b198485a336c1a740aa642380245d113c093708c905304775a6968152c1bca478323bb90d648cc70665033cc364c076a45f7861a10b888e1a470da366c1b3c0706070902e7d12d606280bb90a5f42982171118fe864045ff8302c181e0c0e05cfa3bad0e0c8e0f4d2d0366c0da00f064713838bc198e0c9e465706f290d648d6646650199819e60d2a06c583648364c110e432421da90a64053405b182fbc14540ca7461d031ed18b60c6702820edf8d4405c2858d86f090cc88cce46650333c19ec46d608009bb54677a19e1199e0cd2067181a8811968466456722b3d084c6e0a1214848448e62338d199e06a137430e1a470da1c391b360d9e03680376c1bbc0e2a04fba31ed0c68279a372c2e7e373e0ace4dc58acf869fa1a8519940ccf06798359cd8cc12e0270422fc1324274e0e0c8e0f46cd81b401c340e2f08078c2b825c0229c2704274d117e104a0800890a424221060109e205a08008afe055b01191105c205a0800890b42a702a5c102c884f02130121108c88cee4677a1998199e0cdb06b382279092c2e1a36c40b1b0ca606d5836788cca066f0100136a21b4d056722b3d12148ab72491058c0dab06c251a7e86a1435123328199e0cd206798359c0cf06c660cc88cce46650333c19ec6c6e0d42914a06678359c2e14100112168cef433c2333c19a40d6703510170935be0ace4567a2adc102c882e02322127845b419d80d380d3f035902429159e8b8645971ae18298217110c808c0b060702e7d0e0c8e0f46cd81b401bce0e2f08078420864f4469022a6978c0b8505c44615a30a9201e8beb30fd061018570452060784e0833b01ac835782e1a08028d9a03730375c082484d62bbf06e606eb813584e9412190a6084a604a7092684d709bf846f0917820021630d1cc14c11b5686d646cd836880e2c0deb35e308de047d08168665019d848546be014be84ec025717d4834321a2119940cd20332033cc0cf06b8e201e15121b3636ae35be2dda0d649a9046650d6b827909ee8361236291994066a0332033cc19e4090a4c6d848482002106055342c580ab42b3a14be8510050f8eb7823f048482002297d0cec0d06034302429133e899e44179abd82002297d1b168d8e436423328199e066a033b034180d0c0cce033e024290908899f44cf220bc31b604ec12cf113c0b8506c24d4c0d87863fa2d7c170c86b246b3a3328199e0d8b06c3831c918e6862e030f064888079045838321c211b3606d2283105c4432022fe817f630aa0802887b2b2f0d9a46cfa368d1b3606d00369038681c5e0708204d0cca06678359c170c85c242d902d8cd3741438625c1001170e86b246b3a3328199e066403509a3c8485a69d8170c86b246b3a1ad119940ccf0669033cc0d3c06a1033902b3915768b73057f062ac48bc16c816c61a6e4665019c01a7e1a6a45718acf8485a31fd19e60d8b2157090b452fa119908c889d7024f0245d21d4867a45b901998c124242d08cc88cb444b8127848bc39781dde695e194e19220e9c1a1007cd0297d170e9a404535868b017348bd60d2482b39159e854c349119f018ff040045c3a2adc178c081646392199119941b0a08008b874d1984400346a0b9a45eb02b39159e8ab702a60816854b82f68567c1991199c8cca0667819c00d640cf621f30a9733eb040045c3a2d7c152c10a045c322a3815b686b246650d46852fa3d7d0a203aee08028640460f840dd193c87064384232ac0ca80d9b036901c041b4619d40825090b463fa35ad1adc8cca066781ac819ec0d8e05c3217090b640b6321570400433b034fc0d640484456524f60170c85c24427844f11576867a43330d3e852fa31fd0cc20bda0567a34fd0d4286a246650333c19a40d8b06b381b10170c85c2463922d8c86c467810b4c0b4b1da70fbb45a707628cea87d88c828a5f84ed8a5f87ff81a181ae6099b44cfa25885ef416983b2410050838083b0b450b8746c5a363919940ccf0343035b8338a2e6a16360b1a1f5d065e450704ca82f718f582261831858d0fbf858d0f138c260e1a852fa19840a700ed343e401ff81fec5e8632f64f620b8887164717a366c0da00e1a0707840a830b4367d2e68403e14cc0a6a029c047bd2bec0d8b4364233280cd40676033e199c83592359d19940ccf0332033cc19de04004485a242909088470047198d7852fa6611197e06600533029a814dc11ef46c5a1b211994066a0338019d80cf804664c4f8225cc7442e190d649968498aa332808ac5e2e0c42259e0bb02e7e14b4274e0800890b435921ad119940cd20332033cc0ce404664465a1128112e08b204578245d0ee007b8102d176e19df090b452fa1ac90d688d6a4665033480cd40cf30339034dc08cc8897048ba3af90f0c8a1e26150b4e3197040142982190110ae042a0bdaa13a114b6186309ad1900170f06724bbd83348b28c2d7824d4100112168d6b46b721ae119940ccf0335019c019ec0cd30465a245d08ac205a080285c4458f02b4d08581164420e01578164c0b9f42ec05a085b9822c80b8292cd08c90a9f106d0d9b1c4f045a047b960184bf8816852fa62a01d6e8a1b1e17068606b985f5017bc134212168b87466b833cc1ad6091745cd2116811ee055c026088538427099f85cd22f791ad68cca1ae70a5f451d0237c14e6848244f7227fc279433b90ccc349e0a3826de122e864842900294c539c62bc2a94242d0ce08ce246650199819e60d4a048ba2b9d092c15ca12c4134211be5e0a12c418ec44cda27f8279414c1145411cd23b30b8744b1027bd174613420800890b463fa19212bec0d8b4364220591994066a0338019f030a4232e0800890b44710237c102c88f7122f0b874c1e84d082002242d102c88ee4427024a8092809ba31330e8b03dc03af926148d32434d234d919940ccf06690199019de067204852473024244e347e541c71169c39ce12168a5f463fa44dc0b640b63048ba192114a608f7127f0bae02e904d08232212504774225c2324626c52fc1c5881bc297d14340a1e1d770d9b038301c5888141001170e89533119040044038112822a63b1a143e0a1e1da70b8744cfa266d174c259e0838104a14be89db1e2f0a5f44ed876a86b5219a869bc232d115e5ef208008b8744a90266c3b542bcd15ec8b6a1155061002c70c2a8376236787174307c0c1c0c9e45cfa5660717c5e4457b4366c6cd410490c205ed60a608c1f052d818510a888e1e46d10deb82c7057c86cd81c1891fc13584e7c1be11b360706038b0403c91fc184030a44cac70dc100108cc842211950c0e193d0530432021c191c1c8e0f46cd836780da00dd20376038bc27c00c9e460f95d187ff8fdb84b50412822b091787ff83add0ec485f81d9f0d9a08250d9b1baf0fff06b981b080be031be08008816443b21991199419b2199433ce170e8baa2bb90400422518238bea17f482002242d115e08b2040b25f85122e84b0054f8239841b45748bf3c242d14be851c025705f4c24a088ca443105f9d199695f64333024ec19be22da112e18060c0ea22bc102c976c2f7904004485a31fd262a12ab0465a245d0ce08b730665017050cc8068006a78362c0ae00b63040b2160515fe86484427832cc9f24242d170e88620bf3a118819969315095581998122e8d3e035402dcc0b828570263104664ae804d083680dda85ed8b9a878f25f94bf2422cc27fa141146651595878322d383ad43fb9169c3b2a1f568b4e0ec112a3080109e613ef17701e6d0f474b46a25ec3db41001170e97bc43382338d19940ccf0332035ac1a1e081645cd212c02f822e1e0ce08ce24665019981a240d172f850b8747ff810e011968ce346678343c1aec04d044cda2efc5ef426ac4db41341177e266e1b1c47be2704372a11ce24be0800890b42332232d08940897045910158200a10a810ae274e08028530432021840183c09ae064f216d00a4813e049b281379106e25de08701d921b361c1a212a403e126e241a14be8a6e089011ef82002242d0d6486b44665033480cc80cf3033902059122e889208cd057c4617237e91b3c386e0b848906497c8d678200219901b16081648f781128170c92cd08cd10951c4f0897125f04664465a11289e0433281b1647be0c204e8e0ce4928f066901ad02e1424fd14a6192214be89db04ed0784878d212b87ad43c79095c3d7a212c2e1a209a1a3a2ba419c2209e2e1a0b8886404314031388104242d14be85c4463fa5ccc2e1c8a2b028b028b8145e051807bf83e2c190c173c4713a38ad1b360da2075f21c181b9404d44864a256c12f404c605e7826280f608b9f479da285c0ba0096e04e521e990d1c8cca069301af8188e27be0c808c7e431f24221189c0cb70707a32790da038be0b8886404b91a5c280c7c9088465b817980e0c8e0e46cd836781b8c0e260864a131863545c5d1c568da206e50432513140a5f44ed0275c3c8c20d9121494c219ad0c7e48442314c0c50070646cd81b801b8c04bc09a90640423085c052e088e274715a366c1b440d9a0383160e831f24221196e58362df0870646cd81b801b8c0e27026a231f918a657ae0b8890884713a1c511c548e2b46cd836780da00da2036d037980e2c06d80381036f81bd4070e06e501be809a890c9486f8256c12f404c605e782628173e862804b702ecc176e0c2e4589830782c24168d0b5b0100112168a5f432024758193c8c9f0b5f05aa9110c0887038e21c851ccc0e4b439222329142e051c2b6f0a5f474b21d311d4c0740473b21d112d223a1a12168c7f42d502d580f308fb247dfa3b290b4c087205bfa4b3492842e1d0c8091d6064f2327c2d3285ca05cb01f690ecc87e147a324ca51eb4887209e022388b044297d2cf887744775a1d690edc8edf476ba21c8142e051c0adb9250852fa2e1d18fe86180619018681e8e87b647af23cd90a4c050a028e0141113de8d2a46650d26852fa19012cd68f7207c9a3e591ec68f4f4795232790a14051c02260327c0ec095b70439046682432297d0c8091d6064f2327c2c3005a245af02dac124c89360b2803d4d1d768f4b43c923d490b4c0872050b849410ce495b74669029a80d682e1a12168a5f4b1a83c991ecc87b2479d21d7908980a1b0439011990ce08ce24339233280ccc0cd206798362c19f60d1706bf036481a6c091748f792f882002242d14be850a0b11820592c4a16270233219c12b6e8cca051d033cc48bc112811261e5a10d604340ec5090b452fa31fd199c8ccf067b03638122e8648451d0293cafb412190a6088f24246024c809304262090c864042d602d6c59f4372892941c191b360dc60864a1318af4c11280a98086b0233220d919c4866619ad090b467981a0027c8245e0c108bb309a906724adba33480cc00d3614e70a5f43322333919940ccf069903638ad1426380c6814220e0c06e424a5062809790c0f09bd05c44383238391b360d9e0713838980c7c85e618d5122f0e1d040144e9221684e7c2eb8573c1a191a1c8cca033301a401a4e04f213df0cca1a65081646650664852d89d28671a333c687c195864f4362d25868cca0225019c02780232e0b888c7e431f242490c50071645cfa366c17a40dc621930648484e06b2859305a0852fa25ec0a4c56b214be8c7f4338219c919940cd206c5834d823de064845278a73852fa1470095c099b43432343d19940ccf06c581a6823de29ce1ffe159d03c722fb878943ffc17de0bf21f6f04c604c711f183680e0f843b841286298c7e82002242d14be8b87463fa199019ae0cea067981a001a14068e06a7835ac1ae406c006c58365c2a7a8d6646b5219980cd40cfb068b835281afc0d92069b855242ab60917428f024bd2ac6064845b902948182e0cb64539a1609139c8bc60214013f817348986440b21800a7642e1d0c0209bb4575a329d09ec0bae02cc0c4a82002297d170e8c7f45b9814a027c8954a0324228f80c0209bb4575a20c8175c0816442793d38a100b878485a2e1d18fe8b6302d904d90226e0648448ba305c196c941e27c913d84a922242d18fe8b5f02e0a2dcc16e40917432424dac0c021527466901a9815d68b2a02ca024bd194e8cff43350d96867f01b28260224be0800890b452fa31fd29c292a145b982dc8226e0917432424dac0c0214ec040b212f82a1285a6043382ad828ac88534333023ed1a660a1602930a738a50a4f8c29f28d4a46a5a1a991a9c86660667833480cd40d3306bf833f80d940d1b282d0b874575a15d129660afb0653a214d175608ff02a9224bd1a768ccf0cfd040044af026ed1a348d1b4669019a819fc0d4e0497a1060575c100112168a5f463fa52150a500a6205318149814a41364048ba31880c9085c143008525815d68574457d815f8293c14a14a60a100811bc082a023f024bd09048cfb43330cee820022e1d1ffe08164a55052cc194e8bab05cd2154917948d3a45f12199835d42e1d1b2686ca4667833481a760d1a02a922eb84ddc2e1d09c404c204dd22e691a348bab066901b28653c5159169e86661ab7040045c3a2b1c152e054c05cd2205909842f2a08008b8746a5a1a991a9c8ccf0669019a80d080cfe03650346c125e8ca744dda175809ec51860800890b452fa2e1d18fe9427048ba16c80a3c05c145b9019210c02144b0a2b219981a660d5b0539a2d3d28c08d4b435323539199e0cd2033501a1019fc06ca068d824bd194e89bb42eb027a8105e259a08008b874575a15d1152e054c02bf02e69102c84c2139d0ce7067d8345c1a940d920497a26ed15d68ca7420d013d823b4297d286a092f467da19f919fc8cff43330333c19a4066a0699835fc1a3406a606cb029cd13768aeb4653a286c175e312a14be8b8742408237811be0a734699a19981a0e0d1706c9026ed194e85d612cd0b87463fa2dcc27c885c145b181921182e0cb644e721609140c05e418c709df0278078486e30368c8ef4297d0b6412f8428f01204497c100112168a5f433803568119688ca45a7a12000894089702180205919968cce43330333c0d020cf609f3091782002297d14cc11ef46c5a1b191b1c8d8f466501998199e0cd2033803478199c068a0465a23290898044a04d502059108e139216e60528127f0b73127f04004219010d840b44f702984297d12f60526140f0c0e029209bf840b212f82724170916e64f5617b64db2170c91030b850c7f49e404380170e93c808f7817050d648cca06a7835ac9e0c2e1d0d8c8d8e43330333c0d500d6e0956058282002242d08b008ae040b21991199c8cca0667819c019ec0466444b891782e2218f9274431fa0b780aab0314031f91c4e871446cd836780e000702070502c9816de2cfa163c185a0c500634173f048645558302c0c5005dc459f2168112e60972049988f28633065e870d21c391b3606d0038b038a884941d91169c3f7e169c3b1a185c86164605104b829822a1814fe0e5f2709099317a70fd707bf12e686d10e2b85c3a31fd119486704671233280ccc068e06a3035ac1a940adb0573215d10ba8060105cd2192112fc060a032d09ce85eb8b9a8485a297d18fe851e051f10e686cd8e36862b0656852fa14a014a443aa08008c7f45bd015d115cc86010300019210aa485ba0201133e82002242d14be8c7f422c022b825b6933e4665019c01a64125044350205919968cce43330333c1ac60cf605bb2245d0cb4051e14e704004485a297d18fe8664067983588102c891745bb221a80a3c065a0928229cd0ce48cd21a6d0ce243330d1786cf01c6832b4297d170e8c7f42fd02fd80bf80f334226023290ce08ce24665019980d1c0d170273229884dd4160515fe85e115750400435921ad119940cd20332019c8119488cb42250218840b4242d14be8c7f428b028b8539c29cd147c2d9e12be2e6a12bc154a1656329e25fa8b4e05a507ea8763a1690769c2c6876342c687e54333c677c113814be8b87463fa14780b640a734497a294811be064843008329d137685d61895095e102d051e044b09ba874f04b85169c1d92163c12b90b89040147efa1d91169412b51f97059023fd04004485a1160115c12cb46650199019e60816448ba21a80b64125042e0a19c919a41ad20800890b433801ac808cc85c14435016c880ac10011b168d8e46650333c0ce00cce046521199115c4a8a0ad88ad74555815785cfc43c8163c1239437c21be91b360da2038b038ac849430585cd4100119e68cf646650333c0ce00cce0465a218810d4205a14be8b87463fa170516c60648460b82948139c903a065b22f1c631c410c715c476475bc1005087c043c082512890a6106704671a3328199e0cf30677913c82750277813be0f0a4917078489298e1a8485a31fd0b600b62093a8245d24ac8cf3432c033280cec06c2048522cbc31c4242d18fe893a02dd012110c90909c0ced04004485a1ac91ace86b446650333c19a406640679833bc0ce404844485224e8122e88de024a11a8838b01c3881342c78912c397c1d3c48a6176c2e7e1216924118ff0d9e1ba70d9b1bfd10c948f584d4852fa113013b4119a08c888cb44ed089e8286063282ea0c06820c0816844b84668913070e85ff8c2e820022e1d151e164a0b600b6221cd06f846f9a366c0da007160387121b82b62435c0aac104a199419da0df08df346cd81b400e2c070e208b06d01be708cb4233222b8112c0893203d0530490ca13c078b41b403724434d1b360dfe038b041150e1c86d00372037cc905c2768465c30b92094185a163c1213088121c591b3610d31e2d0e1a43872366c0da00dfe0372037cc1e2c85c44864a135123fa91f505e7815a9176e2e7e14be89da21eb053044a70114423442a9c2b641005219284d448fa815a91624883f042d04128200a17110abc0abe05cfa25bc2094297d18fe8cbf033006488200a171112d6096a05cfa263c209419c10ce48cca06690362c0d681137170d04014864a1351098c04b608250401443f021e8209412190a60864042de028c81466091b048f0253c2a2416a087bc100108cc88cb44158212840b410050a608c2f039c03abc0f020f8e03ea03fac0ff407fe478f23f491454087e043d016a021ee104a0ce0067622330b8747ff81a841aec0ace4565217485efc2e1d18fe85c805c90648840b2212823243c4917de3eee08008a5f45c3a287813b6117d08bfa33280cc8118e4677a19e1199e0cd2067181a201196846644cfa13411096041622d704004485a2e1d1214848448a9a24e819c689174667823781a1e099f44a98213840b419c00cec454e08008b874679a33d919940ccf0338019d80d0c0cce0465a11991214848444cfa134110a4083304a98816869fa1a8919940cd20679819e089e410050824844046cd2366c6d3c4540170c8d67435a2333c19a40cef03391153852fa241912148a1708fd0a5f450f0276c88cc297d143c09db089e243d5212633be14be8d3f4350a1a8919940ccf0669033cc19c60d67033c02e1922788a6b21eb090b4485212111256093a122f090b463fa2dcc16e4091745b3064886cd2367d1b468d9b036801b481c340e2f03840403c8814297d18fe8cbf0330029b80a70064846c5a1b211994066a0338019d80cf8090a4887048486cd2367d1b468d9b036801b481c340e2f038410458485a232d08cc8937024a091782fa02f8c5cfc40002094276c787c1160112c245e16e443aa163c41160cb429ce1a7e86a146650333c19e60ce306b382e1921ea170a1b46901621e5090b4465a43b0233436691b3e8d9b03680389c1c5e424a093c0496122f090b463fa16c816c609174324219f10cd41b22113e249a1296297e16c61922080285c44864a2178131e109415ad0651032c064882e222b5d0ad88abf212905c446e303868867c21cc787c30b90c2c90c9426a22ecc179e2e7e0a6084f0134f0ad742b621859185c8bce05d90b9f86cd8e1a870d21c391b3606d0038301c581c54420612168c7f469fa1a8519940ccf06798362c1ace10a905c32170916c405b0048ba16e83244242d14be89470252091785b9064885af81130170c909d15cd0b5f05c3215c9209c359a1994362e19a41b120d5886661acd0a5e0a8906660d590ccf1acf0d9b0e2d0aab173f0ccf19c705c44320231f90c7c8c4e03140417064f41901189c0cab0b4505c4463f218f90c50419214e68528122f0a5b0a89106b0c81064043832383d1b3606d0070d0389c1c5e0614463f218f9189c41a60c808e1a43872366c0da00706038b038a8831c30285cfc18f920d00cb7193d05c4463f218f90c4c05e6173f0c7e48300195064f4171118fc863e42ec031985cfc1b691b6c8d9b0368038681c1e1042185d0b9f42aa056a833301ab0599c2d88599c3328359419986a543328338419986714306c5cfc17110c808c0a03031020858b058086172410830b4368837d4306c0b88864045cfa1810183c327a183c0606193d0a5f4293025ec4e7417110c80860e060f82e7d0c08327a14be851c025709bb82e2230b90c2c8c0b03070b9f82e222fa80be42e7e0b88864046172185918160c0e05cfa306864f4100112168f0f078b90158200a171112d4096b200706d20e110816448ba3339199e33da16a60fe20298219010cc40cc6193d040142e221351134e896a04b58262813160b9f420921c210da4368e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18399 22494 == neg 8 ||| pos 43 ||| neg 48 ||| pos 76 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 43 ||| neg 48 ||| pos 76 ||| neg 103 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18399 22494 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 43 ||| neg 48 ||| pos 76 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b76 : f 76 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 86, 97, 152, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 43 ||| neg 48 ||| pos 76 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b43 b48 b76 b103 b107
