import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261243017))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 81000834017453136196747268) (leaf 95118293082253))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 1187857) (.fork (leaf 26939175854093) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697043081) (leaf 120900256599719085723467916))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 30238650327047)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307817394313))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579275))) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112241189) (.fork (leaf 57728185999399) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402121) (leaf 101716168319113))) (.fork (leaf 128104447385737) (.fork (leaf 128104984289417) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130304812884133))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416572945)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834789) (.fork (leaf 64325524299827) (leaf 33538661720085))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 131779851142528144019587220)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 42336231399437) (.fork (leaf 59928551710733) (leaf 51132458639373))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 112713566560397)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 130306155323533))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 52232104534031)))) (.fork (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 131406606508239)) (.fork (leaf 122609573945487) (.fork (leaf 113813078204559) (leaf 122609439694991)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 53331750395921)))) (.fork (.fork (leaf 53331750363153) (.fork (leaf 132505178595533) (leaf 132505178595529))) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045637)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))))) (.fork (.fork (.fork (leaf 134704470319253) (.fork (leaf 134704738771141) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 52232641470535) (.fork (leaf 65427317907527) (leaf 103367511432038939215151174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 135804250415303) (.fork (leaf 135804116164759) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348809))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693)))) (.fork (.fork (leaf 70925010313297) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232))) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291503)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 132507192107241)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 132507057856689)))))) (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 132506789224625)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 151125025727869210456654004) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440295481))) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315739))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985951) (leaf 140204578889967)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 4522495) (.fork (leaf 4424193) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))))) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092))) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 116560447045686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff6d5222d580800853442e923ff81ffedaa4432c0343cb6525c734206012b012b4095b073d01cf80eb40eb703bf03bf81e16078603c401e241e2e8f1a078d9723514ed5ff6b548dc7c0777a303845305c802e42ae1a6997414d11ffeda232d522343ced2414d10a7811b74ae684d0829a229a91ffedaa4468796ca413ce12122c56570f820021749b548dc6b454b81f180fb02298a85908fe429a21981b548dc55428e028e81d1c0764077f83e680fa25c58428a014d11ffedaa446878254eba641e510a68dbed1fff053447ff16a91b8900ff703b901e300fe40fef2dd1229d80a285b541e6d06606d1196b20b8688c2b033501d481d4e0ede03b801e280f9c0ff207eb36e400a688fff6d948254c0b1950620cc0dc09431b033480eac0eaf077383ba80f1c0ff3029a229a91ffeda232d522343cb8221b4d46d72346c0d4411b72dc09706913ce1da11e6f053447ffb688cb5488d0f0ed083ffdb65257bf1e6f053447ffb6a910cb00d0f2d94829d80a29652611fc8534433023ffdb5488658068796ca4b7d885b405b503a780ed80f0e2dfba29d80a28573c0f315bf06d8d214d11ffedaa44687814f2cd4c14d11ffe879844a9db54adeb014d114d48fff6d5236ca4b7b48e8f076501d980f000f9e07d396e8914ec051407952279ebdfd6f4d1d5c077409095b7c847fa12440eb00401429a229a91ffedaa4432c0343cb7448a1e053b01450b2be5bbe420a021d80e78075403a023a6913ce0b1aafdd0400429a23ffdb5488658068796ca4b75e5bb442045946ad9496df108b40edf2d690eba8200a14d1174c8fff6d522343c12bc095f0258039ec1d6c0f162db9590989090100111fcdaf62dc7a39ec100c04822dc0814d11ffedaa4432c0343cb6525b9102c65821ad6fdaa4ad94db1187ff16e290f000f0f2dbe078cadc283ff8b70c5b1a1e6d099bb6a95ac8236596d501e556df20a688fff6d522343c15ad5d1a08028ba66dafa257812be04b0078b03c78b6e45acb1e0f0a6a47ffb6a9116ac5b6b44f3941a43bc414d11ffedaa4468781630163457bc429a227781dec8ef3461fb0c9adaba14d11ffedaa4432c0343cb6525b1ab00f5b4d6d8d01e690a688fff6d52219601a1e5b2902c65706ada116c680a688fff6d52219601a1e5b2905ab15d18ae783cba15ac0a6a6d5221960b65e89db04f396ce04530085782cf05346d52214500a688fff6d522343c16ac574dae9d053447ffb6a910cb00d0f05ab581985d323ff8179c074a076783e381f6607dc07dd01f790fc007e10909029a9980d6c621ffed068b549053447ffb6a910cb00d0f05ab14346c0dc29a90b6250d242a401500150e04f40278880400868136046dfa1b851b8c8dcb437001b881b8e06e6071381ba81c640716039202c6c7986056aa1690400447f229a91ffc045a024301cf01d6c0eca076783b681dbe077243ba0201c09025ad2075d2b0b4b548dad428691434c181c2298029a23ffdb4465aa446878277c08622cc418f9d74387ffa2d5ad52429a913ce053447ffb6a911a1e2298ae1f053447ffb4816d52414d10cc28fff45b38337c1d3e0751076d01db80f0c0f0f07cb83ec80fb407f003f883fa81fd60953053523ffdb548daaf44f3941a0799414d11ffedaa4432c0343c16ac57b46b8821620162c58061f95053447ffb6880080288ff453523ff81ffeda232d3403fdc0ff80eab03b903b981e2e078c07cf81f401f7607de03f903f981fde07f803f623fe9146c05b2090914359a5800d0b02a102a2815242f68479b21cc91ccc8e67473521b800dc40dc7037301bb01bcc0deb06e301bc88d968b532d352f5d8124c88ee0f1cd09c87ff145287e742b18b47a07d403ff03fb80fec0ffb03bb01fe81fec07e207d503f181ddc0790075983c7cb4aa1212b29d099b029a229a91ffeda23022a0254c0b1846cb42188277c16a40b5307a922798a0da8ad626a012a5ca408d95f10f88145885350b0614d4da23068b968989f3284ac075b03bfc0f000782078701e281e2c078e078f03c29146c05b2186814018a04a861227f18778829a23ffd1e1f436e1ffe8b2602d55a1e873d8254e820414d11ffc0fff6cf22342c1a1e0a77053d029eca5a253362c3b94d08b4028eb603c001e081e1e078a078b01e310f1c0f1e03c82c34014d4d719428d0184a88543ff8b3cc59fd69040fef914c167c9ae80535726ca9483cae885209299b83f18a0c561e61ffc0ff703fe01dc81dcc07d007dd81f780fe40fe607fd22d7e86b43ff8a1421fe211fc8534433023ffdb392851c051d03a380ec8077e077f81f181f1c0f9a03e8967310cb0095302c61673cae9967360a6885142b830794829a23ffd12a74d0a11fc866047ff166950b680b6a074f01db01e160f0e03ec03ecc1fbc07f247f383ffd10ae12122907a2e790cb00d9746cd2346c0d200d1a0367035580db022982cd3a266eb73c8a609fd03ffe0f309598a0cf053447ff163f5143c053a053b1663c1fee07fc075503aac0ee40ee6078b81e300fa00fbb03ef03f981fde07f82c8cd88d85d336621179605e603ba141990cb160260a688a6a4330b65c519be0e9f03a883b680edc0f0f03ed01fc00fe20fea286d3657c0cb0051407e523cc913ce549242c45806829a3645cb2405968476f01f700ff485142b9e0f33acaf965940eed657a0a6885142caf21cf01d9e58ea1da70ad6a8455958474783bf81f1e0fa62c8cd389aca683feca5a253362c3b83fd80fc40fc6077711364b0c63cea0a6885142ca421f80ae783cdeb28a874a2b9e0e7faca121e241f6f646614d4d93342c4164ed13ce0f2b0777d919ac9b215281d2c07682b840f2ba86882c681e0d646614d48fff6c94164650e7c0eb703c083bbd13ce54316c034b9c853523ffd0a940e9603b403cad13ce581da86304ac073d83ad80f04078a03c701e411ffe858caf77040145d321960a66c587726caa257812be0eb603c001e080f140f1603c75908a9cf8f07853523ffd158c44f46365816300c0407786c3b2279cadf826be0a688fff44a983ff8b1ce873c075b03b3c1dbc0772477394d5d0a68d7096c752266c181c09df0218a00a853523ae913cf5c1614d485d247ff16060b18a8bb702ee01d581d5e0eea03c703e980fc00ff307fbb4825369a8dae436c2346c0d200d1a114c1632db19a89e7b19957100a7d0f37ac6315c401e6e853444efbcae84edbc858200229a90ba48ffe07ffb6269081804ac04ad0256c1cf4073e075b83bf80f02078603c401e241e2ed336432c162a81dde89e72a3da2c5caff63c1a133658a0286883c1910ae58a12c032276c71a4267e2b2cf4720b100a6a47ffa2c5c1e0cd32fb00d0ffe2c2294b44b0ee5887077301e300fa00fbb03ef03f981fde07f807fd31b2c1ffc0f3645af943ea6d6d62050f000782078781e28b0f76146a4104d95299b94e24a1b4587a458d586eaba30fd2a86c9524879d439ee820561c90f04078a29928f07a90413654a66e53251fa558502c3014820a142504026ca94cdcae880fc62c3191b2c79d429a91ffe89e7af650401453522e9912bc095f073d81e080f140f1603c836145ae3289e7030915bf84d7d5d18783c29a9b0928e7b03c101e280f20851aae335208282014cdc8d96501214d485d247ff03ffd0cb0582b42ed030ac0ea40ea703b801e280f9c07dc03f803fbda7820fcb6c17a266c13ce058ca8530a6a4799a9ba4a83f1476080088fe6c102102810ee043c073d81d28453050362b830e7f820021749afe15ee6162e58061f5707c803eb22c6ac0342e991ffc0bcb02f3018d81d5c0f1b07df83fc80ff8d066432c160288d961e7213375cf20a6885142b9e079c8200214d1afe6840c039f03adc0f0207862bfda1450ae783bbea83e0fff422a01630ae200eef4acb010c5e84410010ba4d7ee454b88a62a1541005174cd7c2454d81538153c0e97076901f6811fe8534442b88a6079bc853a04ef1536c0f448f5747d7a30fc18a657ce0803818d11ca48e53437001b881bbc07180717d7c4847fa1cc91ccc8e6a437001b880dcc0e2e071901bc884f23d1f161705346bdd214eabdf41632a4943ffd0b18085779bd43eaa8d557b8514c54dbabd8a1d440edc57b323658f3287ffa1632b8851b2cae9e57642b9e03cbd1d760401447fa14d11ffe858c29f6951a9294089de061f81e4918a61b142b8e95de818ceb0e61877839491ca686e00371037a80df00702038c01cc80e700de706f7837fc1c4c0e2f039b0401caefa14cf0aab0105984f2041c1b7d22499708408a617bbc25e8535229f814fef5ae14d48b5b1fa7018d17dbe0e524729a1b800dc40dbf06f501be00e040718071d839681bce3e97266e823fd124caf667aeb57520797a155879b0901e460d8182484920721472321b801b8e0dee06ff039ac1bf60e67213a07918613054e8aa855086ae781d02ae775c6aae7c3ffe0a6889df09ca28b4c459295071add0fff458b532da6ca8eee961f8b341233f4f76174c85e6a0cd058a2b8c5007914c5706847f214d10ba4866047ffa34690d1c8d1f46932f34c1a360d1e03480349c1adc0d9706d5036b81b2c0db70368887d861ba0cba432e22eed84b0425203260b7d0321429a915243d83213943eba0d546cb0ef10d1a468fa34991a36069006938365c1b5d5c3a133751ee13375c2e1b6e06d110fb53ddaa18b5c14a1a23b4e1d9c07d8a8f70857ade90ffe022d03b281db40edf03b921dd1d49437cd2972f29a1be68df643700371c0e64072a080382c69859429a90cc08ffe2b73a18d819a40cd303ab03abc1dd40ff307fba279ea4943ff8ac38860204d7026a8ac749e132b6d21d201d960f9b07cfa1f49d48c3ff87004569303fe03aa81d560ee6078b81f400fe40fe607f781fe0ad9493294800c250829a229a9174c866147ff0219c10dc16b746dfa1b851b8cbcde437001b881b8e053a04ef037981c6e0e4e0735837ac1c0c06f0073394f881e9c87b0484e01fb116b6569b431503158184e867042f702f78191c0a4f05bd819e91674d5886ac08150811f4412214d4d696453f029387096276a14d4d5886ac0961cab47159f11d1e076607d3d6448200a23fd0a688876043f021fc0e7c0750075381d500eb03078439121b8879bc8e0604ef0791c743d59e11cee0ea607573a91847fa14d1acce8490075b83b6c0ee0077107758c1e116343cde44ef03af90ec08c3f06299b14829a229a90cc2d644466d83c6c0fe80ff2058d0219c10dc16b746dfa1b851b8cbcde437001b881b8e053a04ef037981ca40e06037814f880f5087b2484e03f6d187e0c53031a215081515560aac848fdf75230ba64330b524918560c320619818680f135286abd656042b100784c0cc08ffe1c011588cac548c2b033501d480ee007f007f7a3fcaa0c55818ac4438582afab57f91d6e52970ed50c26ac0108fe4244d60187ff03e7d184c1e13abe50a6a47ff1579cabd656042b0923b2c1f3e87d204f3d5feab0723b6c0ee050d10ed50a6a4f098e15c70b055f544f3957f91fe407f4290387e8851b81f300f9d51f2a1a21d321ffc07f2abe908730f09957c870ae38582afab57b5185650d10fcd0ffe07f7943447e743a380efc07c607cd14aa07c94e15c70b151ee0e90075007539434474d557943c27576614d48ffe051b83a3c1d240766077f03e3c0f9807ce03e82279ea43c29a91ffc55cf443b039dc1d3e0ea6075523ab813ceea421ffc557403fe03aac1dcc0f1707cf83eec0fe40fe607f781fe0ab8289db79bd08ff429a229a90cc28ffe05198219c10dc16b746dfa1b851b8c8dcb5e6f21b800dc40dc70373014e813bc0de606f9838781c940deb070301bc01cce07242a6d83d390f60909c03f6355f8ab2c8a7e0527829380ce089265c2582e4d2f8c29a90cc2d5812ac4214c41526d58b6ac3233ac0ce086804be309af44ed218a8808423fdaafe249a174c84d404c70508c5e7c2769114c384b68501d66853522e990cc28620031082f3d0ce0862a04c7014c8b2b429a913ce54a82ab59559d16ce0750076d81fd1d4841d201d960f9703e93a909c01155891d4e077007f954928200a23fd0a688a6a4330b5515087c087e043f811000924073e03ac02c6879bc853a04ef1536c0e848e8743a7230fc5f2e157e5e2aaf0e1155e0b7b0299203caaa0a3adc1e37524a79063b5e0a688b1a2a9a952492d6e8dbf43700f3791ca409de03d42f2b43d94100511fe85344535219851176045e045f022fc09200eeb184d028cc79bc853a04ef03af90ec08c3f290b0314c2b0ab0870d8a039491ca686e0037101c080e140718071d839680e640dff070781c701c96072c039b0401ca9aa84d404b7012e00ec4d4d82a6d83b5da9be89b62a72b53d80ce08b7b033d2f1551664047e42a082769160e0b060b4d0a6a4330a3ffd19b405320ab421924142c08fb0763a2cdd0b7005d146cd25cf10d2006d85f5f06615c21019c10c921568447d859c8535227590a820b5b08fd0fff69f131435845c29a914fc04da6e2d0a6a45d3219851ffebca844c5826381d8e8bcf42f405cf00ba085d142e1016e0a96c8544053f0293c1494047e43383098d16b605a20a6621928161c8bea44e702b9c4dfc198535a8945a4270a27fc11f609ce02c322b9c169c8bea459b032bd19b4192a0ea807710b5ba36fd0dc00e52058d1a5c853523ffd09ac0b56286801f992d6e8b1a06dfa1b801bfc0e52031a21e991514516a0a688fff6a3da3bf81f1e07ce07d314e251a1e547c5d488215c3c2605344b5ba36fd0dc03cde4729027780f40bcad0f5550d11f2708ff429a219851ffed43145b5816d816de078607d901fc01fd4048e286d2343c3c263a91a8d343ec79bd0a6a4519821cca86a8b1a042b85add10ce086e0439036fd0dc28dc646e5a1b800dc40dc70373037b81be60e2e072901ba81c0c0e3206fd81c90a87a07ea6a25230e8ddb429a9174c8bcf6a1a075a1189c3ca8461f831a90b0c897a42a1056c0453c14d1712c11c82245a3d2913bc0c3f0ac287aea96c0fca85d3231380c001612080085d26a14a2a5ca66e8fff45ab0215c987d507916a454254439d4188439829a914674f72143d4e7e2652962d85650b1ea7890ac6192194fdca8300a6a4519d415a90434f04a7b23f2e0a688fff5d49150110d0c0d0e0687829bc14e60a77053d14cd89b2a37150a3103f4987d8dd02a800533626ca94af07e9543443a400534442b8ef9913bc07ac47a32ea44bd9414d10ba4866047ffa17700cd0520946878ea48a5503f3e1a348d1f46932346c0d200d2706cb836b81b6e06d11845d3dd88e40e25887d853cb4d3eb88da8130cba8f09936541ff743a60a688a6a47ffb482116ac451d0799a279ca74889de07af23d2d187e1d2064390fff435e0365c1b5c0acf42e8a2c9c65d44d814020210545990534453523ffda76a8a8b04a99434814d48fff45ab1147414663cce0a688fff44a983ffd16ac0a6a69d629ba4a1a5147614d48f3344f383ffd162e3a9129d1821cc10aef08e0a6889de07af25ec87a5c3ff8a6c08b5229c8a3bfc0f000f0e078783c580f18878e078f1434461a141961ffc538829c1228dc0f9807d047d3143449b2a3eaa1ffc074803a803aad1d5e50d1a13d0ffe07ffb4dc41fee0eaa03b903b981e2e0f9f07dd81fc81fcc07f829a283fe9a2308b53a2a51e13290794cd8a6845040283314284a4124d9503bb01f881f8c0eee07f71446113360b3ba40908fe47ff14d59121c090f075b01dc91dce50d126ca8776829a23ff81ffed347474f03c2c1e1c07d803f93483d0cb0051403cc221cc162d4a5e1ffe8b17a6830ffe07fb83e7e868c3ffa96a54cc8a678d0b543bf01f1a996c3ff8a66c532d43c103eed9b2a1f8a1ffc04ac078bb365478fc1749176e05dca65b09e61de5159609a108fe456314c9509100489073d81d58a16b410211fc8534433034b61a5c852e5428a03038a62c851c051d01f440862053444efa2c98200214d10ba4866047ffb4ba118dc06380639033481dce0baa05d786d3555701e7406d7236bd0db08db246d9a346c1a3c069003490349c1a34069c06a781ac41b3406be035090fac0ba29b1e0567a2b3916ee0aa6040d2233810962a864269229c91ebd41190ed8521449c152dca5c30eff078701e3a81cc3ff81fee077207cf81fca8225483ca4124d9503ea50d387ff14aa0a5a252cd477f83e7d9b2a1f5208028ffe020a14278755d4b251d6c0f0e03c7511c87ff14b150fbccd951f8d0ffe295e03fdc0ee407f2a2390ffe03f6216c8a1f5435a14d4d066290793654a41250a1286c81dd81e748eee07f703ea870be3809051990fb07a3c47ed07b325ec87a9423f90cb052a044870243c1dce0b3b042bb840a94e23bfc1e1c078ea1a30ffe294b83fdc1f3e07f2a1810b3b053521981a4c4863606690334c1d5e0eea07d301f801fd40ff3079bb483913ce0454029a229a914660b5b0e410c1e010ae16b744370219c1b7e86e146e321b910dc006e206e3837280dd80e0e070f01c481c6e0e4f07290395c1ce406f0073381c18213810071df3227780f62b7cb1e9f525f47cd83f7e868c23f914d4866047ffb4860a4365207451b8147014740748076583e5c0fa4090a066781e5113ce52200f42017410f948a6a451982d6c39043078079fa14d12d6e886e0433836fd0dc28dc6437221b800dc40dc706e501bb01c1c0e1e0389038dc1c9e0e52072b839c80de00e67038304270200e0af21bc50df2c171c87b447a9a1b29144c09de286f0d97468d834680d9c43ec327f24e05c24b12446cbc3e381f6743461be694b989490d97468d834680d9c43eb327f4d950fed05d24330231b80c702ab81fb54d951ff74d950ff5053447ffa343e868c14d11ffed1ff45a902d7a85dc14d114d48ba64330a3ffd08a80953058b8277ca3928a9202a081510151e109c4bb2037791bbe86f0437921b800dc40dc70373039ac1c2c0e0b07350215c952e0f526166087c40fdcd0a9285401ef109ec429a44791423d0a18897b032b032b8134c867045e7a35590ce20c8e03480dcb50d344d3e14d4bcc00200a29a989b207ee68d7a10c40a841007654b839991ccea1f103710371c1c2c0e0b2161142a00f7884f6214d223c8142c8428a13b0b2628af82b1808624a9710f883d49a2f051a5446d4145853521ef1853488f228c9a37790de286e006e501bb01c3c06fe023f22a4d11ac046c052f026cca29423fd14d486615fc7811f92ea206ec46ed2376d0dc006e206e381bf00e08070a06ff81cd80e2013f70549a19c114bc0a5f061f026cc124ccbae709d040145352198514fc0a4a05270293c0f78c29a44790fe857f48846c0370037381ba406ec06f7037f8087484281c063425d1b8e06562a9705344288142911f1688da0479011f92ea206ec437002b18086242c8514f053447ff03ffd0ff80eab03ef02d7c12a60401429a229a91ffc0fff686b2150815140a9217b421cc91ccc8e67437001b881b8e08570376038380e240e1606e30382c26c050d3458b8277c0b5407ec654b887c4a246c2d343230dbb811b450d4020b2214a120c14d11ffc07ba427b014486d684aa71f0f0ffe288c23b999f423bba14d48ffe2884a1e001e1e0f1603c623c780f20c2c003bc2184813ce203b05afd025829a23ff81ffed0f903fe03aac0fa007de07f301fe01ff48f3645af943e812a7435a39eebda214d4d0dd090913654a0cc509e286c83fd81f8c0faa079d24e08146650e10563143a17522dfce70be43ec1e8f11fb1890e07ee4e9037ed85a902d6c70be449f0fdd053447ffb3e747f7536547f7429a99b2a09e71e754dad45934e6c95070ba684cdd05e9008428e8f09d0b987ffa2c58a19411b71e79a5d29845c17490d448d47468d81a400d780d1f06cf85dd46116e1820a688fff44a99096887d8693213360953a0bd053447ffa254c162e0857349908ff45d322afc16363cd7455702f3d189c0b0b42c22252c453c236a110414d1a1480f2645130f3a829a214500a241ef29b2a3fda11ac046c61c34d951d6710074200a399d2ea28dc7041d129b87ffa2b58a0908b5202d501fb9a0f2508e1ea54dbc14d50a6a423f211b011ac04482841229f80a840a5e0a0bafe3d5d9026ce14d486615c062f3511b8e0a8a05278399c7b0419c214d489570b5aa21ac0864047e4370a23580dc430e1470b0297c50dc3ffd8d96858c809d44d85cab0fff45ab46cb8a7d3caca6ca87fe83c830b004077401a0a688a6f053993d49edd414d11ffed04846858343ca0ae8b16a0730400447f23ff81ffed040058b13081116c08ba076783b681dbe077243bb311623c1c3ffd162e5042281b940e4a08130821ffc503e0ee50ffe281a8eaaa81c940dc9b2a503503bb4c20873d83ada610410c4d26540d029a536547594277c115c8d32434d234d91a360690034901b380db406d81878a366c43ec424d0cb9065827f494008a0408b3b9f390401429a22e991ffecf9942560257812be0e7b075b03bfc0f040f0e03c501e381e14895302c611b2c87d4077861f61121c135ebca61e0f43eb4add0fff45a9816a89f303c2a0802853445d323ffd12a64d9542560257812be04b00258839ec1cfc0eb603ae03bfc0f040f0e03c501e38103c041205a9816a89f063c2a0b113f7217368d97545aa346c1a350fae8d968534453b046dd9f808d474f24c3eb8200a2e991ffe8b3b27ce13e849f32882b02560257812be04b1073d839f81d6c0eff03c103c380f14078e02f083c290b544fbe67d2810c49f8016e64b930534429e2f518535219850ef089af46f9a1be91bec8df7437001b881b8e0dca06ef0386c1c660e3b039901cb00e20072a0398042700b240cbf59e48cbe829a214480a2042ed0ef90401429a23ffd105409539b2b0b2605ad13e60242536560802853445d323ffd0958095e04af812c009620e7b073f03ad80eb80eff03c103c380f14078e040f0104812a60a6a6774a18080c22061203bc23bcd9e2e4f7042a20255c2138895606ef21b801ba40dfe0a2d0112026f414d114d486616796a148814940a4f03be214482dcc4f49033833d850dc007386c9305344376038780e5c0e6b279b03bd99ea28ddf4371038586d680efb5b42214a828c50fae69568857071f32d545d0406e6077da1c31b5a41cc91ccc8e6a437001b880dcc085706e7037581bfc0e1e0703038580de4043a5b5a06a701df6b6841ded06614338280591c0c8e074371037281bbe073a673f08ff4535219851526b714070f2387d0e2086e003710371c1bbc0e3b0399037fc1b9e0ddb04df2137908748c3e0445b4a6829a229a914fc054104ef814d114d48fff678001df10a24058c021892d54954e1406077da23c814be0a1a5aa4038592b04d3e20c8c08da2169a38391c1e8708437001b881b8e0dde070d81cc80e700dda070f839781cdc047e59cf8197969f008ee03290a67853524344717a4ebc1865023fd0a688a6a44d781de11de6ce7003be21448158c4cd5042b810e996aa4ebe427703bd999b838b7465fa1cc91ccc8e6a464381b800dc406e606ff038180de44ec3453f0293a177429a99cee84de4298822ca13753a309d7539de1b9cb8bb0dd108ff4535219859d5686e006ef01cc8716e8e5e4371037fc09bc89be4445830f9055c23f911fe853446ff01cb809bcb8b7465f2222c11640e6647352501918d486e2037301bc8124ccc1e049d03bd96d0884be05230cd04122c86a246a3a346c0d200d53666908ff45352148814fc0a4e0527939c95d040ef6666e10999716e86e00733239a91b9c06e20373010e91c0c06f285dd0a6a5b8a02a4d716e918c1c3d1406213b8efb85352191884c28a4a61f30a6a47ff136541d540772078b83eec0fbc4db566de828d80a688a6a47ff03ffd08a84e0f089ab2a480e5c8e5e472fa1b800dc40dc706ef01c100e140721039901ce01bce071026d7136c421380f36442b8163013be0f4e66e792d549c7e8a4a85750a6a4330a3ff80f7484f6270903e1d954ea1f1436721b451a360d2706990354c1a4c04584457a11046de207b0427813899149e10769c430a6a4330a2a4d9c3a853227f10a6a4330a29f8149f09f211fe8a6a4330a2a4d0a62053204932d5210ce088d60b38371e85352dad10a810a860a688ffe0301136e5133609df042b83d39174c8ffe07ffb36b80b184dcf25aa9377c0f74caa707c3a32a811e44df1439721b800df0070403851378909ec0bfa95b10a6a45d32197919142eac42fe02fe89bc486e00376136f008fcc06242cc10a35a7c41c100e1404f614350a6a45d32191814944dc4032f2329c5d588bdf2169a38391c1e86e00371037781bb536fa0a688a6a47ff014480a2007ba47c3a191814940caa032f21cb90e6286e00373037780ddc109c85750b531fff0541084e24649c06429a91ffc0f36428d4db1853523ff8146c4da64e410c9dd9b322e9a9b2c81121ffc07ec4535228d89b2e0ffe26d291b2c79b42e992d6e8dbf46e32372d0dc00dc7037301cb81cce072408c8a305c183e2f3e0b543ffe2a630aba08028a6a45d32345c980a854a054d81538153c0a9f03a503a5c1d9e0ed203c083e380f900fb303ed01f701f7407e003f08207c104c05e005e388a60980c0a6a6667335590c0406110309031780f2c8a361e8ea2b5899c60534453523ffd08a804312365a277c16a605aa07d7a1e8998568544084e2255881500dde4370037481bdc0dfe022414be9e8ea2b5815e40b1b02c71338c14d488f6051b0215c1ffecd4026a303ebd0b5443ea87df0b260868934fc716ecd2a1eff8732a5d785348330a1cb91cbc8e5f437001b881b8e0dde071d81cc80e3807200388133a0166c91fb45bf0523d0ce0868403290b4b829a2e2dd2c908cbe613081cc91ccc8e6a463b8194819540f6b437001b880dcc0f7e46f9838781c6e0e3f0387038c80e3c06f2050f933a02ea28b3648fda237811dc05a404938523d14a60a67462983199161e8c36022502748135e84b226782346c5e6098c14523932b51b7686de468f01a401a660d3a0359133a422b414d11a640d370358022bd08ac8a720443120a847fa235811f4092642e405a685a9131dc8d9643ec02d91121c7d7c2938eb341cb91cbc8e5f437001b881b8e0dde70e10a6a42a0815102138b714037925521c5bc29a998ea079643090146816be4c8707ffa215c994c85aa07d7a434461f48c6b43d1230fc187c38744370037cc1c3c0e4f0397032f9716e86520655039990dc40df20387038ca656456b07ffc29a918a642fd04cd02a4d710626be993cc25a21f501f591f5e90d103d1230fc635d3245164c448703eb2e1e8197e87a2461f831ad1ca686e2071781c80f1bc14d11f5e90d1187d231ad18a60f5744ef11fb037261e8a14d4866142a0815102138b71406ef21bc9197c8cbf437001b981ca40e6a0635a81a863550fa816b43ebe14d4899b2625028d80a688a6a66269313016be4c6042a0815102138b71403792277c086242cc037303ebd1cd4e2de0a68845404ef810c485980faf43d12434461f4cc2b4635a87c5187e06ce43eb2346c1a640c530a530f5785b342f987ffa2d4e365c18080c220534453523ffd146c0454021891b2d13be42cc05a902d4c1f5e87a26615a15040a88109c60540377d0de08f6b43710371c0a240e16070592d5409ec4aa798270534660b03dad0a244b55255383df911e40caa05a7af7fc71dce17c87d71b5211fe8a6a46eb8387c152689d3029884084459c29a90c8c0a4a982536b41efd08da02ce238dd0e388e3a437001b880dcc0704070f839780e12d14a13cc1e8a14d48ba64330b2f090bc80c2b0619030cc0cdc0cde075301d501dbe077103c483e6c1f6e0fdf07f9828d80a688a6a47ffb2f810c22061203cd28a6008a846cb42188277c16a405aa05a981e9913cd0b961ffecbd345a902d980b640fd742c610fa88d9643ec03cd2e4043822319a14d488570a1c014d11ffe8c66472921b801b7e13600b5a85adc0f34858c2365a277c0b550b9a14d4cb8a430892edd0ea2076e07f5828d816cc0a6a5e5dcba285d32198597568c7303ac03bac16cc203a2c910a7797250ba6603da2f9c4df416b897428e9203b3029a9146c07a045352279816370ac614d4cb9b44f301d081d7c586e162e3c1a40764b95458d8826c4cc8205a0e85161b475f22c6e154c14d11ffe86860687029bc14e60a7a1b8ab7408200a23fd14d486616365123e516a4497824e812d591176045e045f8247c09200eeb02070104409180ed7451b0feac94ce047e422a015107f5a043a43090dc61287c20574397239790dc006e2071d838980e38073625adace980ce091a70633215d015d42cda174c935d4559246740be2319a40772d528bf014d211fe866147ffb2c99146e0a3f029003a3c1d240efe07c781f300f9c0fa607d383e5916a6085725a012a3079543ffd0b18053444ef90b8d0a243dba2598a18086bd8caa7039123ded0dc40e166d6942af18a823ded954ea1f143672346c1a640b1a022c32a507c9c10050a688ba64330a3ffd95ac86360639818e818ec0cdb075701d601e3607d207df81fd01fe40bc607eda197916a6072e472f2397d0e6286e003710371c0dcc0dbf06ef01be00e04070a070781ca80ddc08570b5b842700f38858c04ef81ea195ae0f7742890cce87b744ad807c532a9d0c0421f1436721b457f040d1b069382b4c1a640d53036083498115eb6f103d92314c2d7c0c6a46332105916340c36041701fa1479c57f611e469da955229aa11fe85344330a3ffd95168b6702db02db81d3e075103c303e5c1f6407f007f501fa916a62298254603cc9954a86021af621c850e448e47437001b881b940e0e038f01c18086209df07a5318d00f8285101edd029a90a0809ee255381ee10c8c0a4a046d05019a722f661fbb414d162a0c2cf03e0a14400862053444ef90b9d7b744a935ecc0dcc943e286ce468d834c9ec344d3dec242c687e541bb10ddc86e0037301c840e62450a0c251f8a1ffeca70254092a081e6e0e7f03ca03ccc10af0b920c24dc0a080288ff443b010f810fc087f039f01d201d2c0750075383abc0820091b03a72d81c10aed9f213364a60443b01d201d4e0eaf07ffa16300862db7e0e648e6743700371c0e5c0e461af61135829a217490cc08fff6517a2edc0bb80c6f063901d581fb48454250f810c47f5635c304ef816300f628f4f429a328c827ce13b71b8c21cb91cbc8e5f437001b881b8e0704038501cc81c1e071019b610a8468d00f7643e2214a8097c0a0b46b3327546b3c23fd14d4ca150cc34a1f022a010c47f564a24650d03cfc1e960fff42c61116e15543ffd1d360fd603e50163217f429a90a8205440bb20d7b1b86c23fd14d4866164fdad70c183435ec4390a1c891c8c8e47439221b800dc40dc706e501b981bdc0dfe0707038780e5c071e0378037ec1cce070606e591bd0136634a8689f053442e92198162a08588222d909106dbe85da05db030b80c3009df1fd58d70c226a93e707af21cb91cbc8e5f49db81b800dc40dc7038201c280e640e0f03880cdb085420f725a3401f094baa8d5b43572346c1a3c0d3206a981a3a4a24100111fc8534453522058102e045a04870243c0e780eca076d03b781dce0774076b228d86ba83fab075d325ec08a835c302188277c1d7e875e64cb048f0226a943e169f0c53127ce072e472f2397d6dee13b7037001b881b8e0dea037e01c100e14073206f38383c0e6c071004d98cdb085420ec65b42214886764cd4e183435ec4390a39191c8e872443700371c1b9406e606f7037f81c1c0e1e039701bc01bf60e6703830372c8e4e46f404d98d1a01d8cb44f429136848535215040a88db9a14d489db054781500150e0a8b04f30279c09e204f403af03d3c927e07a407a5113201d7c07a803a081e45086226ec03d01257c1de5257a1d2c463e0a688fff47a3a1d081e76858c089aafeac0e5c86e0038201c28857404f603cf3250d855e051210f8a3cf90d9c84be068d8cd041a640d531b7888af829a213d80f3c851291fb06020304030681d7c08fe429a219811ffe8b5305ab83d28922e8cd7074f03c2c0f9807d807ef01fd012160cce07e9a1e611eb684311af6216307f5607214723a1b801b940dce070701cb80e0c4028200901f0168d0d5d60f5007421af621c850e448e47437001b881b940dee0707038580e0c074103d00215c43f20f475c4210b4c09ec07915a5a83d2c1de44297079da1e7969e436b41e7d47e1042b829a991dc8e9603b403e3c1f640fbf07d732348795c29a991ca845a039e03b281db40774076b3234875d429a991b88636075783ba81f4c0fea07ed3234879bc29a991a048c8451b81d201d960f9703e901f290f288612028d380a8535239dc1d3e0eae073fa146813ce229888b7066147ffa11500b183901101d91fa8913e0f2f43c203f581fa60ed703a703e581fb6140c1b812dd241f8eb80923f683d1d1eb48c530b5ba23ec1b7e86e146e330aa12a3886e003710371c19b41c36470f038180de00e672c870534643101e701e660f2a03a003aec0f300eef02d9121a10c040608060d0d7b10e42872247232391d0e4886e003710371c1b9406e60376037981bdc0dfe0707038781ca4072e0735837c81c0c071e073901bc01bf60e6703830372c2138344604d991bd00f2484f604ef01e4514d4b44f4291029f9a5ecc54116340f2e5c0491fb46b541e4a0c24485c242b21d401db607cc70150ba64330a31cc0c7407580775bcaa8200a23fd90904816421f021f810fe0491039f03a9c0820091b02d90d81db3e4100511fe88bb022f022fc123e0eb703b801038091805b21e8c8815d90720b1a0ed50ad61c0491fb41d7c87606415a1c85211486e0061d81c481c6e0e3f055911fb853524840277a047e42a082e9918a61456063322f3d187c098e04d7a26dc6e2cc266470321b800dc40712055914e4a409920490f9ce02a1dfcefb28ff2380a447fa1985147c0a3f0290824681f2696b744370e0248fda0dbf4370a1e810f5486e00371037481bfc0e0602240137909a8dc5a701487a042d905add187e0dbf46e5a1b800dcc0e52039701c9087bd1f8c29a4f3a585164cf20ea2076e07f581fa91e64861202d947e284ef30f58a2596b783302266c8fb4866a066b01d481dbd147611fc866063cda28dc1474051e074701d200ec80ecb03bf01f181f2e07d103e901f2908620400429a229a91ffe858c04ef909110c0406081af62e4040e42872247232391d0e488a3602d901b800dc40dc706e501b980dd80de60707038780e5c0e6b06f9038181ce406f006fd8399c0e0c0dcb084e0d1188de80f5343da28c180a2424b41465081aa3caa3a7c1db4078607d903faa365c10010ba4c78344ad0256c1cf4075a078583c680862053447ffa163013be44a855fc2180814eee34e4530477d474783b281f1e0fa68d9746cf053531dc913b609e6021881d788ee88e938ecd0f4f03a0c6cb829a2115013be0431236c11da08eca8636075701dd2365c3a4c1d9c07d879b708fe447fa14d114d4c72642430243c1dce0ed656ba2e31c0c100c1a1af621c850e448e464723a1c91146c05b2037001b881b8e0dca037301bb01bcc0dee06ff038381c3c072e0735837c81c0c0e16073901bc01bf60e6703830372c21383446237a026cc35420ebf427b01d850a24472b43af2d13d14fc0a4e21598926876321d795d048522689f34f86ae905344535219818dda8cd203ab03f6957b086020304030686bd887214391239191c8e8724437001b881b8e0dca037301bb01bcc0dee06ff038381c3c072e0735837c81c0c0e720378037ec1cce070606e5828d80b64109c1a2301ec58de80f76428911bc8294c0fcf458d46f3a15e0a6aa13a0f4f869921a691a360690068d39538200223f914d4c6cb443b810f0100c386c422b2287814640d33434d282e562ca0744468f01a400d740d560b298aab843b01cf01d2c0eaf8d9705345879a966814f421f179e7045a073b81da01dd4043186170ba64330a3ffd164c46a8431b031cc0c740eae03ba03c6c0fa40fbf03fa03fc80b5444fb053530c2c0f388612028d0279c1976a298072fb0fa81b8e072a224381fa116340c6b461f87a8847f214d114d4866047ffb13590c0406120304030686bd887214391239191c8e8724437001b881b8e0dca037301c481c5c0e52071901c780de00e3606e59197d09140a37074701d200ec80ecb03bf01f181f2e0f9a03e88241812140cca066781e510b54043104ef8163072020a36084e119b10aa221f04567a29dc1af691973d09053447c9319910a24051003da23de916350b52496828ca16290e25134f08ab20ba4866047ffb180d176e05dc0637031bc0c700c720334033480eac0ee7077503fa8175e0ccb079ba16480b54043107ffa16300a688fff63030277c8c641e874bb90e3482ee60d36514e81a48134c8d9b05af814400ba087c442e1032a811e42d3a080088fe429a229bc14ee1b3d125a097948c1c461b048b2e41c10348d1a43472346c1a3c0d32035e035dc115e8ace548d0abe8200223f91ffe848002dd118251a360d1a03650a43810348b8e154c05ce847f2a54d09002967468d834c80d8c291108b1055114dba4664567c3ffd8bea8b67074f83b680f0c0fb203f803cc90b5445f786170a7a7b7543eb514c43ea8200223f91ffec532440b0205c08b408b6045d01218121e073c076503b78100e0481048383ae90b2405aa222c03b4d8b10043107ffa16300a6889df1c639173d71383211435e235ed1a360690036d03669907c17491ffe8b1a22dc822bd8aa40d32469b282e51d7e8d1b034902a9c18a606ce036d0366c5d208bbb42e8a33d816e64c4e089445a90200a3ffd159ec57806bd235ed1a3c069006c703668165485d042dc115762cac10051ffe855005538b2640ba285d042dc02dcc0b84458a05af91654159c855a05872169918ae04780a5e1561835e235ed1a360690036501a68616e8458467b011045d5015e20cc0c57a1fff0a6a47ffa276c09e20631062f8316c1d7e858c02188e31c8a744552422545699651a2e1c8d5c19811ffe8acf435e235e91af68d1b068f01a400db40d8e06cd02ca90ba08b7320bb040162ae02b3d41720d7a422c2347808820d8e0595216e02ac2841e1567040147ffa1540593205d142e8216e00b8415614a5e8b0e82e9219811ffe88af469921a691a6ca0b9468d81a400d240aa706ad81b280d9c0d7b06cd82eed159c85d0506482fd80bf013a6171d044e1c4e022bd0d34a0b9434802a9c1af6952e080088fe47ffb148d0812040a043b810f00ea40806073fa16a80a688fff44efc4b6833023ffd8a30866a0799a16a80a688fff44ef816300862f08e0a68c4fa44ed829e82b30053447ffa16a8254a053444efc50783672367d1a36069006cb8351d46cc14d11dde44fc114c0f47829408f2e44ef030fc16341ab80f250fff42c6448887ffb13bc1e5607980777816a81ffe858c21f51123487d8e2521ffe85aa227523c2c0fb11366080085d247ffb136889b2895a04ad810c409a28d5346ab2346c0d2006da099e01631e57410c5e6b410c616643ffd0b1495ba14d4c4a544ed8279813ce08fe47ffa16a8899044c6424303ae90b1804315ba107944218bcbd87ffb13050eac0f3742c644a78200223f91ffec4b442048102810ee043c03a9020181cfe858c0218b21287ffb12c11fbc058c893d0f4b07ffa163087d4448d22541129923e1123e1dde8431583b43ec71e50b5f890d0df346fb21b801b8e072126bf43ec890f076c078581f601fce24e043cc2365d1b348d1b0348034680d9c0d7b88d50d1b068d43ec8200312282e941af129464722757cf22e152c0a97159543ea87d943f987df08fe433023ffd88d08b6702da02da81d3c075003b603b6c1e1607cc03ec03f781fce05aa114c017391b2e8d9a468d81a401a3406ce06bd911a86e041e62470443eb711b2298033023ffd88a28cd303ab03abc1dd40fa607f5016a86e0444451e6f08fe424403a3d94743ffd16e40551169d22ca9267891a90d8d08fe47ffb110d08b40486048701cf01d940eda02d50dc081d7496e60218ad74901d83ffd87da899b221e816aa21cc21d81cee0e8f074fb702842b91098885c44312215a1e181f2e0fb28845073e03a403a5a21143adc1d960768884544271b81228dc1f1f108a1dfcdc0a1d4e077003e701fc1b81423fd87d4441a448f8124087f243ef15fe076a8200a23fd174cc3ff2202210f808800491040d90fe487de0e9a458d0823c413eb87a0abf2394d197e8be6037103898559d0fe487de370247c9b0fe8b5bc1d442d6ec3f921f783f291634f14e08008534522f8f43479fa4372219010d1914f4434c2679053461898fff842bc3e89ba20400986f0400868fa9661c4b43ffd0b5443df474f81e181f2e0fb203f810c2c799417490cc0c308022a10f41176c06160617030bc0c300cd603a903a9c0ee007ce730343cb451b83a3c1dfc430b1e550400447f30f0108120876043b810f010f4087b0244039de180c14d1848843bc44efadd0875d90ee11dde95965ba1053447ffb0c2c0e80435a61b910c500a688ba6479722c686162209f5c3d082685de4209b104790b2c5d880e524729a47b4197e8f26437001b880df006fc038101cc80e700de706f7838981c5e072c039b109c81e4e8a1f21bc90df114de0a73099e2d1f80db487914457a11611a36044a0220834ac790409b309fb026fd17ce325a239038961d5f3ca1829a229a9294089de03c92f4ed14fcf5ae0800853442e923ffd79fa3d0d122f82ad8170c4320056522b39154e055405dda17d82a8e081a4226022bd15fe8a7a06c32411dc50410010a68c3185e7e8f43448be432021a3229bc14e60a77053d04cf128c408af46dd211301a4e081a46a525d38200223f90ba4b8961c502f3d91b2e86cc46cd2346c1a3c06900351035fc1b0c06c406c702b4826964328456382adc0ab80bbb440d22f4c51e00596422b21191057c10010ba48aca498d215500bec081a42261038829a215442b248acf453d07a1179ccc27a1b2f053447ffaaff01e5cb85f1c0490c250d0c0d0e0537829cc14ee0a7a6e81053444efbe4792cd3ce8820021749152c0a97074981f181f6c4776100c080b0242321887cb42e8847fa299d6100094a1615066142b42389d1c548e2b43700371c1b940732039501cc10374e20027543bed14d4c2af453f015010b142d4a15550b443dc42d4c81ad013a0b18db7e11fe8661451f014801ed4be47616602d481f2c88da0323050010a02b5ec4a5d0e0e9787af2b846d01918503cf91d16a50ae2195408f2164d0b4ea15a0fff853522a3c7eea427214d486615fdba2b58828a85267adb08da7bad140914d50a6a47ff01e311a2e1e4268a48a7e2b190646046d40be87ffb0ac07c8e85aa0fd505aa7c8f0476142d0b1e4599208326c108da62010caa85570ba6460b030785e7d09d9b5a4fee05354ca3d02d419851b7e8dc643700371c1ca40e672a590a6a4330a23c827ee047e43382293dfc7c3e2d1fa4bd986e650a6a47ffa2d5816a605aa03f1228d80b1811366bc70b1b79610e66613a8b4f8200223f90db48db746dd2346c0d200d2706990347c1a9408af49a7811617b10245a0ce08c562d7f0d1b0d8905be04478578850ba5b9c65f41b8838f430fc2996795a14d48a2e065f2818c65fc23fd0cc28dfe07290137918d4888b062915ad8330a1c080e64d0aa1a149c0e18d50a6a4323028c865fc19850e0407320a7489da87ffa2c5dc2fc17490cc08c9a0327019b10c782eee0ba4b0a00cc10ba64306018405e7c19811ffe85d148f905d0860d818c00c58062e03049e56829a21e5113be8cb208028732437003838140e8501441d81059109e042807ffa17280e648e664733a1b800dc40dc7071b839d81c2c071e070590898844609ee5b8b868c8330a33ac0cec2cea0cc28680067f85a8853523ffd129e054104ab825582138976406ef2377d0de086f1437921b800dc40dc706e501b981ba40dee06ff038381c9c0e520735838181ce40dc6037f039a810ae13600b5b81630080088fe429a23ffd83c48816040b81218121c090f076f03b9c100e048103bb23ae91a1e051405ab0277c181c2d9216620b3411afcae0e069381ab04d3410050a68866147ff03ffd838e8a7a0acc0277c294089de073f81e501e660f3703cd03cd91e74879245ab10721613e0c3f03382dbe818a458e232d277161ffc0fff60dd9059d833841a207fb83c5c1f3e0fef07fd22d59f23c100111fc853447ffa102408140877021e012240ea407560403012081d648e7f4455a343c0a280b560607034cd62ca20b9468f0b310ebe42e9982b885e202ef1059d833687c6829505d2433023ffd83248bb60335033580ff48b56720708fe429a219811ffec184428e028e80efc07d1119621f510c040b56028a22c98330b05c41ff607f6078f8f91d7f7c8ad609b8a1005191e0a07441d8e211082c8448061f06ab13c60533e0a688fff468782d580a281de1456b0b62d70b03c85795f053447ffa1e600f280f33079b83ce91e560eef068782d59e6f42e9982a00bcf43240281d09740bdf1e5e81e451ffeadd045ab0f5285d32198518640c3305df030a863343ffd0fb00fb603f122d59e17429a98210047e423c023b811e441360549a38791c3e86e00371036fc0e080e0f81bb040145352198514a641204370037381bfc0e0e021d2dbb910760e0b4503a371c191e0dfb0733819c10a6409b318928f528200a23fd14d4866146df837780df80704039901059124cc0dd441701c211b8e06f403800cf9916fc0670429903d991366312568db08ff4535219850dd88dda46eda1b800dc40dc706df837780e080e3b039081cc81ba60de7070781c700e6c07100549b037481cc050159d1827b90ce08a5f04932e13916fc0c3e19c637f585d321985191e0648033822f3d0d04068402b005a88200a11e011e4041644f7027fd12e63d4a174c86614619030cc0c340bbe07fb23f5d80ea3fca204f223680c8c40a8205f21bb11bb486ee437001b880dcc0704070781cc60094100508fc8478205b21b801b9c0e0e1798843a8200a36fc0e080416420f0dbb91c1e8709437101b981cbc0e3a032f22d182ce429a90a82109c5b8a037790de086e006e3838381c17004a0a688f7342890f6e80f4cc07b4371037681c2c070e070f81c781cbc408e07c32f661a72429a911e40caa032f302110a82109c5b5a21bc1709813da14d48a93423f2297c14bc08d60236016606806c38608028def06ff81381137c883e097905344535214880a880a7e1ff003dcd0a243dba202e03e1911e40caa203121bb10dc007040385013d9b5a411f911ac2ea44370037380e5d00a26d083d9807afadcc90c0421f1463321b391ca48d1b0370034c80e043d77115f0534453522e990cc2bfbe4619030cc0c34075403b882ef80bc40ff647eba1f991a2e0a361ffea1b801b9c06ec06f3037b81bfc0e0e072901cb818cc8602200da151014fc402807c3214407b743f761fef8f738200a23c81954047e432f211b00b30043a4429010a0169e8a1b58790e3ea006a1bc11b8e0e0b200901e9909c0945a444704bc846d019180cbc8501465509ee8200a23fd21384003423c023b811f4043a449321070a9e411f911b43f8f07b9ad1a07b74ff3e1b7e0dde037c01c080e08070a084e0ff7911b406461ff00ffa40a0289ee4479032a808fc865e437721b98398c23fd1c1e870843710371c1bb406f4023f2f5d884ec29a914941e9a0a688a6a47b9a13d80a243dba1fe7a148814fc36b407c32ba081ebe96e3026609d69fe50fdd80f4c8f8644793f9a8301087c518cc86ce4729a346c0dc40d3206ff81161088204e00f4d040145352fedd104e0eb3468b828d9b6fc100514d4bfa7468b828d86a44840e020883b5d08748dce5fd4bcbf83762dc250dc007216bd90fd247770fdb43f7419850e6414d75d490661423f25d440dd88670437001959752423fd14d4bf8f023f237691bb686e206e38379c0e201d665e210401447fa29a911ac046c04932297c15268e1e4370036fc2a228428082d040043672367d0da28d1b03480349c1a640d470693022bd4ba656927e24d3921bbc86f0437921b801b8e06e6072903918f42c14d114d48b1a1fa70fd45143c0510028903e2d0f7888f2046d05d447eb0047e42a0815102138aede5877a315d855c19850dd88dda437001b880e6c309f7adb3dba1f2d227bdf9ac23fd14d48a8a054702a48200e873247332399d1cd486e003710371c0dcc06ec06f3037ac1c64071e072d837180de43e971ebb04274ba8c29a97e048546053f82a180a2c0f8b5f890dcc90c0421f158778c398413e86ce4368a39491ca68d1b069381b800dc40d32069301c080e420732039c037fc1c5e08af5b7884dd81ea4bd341ecd053447ffa354d0d548d565a738346c1a3c0690100aa364c1b340a46052382de831822e7e11febe861f5923d49187e3edf084e0fb6111ac046c0493223b87dde86e006df837a80e300e3b072d3e978200a29a91b9c0e52031a210e918a6084e021403d9969e40f8b452f8e03161108dc70ded0a6a46ef21bc97a9486e003730293d76b423fd14d4becb4370037380dd80dfe023f211e011dc043a449322939b7d429a91b7e07321f60811f91bb68dc7039506991149ef56e080288ff4535211e011dc08f2020b224991f16855802df0293869e43d5b4abe8f66847fac3bc61cc209f484e039491ca6872a437001b881b8e0dea038c038ec1cb40de706ed8fa5c08fc88ee0479024991f16bd765a722148869ce8056080288ff45352235808d808fa0493210590b90084e02b08c221161c914902d42297c189c32be08008401447f223fd0c0421f158778c398413e86ce46cfa1b4521380e5243952346c0d200d2703700371c1a640d47069301cc81bb60458422083d49187e3e61023f2235808d80926420b224e808428242080284780477023c8082c905c041d9b7985352f9190f788602028c023687bac209f47292394d0dc006e207a921bf00e420dff061f829283c24f71662023ffe08028a6a45d3219851ffe8b5205ab816a816a63e2b4639818e818ec0bbf07eda1ff91eee8d17101d823680cbc8e5e4371037bc1c1e2f35441d850287ffa163008028a6a45d32f7f51a2e203b1f0522a6c153e0ed207d7a3dad11b4064602ce238dd0e388e3a437001b880dcc0dde0382038ec0e640738070f839780e12109c19de34528200ad78d08a8040e020883b5d0ed48b1a116e2d7b10e4286e006e7043a853523f181fa487bc477701fb916340518046d0f7587bce8d5346ab2346c0d20069a07a92f71518a60f66422c2dba0457c29a9134cbdd707b3212f81ea48f8b461f829287b8a88f20314031382ea21aef1ead9dbe8629bdc68200a29a915140a920803a1cc91cce975143700371c08f006ec0707037181c1636ee082d0f524535230fc14940634576f01ca93c82909c06e3811e01bb611fa0800853442e923ffd14de0a73099e2805428c406da46dba1b711a3606900349035380d780d9f1883887c4134e89a6575e22e687b3c8836025a0a2d8565c10010ba4881a425b2212c17b62b2e080088fe429a2354d1aacb4e7068d81a40402a8d1a035101a68148c0916422c222bd112c08861035134f022c22218afecc2846ef419585d48b0b54370039c91ce68e1e03710371c1c140e1727ef044a09d905be68790ba644530172013b4894e584402fe808f413320ce0865634e10a6a45d32198518a6053217b3219c1111e26c05842878a80cf484e142fa02acd191e12f2174c86344d322314c17ee0b7b0d5022f7c191c067a4735a39bd0dc00dca037e01c041366516a174c8dde4378ac3bd0dc00dca06ff039480dfc0634462982fdc13661aa045ef945a847fa29a915268a4e0493222985f06276a08008401447fa314c5f2a09da44bd8267d096409660270a223c111c0926420b224e80842042a040d2ba550ce2520a114c249a0c04f3ce16341f5a1e0c8b1e058fbd0886f9a37d91bee86e006e3837280e420732039501cc02128164618cd06bc46bda346c0d200d9a79b5040042e9212b012b4095b1c8085dcc71a4099f0ac827481e0fc1b391b3e8d1b03480365c1a8e0db74aa911c81c4b0e271c46c17491ffea59a1c2f896cc0ba285d04da4a346c0d7896b22ee6f04a239038c6711b05d242a882b29156c0ab70dcb02eed17a6aae2757c17730bb93c3d87df3cd687ffa1629c60454e80b584d861ffe858c71cf1b0d70cf05d24330234691a3e8d26468d81a401a4e0dae06db81b4443ec0cba432e218f818f4c2360aac0abf1e5b856884f30f5286e72f2e837443a3846581e5213cc3d2a0dc00dca039094688713a1c511c5486e003710371c0e424e1a61cc4d82794814d21a8edcce187e56160a6885146e7b0cbb4e08072e8535228cc4d7c37cd70f037da1e6e8ffb428a1b4d9e450f26d1dd43c3d14538f218777417490cc0bc8b1e47231b818de0638063902ea8175e0cc606658af0079bca29c787a3c861e75099b78db0eaf1e1e8a29c1d66940451eb0dae5b9b06d882d614bb85352f1cc78f82f6604ed2be0c549c23fd14d4891704938293836f2888a4d7c820b825e429a90cc28a4a1ba0a770c5d36bd9a78463c2e102c023fd14d486615e268f0bd16d60b6f03c303fa8787a3c1207f723f291a2e0b1a1e272f0d408b084411e2aa30fc7a5431ad29562bbe1b7eae714370031381ca431aa6e321faa11fe8a6a4330a28f80a420efe07d30f0481f268b1a1e1e83ea91a2e3c3c5e1a8dc647cb4ee49dd0c1161088207a0461f9e0e8629813b12c6e31aa1ffe8d32469b2346c0d240d9b36bd1d20785b0fbe71cf05d243302f08518dc06381df303fed7848aab8782b380a1fb505d242ed3ab89e0e2f07877cceffa1636307c265308731e090ef98782e39eb1fa50b1a183e16b787fda3f3d64e43d3e080088fe4b1b0f02d701208af49a7bb5f8200217491034888605530116115948acf46992dff417dc0d1b06bb0abe8200229a90ba48ffe078d01010101c05d605d903c7d0a3406121df5aefb13d08855106cd2e00c567ce0283c243c197784045842208e6a8779410010a688a6a42e923ffd0cb00d0f0f4085dcc757c3ba444ad012b81e34040404070175817640a331dd2a2b587784045842208ebf114d48c3f1de203bdd12dc0a4a1dd3a13855f30c1e20a688a2677630fff4699234cd1a6cb7fd122f8346c1a3c069206bb01ae81b360abe02e8a174115949b48155708fe422c26d9d0d988d1e034b01ac411149b83049589f68535225b8e6b469307834ee487742bb8f1e9f0fff58458eb0d3d0e8acf5188a1a691a6c8d1b034801a480dac06d806cd8ede82e841749175e0ba775ed05d2433023ffd40b03b72430107a1d159e8d32434d234d91a360690034901b580db00d9b02e82ede918dc0c6f196d053442e9219811776b8b502f6032d9758a32ea080088fe42e92198176128c6e0637818e018e40baa06630332c768608af422c2ed69110c134f040d2211c112c0aca448b25425677c3f3d187e3b55444b8c8703d8c10010a68881a441901108105e04181da387589144c09fa465ba1ac51a3c36be0b2cab83036325425ce6c10010a688a6a47ffa34c91a66869a469b2346c1a3c0690034901a881ab40d5b06c301b500d380d4f036c0366c09b01b4d42e8a14d814540511051301f1112d40f7645250ec681034bb1e0e7a216e9ce6c3ffd28e68b770f4208cf847f23ff81ffe84211d8622ddc3d08091647ed22258534c383c43120262d6e8c3f3d187e1e413881053442e925e5461160bbb4f43a2b3d712805ec034d275890d200a263b6f05d25d7022ebc17640ba707a9214d10ba4866047ffa30183d0e8ace5c4a034cd0d348d3645f9834780d20069206d581b601b360cb6432e2174519cc65020800853442e9219811ffe8f4f07a92eb11101c0bbb584587a1d159ea3115c5a81a691a6c85ec068d81a400d2406d6036c0366c196c8cba42e8219f09a9c3bc8080085d2440d22eed6116953e0d9c8d9f468d81a401b2e0d4761730a6a42e9219811ffc0bb305db030ac0c2c0c2e0617818601d4e077003c501f380fb807f007f7a3fc80ba80bae0663819987202398144cd828cc74601d2002002e984751e8d32468d834681034a82b07e5aea413904c1e21634e60a11fc853447ffa22bd08b084411d3fa120050d604420a5c03f2d36ce8f4b4687830fdcf0423f974d20916449f810010a688ffe07ffa3d2d7358081a468d25dc91a360d0f069581af01b2e06d206078222931b8173a08008d4743480347c1034a82b07e5ae6a87a5c10010a688fff42108100874b48d0f73db1e810bb983d2d1ffeba4e43512346c1a640d970457a1161737a174674780fcb461f8e920115e889773dd0fff4699234cd1a6c8d1b068f01a480d9406ba06cd8174573ec174211fc8a6a543582459127416b74437036fd61c286e004ab02939005c100111fc8534453523ffd14a6054207a5ae68473968d324699a1a691a6c8d1b068f01a400d2406a206a90356c1acc06ca06b501ae81af606d806b90366c73d4081a5cf6a343c0ba285d05cfb22ddc3ca0091647af212780a640a5e03e12314c0a221c11029f2149173f286020567232e9109609f2141506614633230f8e7c423f91ffe8fcb461f8e7bd090005ba55351e50190e0f5e83fd2184816bedc0a0800853447ffa100850560fcb461f8e74973bc8d0f03fd21849938c23f90a688fff42e8ae735125c05ba029f23f590a2207fa4309380a853521f0909880a5e04e38f5e847f2ac9848b414d11ffe88af422c21104737086a2468d81af01b2e39a846878174573580400440d26d9d108e0adb15950400447f2e6b010348897044b03d79122c8c5304938a1ac3d14bd9a50560fcb458d030fd81a410011ffc06bc03690303c159ea31135f7053447ff03ffd1a34868e468fa1a452ee48d1b068f01a400d240d0f069901af00d820d970369035dc0d900d4706c581fe9115e8458460781848159ca31112818c38cb5bcc398b5bc23fd0a688a6a4799a277c5ba086021c81ad7b118340608068b828d80e428722472321b800dc40dc706ff037ac0de00dfb07338427072a01e810f43a34c90d348d1b03480e54d0a20051203e123dc972aa1764452f82978124c8f5e44939e508535229287a5c1001496826dc103505344535229bc14ee24b412f28e4a514fc0f4b447f223fd14d4866145270293c124c8670449d0245950d60fcb461f8e4d81ebc8c52058d1e56820028c1810348d1a43472346c1a3c0d320357022bd4baa044a179787c2820025d911e96b91907af226cc460c081a468d2346c1a640d53022c2269d088204b209bd0400447f223fd14d485310d7102499124e09165c83820691a348d1b06990354c08b089a74220aea9936e222580d20069a115f053454220fff853523ff813b605481c7da9bb07f7c29a91ffc38f2425603bfc0f04078c44f38a29c3bc429a9719e89e704f30e3a50cc08cd7078581f61c5f487e471c6840042e922a58152eb0560a68b87f1c6da29bc14e60a7710438a3a83c8c10010ba4b8d044ad0256c1ddeac104301013451aa6b7361aad28a70f230a6a47ff03c5c1f3e0fbb145383cd909e43d3a51d614d20ba4a59a02a885d7115948bd270d506a2036d25549453879886f9a37dd0dc00dca039901cc00cc28b5a211b040042e92e29c71548acf456721a4015740abb068f8367d2984351c1b340db76ffd06bc46bda346c0d2006a2036d03669bff43ffd0ba285d045c5388583672367d1a36069006cb836dd907c347d2010a37e0800b88d4567a1b390aa80d1b1188881a820021749159e8ace42aa02a9c1034855e17770b8b26b730ac08030ba642f9026ec3114227c493414d10f0207dc03cb2277d453c1cb91cbe86e006e381cc80e54c2ca0cc28e3b0399053a833841cc80e7007360388339f847f2122194742fb85ddc354d70ca355a14d49e7e36150d1b034801a880db40d9a4b3d1aa517770d1a468fa346c0d200d9706a3836dd2cf41f61c24c1d4811fc853447ffa12240eac0eb243a62343cd26429a90a504dba1b8e382e08a408a661c3076c078583f781fce07f65270269fc3f242dec0c3c558611fc8486076f068a0769c73dc11fe8a6a4330a5add10ce086e06dfa1b851b8c86e446e5a1b800dc40dc706e501b981ba40de606f9838781ca40e16037801c180e48109c1c0aa29f80a600a5f03382249916fc08d6024e2e05828521126187cdd3214d48a935c07223fd14d48a4b081a30b4827b023c850b4382c1c2e543e0b64c9de1a648d36468d81a480d4406da61e906906221040042e922a5c0fb04c3e51ac3ffe1ffe8d32469b2346c0d2406a2036d0366d46b4112411b612721ffe85aa05ab074806f8eb7c4593b814d12d6e88670437036fd0dc28dc643722372d13bc06e003710371c1b9406e607a923d990dd80e0e070f01c481c6e0e4f07290395c1ce406f0073381c180e4830e3484e02c686f14379d062985ab5ba64dd2115ac37c31b8107ee993b83c7c0fc437840e41029a910ae16b74433821b81b7e86e146e321b910dc006e206e3837280dd80e0e070f0393c1ca40e7203780399c0e0c109c1bc501ef11ea4b79d0549add316f2810330b990c3d47b3429a90cc28a7e05270293c61c2867042e4018a1ba1414d114d48a531b8aa287c1f1688f2052f811f911acc38614d48ba6446d0563108fc8a7e6ec30a6a45d32148810e416b74433821b81b7e86e146e321b911b9686e003710371c1b9406e60376038381c3c0e4f072901ba81c6406f0038b0399c0e0c0724084e015a81526b758446d011f911e409ee04ffa140512dc0972064782f3d0c4470da14d4866147a92dd3120661732061f054710ce08560034202998a22c3199389c8c4e202137452d6f16b75b8103f4916348b3210bc085a1035134d2a3927ec14d5045849a782218ae0c174943ec15b25878a1971134c8bda5e8f0d1b034801a881b34c2e60ba489a744d32817d12ced3820cc0866147ffa354d1aac8d1b034801b6831820d9a033622e7d19ec05b80a50867085ad02df82322867a4a9a8e5e85ad315089f3914286550a1b862989d69b110534853521cb91cbe86e006e3837780e205d7614d48541084e25d909dbc1bb10ddc86e0037301c840e640731232316b746dfa37191b9686e006e381b981ca458ae0802883b020e04e186ff237fd0dc006e20399039788c8c1001097c08972b290401441d020ec08fc89ff447909ee844b8226994ac29a92ec835ec08a124edc1cbe909c2a950401447fa29a91ffe85aa05ab82d4c6bc6843e043f021fc0e7c0e9603a80206c0820091b03a72d81c6cf8899b1b572d7b10e4287224723a1b800dc40dca06e701bb01bdc0dfe0707038780e5c0df20703038580e0c36b21b48a255c21d432a811e4143214d48a7e02a08d148a14429a927ce1142490801cb91cbc8e5f439821b800dc40dc706e501be00e0407040385037bc1bfe07100374010e912ae3691453f050a111b413ac423f214204f7414d114d48a9342910da240e8c85101b4214278655023c80a18847e44ff04f6829a214a85d0484be100a84cf1134cae9e1b6f0534433021d010c2413e708a1299902420072e472f21cc10dc006e206e501be00e04070403850386c0e4c0732039c037fc1c1e072806fb8d82c1d0eb6271b2401d1913dc363d02950d9341d14b64f46992d1f91a360a47036d01d090cd88cf66bd730f515fe0e9a8330a2368613a0670432930b58535232a811e4050c5467a13d909a80646046d0281d0a8811fa0a688a6a45d3219850e8c89ee050f83a2911b413ac587c2c2740a8804d404b9019c108fc8bcf432901898269a8b470c030a6a453f029a96c3885306c110d32469b2346c0d2406da06b9140d85d32198514ce8cda06838319918d4b60e42ef0d83d09bc84d402b01073858d062285d322f3d13345c1e14d49e4642990d7ac3a1414d114d4b5f903a02184827ce1142439721b8013bc070203a123a1d2a3ad7ae0a688a6a427703a1d0e84952a1af6045090e5cb5eb4370014c818a4be1225702e9a0cc2872e472f21b800dc4073206ff84fd8338423f90a6886605a91216d016d40f0b03ec0242c0cc80cce07e9ad7500f3089df6ba7061264ef053445352266c6b8635a34289014401ede87c04323032a811e43574432f2150414bed522174cb5aa460d01820179e87214391239190e4886e003710371c0dcc06ec06f3038781cd60df20703039c80de00dfb07338372c2138d11a27ce1142533201cb90dc007321948b2d48200214d11ffe8f5b5abca18080c0c21f149f3845090d9c86d1490804edc0e5c8e5e472fa346c1a4e109c037001b881b8e0d3203580365c1b540d2603820383c0e2004584457a2e7d0c80336c044b829cc1ede881a44b3020bc4fdc14d16ab0357403e0214a9a9fc32a811e4356343972397d0e6286e006e381b981bbc0704038501c400ddc109c02862563027b42e990cbc8cbe464501820179e87224371037c81c2c1aa114370a6a45d32294c0a82353f03e02297c195408f21aa40d3e10cbc8cbe4733a32280c106ae611fe872e4398a1b800dcc0dde03770249911ac11fa097c09a659a08354d1aac86ac468d81a401a4e0d3b06ad0356c1acc06d6034d035f8080085d2422c222bd112e081a4473820c8141e84d80565a327d0bf080d6174cb2ad19f2218081834060805e7a1c850e448e464723a1c910dc006e206e3837280dcc06ec06f3037b81bfc0e0e070f039481cae072e0735837ac1be40e060387038c80e3c0e720378037ec0e2c0e670383038d81b9634cb68530a6a4330a14c0195406704643865e847f214d10a5404be1a722d2791aa68a46068d81a883cfe4fea0a688a57052b34dc82e92817d134c96530693213041a4e06d1177708fe47ffa354d1aac8d1b034801a880d94069a06cd02459115e8458424b0ca55173e844c171d08ff453521985213816b51a23026cc690a8522053f0563009ec34bd5a5414a0829a2d261696a34b443bd2821d682c052a1df5341668d134ab027b01e840f3c8f3b429a2d2790a5434161e7d08ff453521985149e0a4e0338224990ca40b9204770197908fc8598169d04004a3108054134e89a644b320ae829a229a91e560eef03c92563009ec0f265a0b03c9d143e052a1a3f0c3d41e5c8791461f8293c1634699214d48a9345298d148689e14a01a3e0791829a2519c7ffc3bc80f420401447fad19c124c88d6023f2cf99109e08f202df01059105c0f3b479f23d1961ea93d7025f145b9a2a05348200a23fd14d486614533023b8094c094a0338211f9190e33a60236015a8082c885208a82317818ae161a0a2005121ecf0646046d0bac032f41005624a0416425e0213c137c847e461f82358a29423fd14d486615a1d82a4d0a64053103382249916fc08d667cd04014535229f82ac00416441d011f911fe8a6a4330ace7c11dc08f204d90249909980528100b0670829a229a91e5e8592084e0277c682a8522053f0cef009ec0f6e42890d06967283d1e0a688f5a5a0b0b9e87bfc23c9742c100514d486614549acff468060416441d020ec08fc88ee04790299d13dc0cda0329027fc192c197a08028478042901699169e8caa610108ff4535219850a640531052f019c1124c89ee19d20100511fe8f474d710cfa408fcb3e64427824d83508105a11fe88d3049994be8200a55ac24e429a90cc2b3be4390a1c891c8c8e47504da1b800dc40dc706e5038781ca40e57039701c380e3c06f00733838d8197e8cbe49f381648213814e80329032a829fc0c96433c033b815268c6646298299d11dc4676656613b7670908ff45352198514fc0a4b02930ce29124c8670447711a7847fa29a90cc28a9359d3019c11a0e0a6606332249915d40aeb61710b7b0643a00c8235309d847fa29a914cc05302b4f08ff45352198567288a7e0299014c40ce089264643830f89b7423fd14d486614549a2938149e09264af306708a80811b859d423fd14d486614549a292c0a4c6a4215e43291084e099902d6a333348a1248400e5c8e5e437001b881bd406fc0399037fc65a809b319a98528022fa0ef207a32cd419b3429a90c8c158c446d0afe414fc53e6115e8d32434d2346c0d200d1a06ad0356c0d9c0d5603c8a3ced66aa04d803cf2408057f23cfa0a688512620f04015089853659a6c112866480f3b4200a23fd14d4a113020b2213c08fc88d6046d0249928b28a7e61110d1a46932346c1a4e0d530368887c44d3435fd0d808d1b03480354c1a3e0d9f620f0fae0797a1e101f8e853445d32277c66500c6b463523138b104cc11663632d407ad2c3d51a648d33468d834780d440d7f036102b4d94ec1005174c873247332399d0dc006e206e381cb80e3c071a065fa32f90b240ca705e7a17c018cc8c5308cea3d69109e207627af053445d3222bd26d80d324699a1a691a360d1e0348034681ab60d7f036701b680d840d5605698cb950e6486e00397032fd197c8ca7065502f3d1efe8c8b02880c41c7b7446450e5c8e5e472fa1cc50dc006e206e381b980df80de706ff81c400ddc32c9196983d6918a693a265968c360633231180b00058108158b2787bfc15c52744caae08008401447f223fd14d4844104430221c1e8e881a448b210841274041644932234c10760a4e023f21385624a967013670dbf46e321b801b8e072e07339191830904748b5bc10010ba4866047ffa15c10ae28aa602a902dd810348bbb433622618188e272e11fc8fff49eba2268154c0886048b22ddc56fc100111fc8d1a03512090858d0827d41369992080088fe47ffa102408140876043b810f010f4087b024481d280ea408060405812106430899b03090c9d916a405aa074da48f0b5bcc91864ca074c43a0a30fc080288ff458d0bbc8413eb21c180ea8b30111e088e049324d0183b419811ffe84564699234d91a36069206ad81b681b36133c0f42017450ba08e9b45bb019b10cfc0cfb04e502d6821a20e86491e04f9c18a61142463321cb90dc007022da90534453d0c90991141639849414d1174c866047ffa115913bc0d32434d234d90e828e86468d81a400d240d76036d0366c0ba285d058b307a1016ec0e9b43362314c170e0b5a09f385158179e8beb055f131a829a21d3113bc07414743230fc1634301d444782239822414d11ffe8e7f58faa16a813be320a08ad0acf4553a54b833023ffd0ba285d045b991b1829a217491a648d33434d282e51a360d1e034802a9c0d9c0d4f06ab035ec1776a1f1056722fd8134c84d1428904b6874da2d698f741b691b6e8d1b03480367d62c414d1174cb1914301030680c100bcf4390a39190dc00dc7071b839480e5c0e6718d22277c6328133c05790c72c0a688fff44572c5951a6ca0b9428901a480aa0074446cd8191811b431510ba306604330a3ffd16ae0b530457234c90d348d36468d81a400d240d3b06af035980d940d5606cd8239c63660670467b019b1171c41be0a68866043388321c0cd8865e464b832a81d168510052b8269d28448506427c09ea83a622c682dcc08ae46992346c1ab6319646230785d18a614f84643832a832f418d1187e1d060db48d1b0699045698a8248f01634053443a62277c115c8d324699a346c1a3c0d5b036701b680d84053442e9219811ffe943e09f3845090e5c86e003810c5ac18cc8c360b6a015c50ae08e8645bb015480cd88bbb452d0311c4e5431180b020c5302c00b278a7c44cf18aac14d10ba489df0457234c90d34a0b9468d81a400aa406ce06ab035ec1776a1f116628ace833023ffd0ba29a4d0ba105b81675310e022a0c44d13360401447fa1985626c8b6b02db02db8287c0c6b46352c48d0dc00e370397042e10e4486e2038f0c454082c846c020f0b36847fa198540868a3e029001484123413ac0a1f031ad18d4944403d0230fc624a14594a2114528200a1070d5142e991c76072108a1239790dc4071c188c22e990be005f128ef0bcf45fd817f89d8c11e00ac2169a622296b71e6516b7621f0da6181f0f2a40870dbf46e5a1b800dcc0e52039701c909e1c10010ba4a1f10b298269d3ea6269a0b18a29e11fe866145b582db80f708646519d10d118d513a80a010646065fa4ea028145ba0a534366d2cf4c37c7ffc1b983864367c0db0c3921bbc86f0437921b801b8e06e60729039181cd469761b8c962c25b321f619750dc64b161a568200a42c447fc2c5944bc216cedb419811ffe8d1a468fa346c0d200d6e06c90365c1b5c0db7065d2c33c32e4c328535418f00c7c066c572e019f05cf42798779c29a918a630bd031a239491ca686e0037101c081bfe09d6453f09be853521508200e958313ad24901fff08d6093908fe449f8b8e831416bf84d7a13f850b48274330c1c455d168dca03040395904fc20ec4bbc37791bbe86f0437001b881b8e0e5207390391826ec18d223dc18d218f6c23a14d4861e5d8d0a6a429301910280c1bb11bb686e006e381c840e64072a183c1a5d97cd8be8c60f02fa934bb0c7e0336219305ddc174918140c06177708f320910e2e57d90e2f8200a111816fe049c441f9561847fa19850d0804a614cf0dcb496ca1b980e480ba643052f9c8200a23fd14d48ba64330a39491ca68e56437001b881b940dbf06ef01bf00e3007210399037fc0e2204164493226cc200e30594627018a0179e8670425c14d88200a29a90cc2b04f42a2029f8149e0670574aa2e4cf07c23fd14d48ba644df212e0179e8562058721298128e09ab15270401447fa29a918a63036472921b801b7e0dde038101059124c84510263161c8633a1828d5f429a9603a854205450401d5f5c873247332399d1cd48c53037001b881b8e06e60d8a037f81c0c0dc60379013855f88133713b5301017d32be810c688c6b43700391918a6060e06ff0371c3c2e8dfb42290401453522e990cc28e524729a1b800dc40dbf06ef01bf00e040718039081cc80e700de706ff838981c5e073617de0bf285fb28c5317f28138512de04b8099b81059179e9b7c44ed2182814fe05320f15019c10af0867a4f15a2ccc559c23fd14d48661453f02938149e092643382ba5517260d0a45a50b0e8200a2e990cc289b3176a24fd8137e867044b7812e00c500b93020b22f3d0ac42c3a0802afc404d98bb51137e84512a1d0401447fa29a908a408a6020b2249912debb1608028a6a42a08151009c084e144d9a25bc266e0c53360506e003710394d7d3430297acc401d5f2e873444d9a372837f4399d1b8e0dc634b1072103990401d7d0439490dc00dbf34b10ba6431a231ad17ee060e179f072443730372cd2c46fc4390c29a915147462080288ff45d321985114c0452049321059111e04e144bb01080179e8aee536002c1c269a19c20e0413b2080288ff453521985149c0a4f0493219c15d2a8b93174e010a8b39423fd14d48ba64330a2938149e092643382ba5517262f2f047583429161c8bff09990a6a57590661847fa29a90cc285310299024991bbc86f2437001b981ca40e6a0a95863482e9219811974865c463f031ec19360c9e4029040042e9212b01cf60eb6077f81e081e1c078a03c72f4682fd0bbb88dba1a891a8e86a4468d81a400d240d53035e0347c1b3e21f104d3a26995d6e0bbb57339e6a8535279150a048a4a12ef083b140f2f2e11fd04765d2d06a203530128448b423fd14d48ba657458bbb811fe8a6a45d321985413ea03107292394d0e5486e003710371c0e420736072f82f3d19160cbb4653019c10a4c2e9a0eda8a93853522e990c3c0c3a0f0b8bc045d508bcf4298032980e4497644371039c9772429a90cc28608032a0827d1ca48e564370037280e6407380388819c10a602ee415270dde573ba1b800c10828e18340bcf574ba1c850a4c06e00549a39ac14be2e9a124d08ff4535229f814960d0a45c9892686ef21bc90dc006e60729039ac1cd41ba334c90e5207351a64847fa29a91ca48e53437001b881bbc06fc06ff8249913660a4e09c106fe46e506f182931ba3852704e186ff237fd0dc006e203908394c5cbe8c4e0c6905d2575a8badc1776ae67096d04004f7805d2820025b5d12cc79aa0d1406880ce10a6a4549a14050a1227ba174c8bcf4d4e8614825904e185d3219851874061e2b0308ff46ef01c100e140926427b1c5083480367d0f8c2e4c9df419c10c3c064405bf867a8f0b9e5685c9894e8330a37a80e64094e45c9867085d321985179e9e564aa60e46870f21c450dc00dca03908395972fc37c81c2c1aa1142d05344295012f80a7ca01504d3235b934fa87c60a5404be100a89a686ef21bc10dc00dc707290391972fc2e991b7e8dcb437001b981ca4072405e7a3068187431ae080085d246ab81af8134c89a745fb020d82b342e99413e8c1a179f08fe429a219810cd88b7a467d024b829f410010ba48c0e10050b8995c522e4304d3a269917b404b4065d236b91b648d1b0349034680d7c7bba11fc8534433023ffd1aa686aa46ab2355d1a360d1e034801a480db40d93035c036681b640cba432e218f00cd8867c067d02e790a7c892e16f505d245ed817b0f3641749401e2e0604d32b8385c3884c216ea22eed34fa35ce080085d256f7820691a348d26468d8349c1ae60dae036882aac0cb89e69177705d2435e21af91a3606920367036c83cb62eee11fc8534433023ffd1aa68d5646aba79d11a360690034907a4d0d9406b806d9019881974a0240673833980a7c8b9e42500b8e82e92b79c134e8d574f3a21a480bf40db20cb9040042e922598106c056645fb02eed0d9c8d9e468d834781b540dae06bb832e90cb88abe432122cf9014c10010804084b34f309ca0f6305344535217490cc0ad7446858345c5b7e8bb702ee031b80cd00ee705d502ebc1ff68514578305d243302b6e10bb40bb6033503b794214b6485b2e1e5516d8a1db01e1628b549c1040042e92b6ad0eb4040402eb2bef8200223f90ba4a5c94403812040eec8c0e10050b31059a086bc435f235f91a360692069381b381b6406ac3cbb0534428a01f880eec0f1f514f053456c5a14500fec07e203bb03c7d2dfc10010ba4ad82454b02a5c0fb007e2456523038bc54b5fd0ed80f0b512f040056bc0b5e90eb4040457df25bf4d26077682e9217582eca07764b7f0400447f214d1583a8816040b81168116c08b7022e022e8121e073c076503b681dbc0edf077381dd0100e040602408241c51d605d2433023ffd59d6ad3a076b2b4f85a6a8ba7030308905589485520567a346c0d200d7e46a901b380db40d6b035c036681a4e05d1435602dd8134e89a64fd7866c829a228780a282c350eed0fff4f4222dc80aa2104a0d990a6a433023ffd34980776451b0b4690c0821f14367236791b3e97a0068d834780d2006bc06cb835dc1b6e05d142e822dd80cd88b8a055f0b3bc565417491ffead03435e235ed1afc8d1b03480349c1a5e06b6036701b680d340d9a035602eed0ba285d044d32b0b012fe089e115f05d247ffa2b3d159c855a1677a346c1acc06ce05dda2fd817e609a64507035591d8c8690164f236680b8417421ffe8d3206cb86d1422c414d10ba48fff4769ab2e00eec85140607080285988200f02e8a174159a086bc435f235f951860d1b03490349c0d9c06da06d901ab01776acc523f105d24567a2b3915568d73435d2346c1a3c06ce035502eed17ec269a0ba48fff562521a401b3405d15623832e91b64869206ab81af911f414d114d48a361625a2c9859268510076323ffd593205d042e102d7c195408f2065f21cb90dc00e33071d816485a7417490cc08fff506482e1d00a42d7c195408f202d4257a465f41b311b368d1e034901a581a6c8b2a0ba48fff56290b20c0ba28d9746cd2366d1a3606900349034bc0d9c0d5606bd834d911743ffd16e605d2433023ffd58ac0bbb45f58b1611a360d2f06b301b680cd8ac6b02e8236691b3686900349035581af60d36107588af8200a29a90cc0867e033e0141816340b5f07632a3d5195408f202a0013c4197ca8cf4397210a00dc06a0e1aa606bc517706ce468d834ac1a648b2a0c0c0aa71625282e40d2004584697088a96180ed682e9235581af688fa0ba4866042f603398159e8b7a46bd234786c9c365d0d988d9a468d834780d2006ce035d035ec43e2af660a688510028903b1957f21d8614d48b1a13a4227983af414d10cc08fff4d3e22adc17140d7b5064219b10d20097f0260819d00d70052e0a7d040042e92b041152c0a9703ec03ed81f7c0aca435e2346c0db4133c2ee70400429a2174957b0873e075b83bf81e16078603c403c68080805d615f7aafe1143c0510028903be957f63bde1634a3d614d4a1641de505b2429f0fff4ad1a354d1aac8d1b034801a880db40d9a4923053447ffa3c7d1a1e05140607080282b468d534355235590d588d1b068f01a401a4e06a2036d01ae81b340d7e12cf02aac567caf510c6c07f407f925c982e92198151da8c6e0637818e018e40668066903abc1dd40fa607f503fcc17540baf06630332c5494af02550cad560800853455b5228780a200514028901f111ff68f7655c8210840804040047ffa5dcc572a2ac955d0017450d988d9b468f01a480d740d8e069b04d3c08b088af54888211d49ec10051ffe85b802dd03f690b64123c0323010592c90a8cc2dc5093a08cb02d7c195408f242990400447f2adf5557017730bb9020690aa8292c15c18ac98122ca9300d4506cc46cda34780d240d8e069b292d8200210051fb485b2091e0191811b41648439721cc50dc006e60bb9037780ddc081a484e020b8278811fa080088fe47ffaaad8562a2b4a4bb985dc810348aa6044302b2908b08d32469b2346c0d2406a206bb0366c370e245a08008c0e065d279d01b5c8db2468d81a481a3406be12ed881a820027a04103488fe47ffa5dcc567209164a5c01a890ba28d1b069901b181b24045854780b7a8200223f9564c8d9746cd2366d1a3606900349035481acc0d56069b01161115e8418049f022681276928611fc8fff42e8a17410b880b8b049f822bd1a648d33468d834781aec0d93055f02de90aa82b2a11fc8a6a47ff03ffd08422a8607fda28d855e00fcf5564a2258115e8d32469b2346c0d240d5b06b301b501b3605d0425002e2c093c0506031201f1119540b5f047902c6851ea854002788a33d26da1ec6080288fe429a23ffd55700fda42d9048f0082c846c020e0ab25112c08af49b604e7c1a648d3642e8a17411a3606920250012781acc0d72029f214180a4407c44655032f90e5c8e5e437001b881bbc0de7084e16df8200223f91ffe891643512351926d88d1b068f01130108e042206cb81b201b2c05a105c705d08f422466d4dbc23f91ffe8480153e8aab116ee05d146cda1a481a6c4d3e080088fe47ffa7a0410349773154c017450ba085ba024b011611a648d33468d834780d9406ba05558a5b0565423f90d988d9a46cda34780d20069206a781ac41aac26dc469b0116129dc892b024a0133809f8568208008c0e065d279d0134c8db2442581a480d7c2b3a0800840204170a9341f9eaa7107fda303819749e7406d9246a12edc100511fc8534453523ffd146c04420a5c011610ba28d33469b216e81254092e068f01a481fb486b106b9016c809f8053e491e03dd91e9e8a53020b2213c149408da04f3030fc2ec81df80908047e87ffa2ddc297017460a688a6a47ffa343c14de0a73053b83fed548089e61e9f2969456b0a7bd540c2a35447f2a4851a3606a2048b22259416c80ec0800a9f0441702a98524a0fda5506a16e054548d1b526b08fe447fa2e990d440916449d02d6827ce114249db83979124c86e20707838980e382a15149e03dd90c8c08db54210ba64230023181eec86460d33a2ce90be82aca15e4293544430346c08b08d7f14f58d33847f23ffd09000b7714fe8a7c5088804610f24047c82002100815e40fff49a7aa4851a6c8d1b034901b2852760d9b51e304004d9d081a8535228d853b68aa653d10d1e056981b0856fc3ff8110c04584699234cd1a360d1e06bf81b081b4e0c3702b822bc8569ca68453928d1b0699034dc0d6006c60a530a6dc0f628fda44670314c0b6404fc07bb2191849dc32fe080088fe468d01a88103489164210824e8112c08af4699a34780d3806b106c70a6dc1fb485b2536d282c1fff0401447fa3f69119c123c09f3813f0082c93b708a123dd910760926472f21918274e699e1ffe855c05c582b293522173a080088fe47ff03ffd09000b7714b52346c1a340d2a069d835981afe06ca040d2a5d4110e134f4699a1a691a6c8d1e034801a480d380d4b035881b081b4e26dc46cd824bd0b9c846844fba133814160c3711e722b9915a68ac7105102bdd4aa43ffd0aa2059446c7234781af406cc0565217391576055c171d0d32269f0fcf458d291c820023ff81a340d2a069d835981afe0d8606c781b5010348ad214a0011300ab810384625225f814160474084d0400447f23ffd52908d1b068d01a8810348916422602e2c9c7c23f91a560d3209aba22bd1a3e889b034816e487ffa2ad8170c2cfe15562b2a410811f208008d1a06c78206908e00abb0b430400469901a7808b0882f08f90d1b069901b1851e011621ffe844202dd0119008b08b2a48cc0d338463811f10b2c91981a7d0400469901a78115e842211ef0a6a451b28f58200223f9127e0896049d81681103486c8468f068e847f2125809282cae080088fe47ffa34680d440d8f040d22aec0b428b3f42110109008e40b970457a24591a66869a468f01a401a9e0d8e06ab02cad1194568216be209b133208b5c99f42e382e7410010aa8082f0b2d25cf144928a7853b814d114de0a73099e280540db48db7468d81a400d780d9f51770fff468d2347d1a36069006cb836dc0ba2a5970ba105d142e8223f90cc08fff45c38171096ec4874d85432fd166e8e5e4371071c868d234991a360d2706a981af00da2a2ee0ba48d7a46bf234781a4e06ba035605778555c174943e2224104d322b3917ec2eee08008d9746cd2346c0d200d1a0367035581af621f10567a9b70134e883610350400524e0a261470424e046cba36691b368d1b034801a481a340d7b069b08c3840d4971c200496fd470424e046cba69f52d9c29a90ba48660461581858185c0c2f030c019a81d4e077003e701fc00ba80bae03330a0a54dd2040054158a1d51b2e8d1b068d01a88103488fe49cfaa1aca86c23f9508ea85103fd24f5c1ebca85b1435824594076a1a6479c8887207f040043512351d1a360690035e0347c10348847062982b2918d4855114290fd6847f23ffd127e05ce45b90314c1fac8c6a501d816c901a423f90a688fff468781450181c05d042e8a9794127e417a0a688fff542081fe91a1e1e81498d08af4699234cd1a360d1e036108f383ca00f5e4629831a91ca4872a43700371c0e420732072f829a9146c987a11be4fb60aa283fe110c103f493f04004200a3f2d15e426eb4201020b84dd822cc020b223f90a688fff53f52287814ee05360288014500a24177303e121fe91ee4a31207eb2155015948acf42ad026784ffc273a42e821745127e05ba048b235191a3c069803570271cdc2423f914d48d9746cda52e11a3606920240034d83ca004584457a3d791e96844102250314c14bc0c3f05251e0c847f223fd14d4a4b4460701fe94f8c8d9746cda52e11a360692049d012001a6c1e50022c23d7918a60f4b501d831a9187e231207292394d0dc006e206ef01cc81c4c0e2f0493242704ea08a4e3c550a6a53cc89e791a3606a213dca110808b0869a4348035ec159485544e7908fe4f28024591ebc893a0629831a91ca48e53437001b881c4c0e2f13a4a23f91ffe8b2602aa02b291af68690034d01161115ea750449f816e02e7410011a6406bc022c220c85654100114d48fff42ad02b1c4e74844a13a389da10d448d46468d834781a640d530363035dc08b08abe422081060105e099f47a5a25ec187e0a360635a8c481ca48e5347eb21b800dc406fc0381037fc1c4c0e2f13b6a9db82ac285b84ddd274a174d0a6a44dfa138513668a7e352508fe47ffa24591274089a049f83d790b9c8c5302dc031a91ca48e53437001b881c4c0e2f13a4a2c984ea0045846992346c1aec9a92174c844107a5a30fc36e4857842fa0ab387eb280ed189429a9088404584699234cd1a360d1e06bb03638157ca6f107eb228d9189423f90a688fff49b6022bd1a648d33468d834780d4c0d5b06bb01a501b1c0abe5382a249c088426f107eb29c781ebc89ca4272229bc099c05d144950837847fa29a90cc28fff46298114818d48e524729a1b800dc40dde038c01cc8356e8736049322c39187e05c205c9817390ce085b805279143847f214d114d48fff448b279400b880f5e42e82314c08a40a6f063524f001ca487c24370029781324070213b50fff42dd011900b9c859e165526e914d50a6a5374227987a5c10010a688fff536b81fe91a1e05140607097c14db88690034d1e878200235581af609a644258ace820029af90d448d4646a3a346c1a3c06900695834c81ae606bc06cb836581a3e081a420021161115e8847056522aad4c3a222a0c3c0b7f0af10400429a29a3010348d1a434721a451a360d1e0349034ac1a6406b0035e01a600d5c0d7706af81161115e97724220829bc14e60a771351a2cec55f423f914d48ace4445212000928089e47a5a13884baa09c7461f827ac099c0c6b44fb039491ca68f72437001b88149406fc3b7f08ff429a229a94ce08a1e029b014400a24230603e123dc91ebc8a5e0629831a91ca48e564370037281bbc06fc038101c4421380a9345250292c136458ea08008a6a53072346c1ab606ca13302212c108e04e407af228d9313c39490e5486e006e3a620847f229a91ffe85ca131b236691b3686900349035581af60d360565253b908b088af42a8012c808820896044b828d84624091647af2249c18a60f4b4635230fc1ca68e564dbca1b881b9405310255038bc0e4007110549a985c2bc429a94c3408af4699a1a691a3c0690035d035ec15948aab451b098743ca00f5e4629831a91ca4872a43700371c0e420732072f82d7c8c8c23f91ffe84804c2308fe444b0985848b4293c2e0429a91ffe8a36118903f590b7405ce459d8b8e847f229a91ffe8d3206a98365c29dc84584457a12c80882044a044b0225c122c8f5e424b0314c1e9685ce4635230fc0b840e524dbca1b800954053106f5023b84a7420691a348d1b06b981af01b2e0dae0567a174519748b271557040043512351d1a36069006a981af01a3e09a64f768ace8200214d10a280c0e0567a20d84d3c14d10a5480d611fc84584457a1109057c29a94b86252e44f303d2c0f480400524e0915c10348d1f52cc1e81861583f7c4b7e0b1a0fcd259a10f8896cc4b7286a252db257e92cf296a50db48aa6068d81af0567c17491b2e8d9a468d81a401a340d7b0d5282b3d0aa42eee0800a59e436d236dd1a36069006a9835cc0d780d1f12ca081a847f219811ffe933c2e810d9f4ba521a40a6d423f90cc091bb1fff0400447f214d10ba4866047ffa2b3d159c855e04258269909a28a7705ed817410ba28bbb46cfa5d280d200aab46db91bb8200217490d448d47468d81a401aa606bc068f8367c1034a1f10567a2b390abc084b465d0400529f093804ab8256612aa21a894ac6351e080086da46dba346c0d2006bc068f8367c1034a1f13d13254912aa21b691b6e8d1b034801af01b3e95461ffe933c12a705d190f88952d15542b3e1ffe933c097105d082e9287c50f9417490d448d47468d81a400d780d9f10f882b3d34f80aaa1777040042e92365d1b348d1b0348034680d9c0d7b10f882b3d159c9a7c02ae02eed1554206a0a688a6a42e9219811ffea4db468d21a391a3e8691468d834780d200692069901af00d820d9706bb81b201a8e0db706c5822bd08b0a4e00f40a1a181a1c0d0f099e24c4c0c2c0c2f075381dc00f9c07f003fd228d84796250312738aca847f23ffd49c608fe455f22c681f96a3ce0bf20822c294c091642c803f591ebc893b02d90314c0b408c97065f21cb91cbe86e006e381cc80e54169d18cd0fff458d03f2d2fc883520af8089b090f05ce847f219811ffe85b405b505ce8200223f90a68866047ffa92dc498c249c040d2915d0b680b6a03fb28e080b9c8d0f028a03669401e869006ab22488200214d10cc08fff433501fe91a1e0514060707a1d2ee624b4034d22b393d10206a0cb0245d5253a49c8200292b008b09505434d220d80d200d7b159f0400420c020c8134e9a78159f24a5124e84588699a34780d84249f3d15099f4283098a844302a98dcd42218f4543ffd491ea38210f8a1b391b3e8d1b03480365c1a8e0db7099e06dfc2e8c100111fc866047ffa91fd0b680b6a02e7236691b3686900349035ec1a6c0acf441904588200214d10ba4a46c453b87a1d2ee60d32434d282e5159c8d1b034802aa8106c06ce06ab02eed17ec13460800a467505ca20c8106c541608008534422c27a1d08300a6f0539880544d3c34c9294670660800881a4210891490f9807ce11c788c451a3606ce036d233a8200214d10ba48ba6433023ffd46f48604030308e08471e86160617030bc0c300ea703b801fc0198e066611e5a34c91a66869a469b2346c1a3c06900349034a80d4406a606ad835781acc06d6034e0353c0d620d6a0361036ac1aac0d7b06cd890250ab40ac704238212c1576084a02720327c1ebc8b1a062983f2d29e695cc45b903f591e968b5a101d84f9c28ac0bcf4653857bc0f848510052b0a0f856521540163408fe453523f2d0aa20fd6432008f38122c9e50044b03d7918a60a36047f23ffd47d405d0497c81278094008ce021322678099c04c011f3227ac13f414920a688a6f0539829dc08008401447b016c8119c123c020b211b0107623d60250a11c4084809eb04cfa13f025b423f9093c042648688133818cc89fb0aee8f7287ffa221c16ee15c6080088fe429a229a91ffe88af422c21130108e0422044b0225c1ebc8b1a062983f2d110e091647a5a1a891a8c8d47468d834780d200d53035e0365c0d900d9606c502b290aa00551056d83f590b2005ce42e8a2e3914ee05a14a772325c09640a3602d9032f90e5c8e5f43700371c1bbc0702039081cc80e20072a084e0590c86bc23f91ffea1f143672367d2bfa8d1b0348034c81b2e0db7022c24cf0d7d423f90cc08fff42da02da81fbc05ce4f2c21f18200223f90cc08fff5188a346c1ab606ce036d02c6846ca233a42da02da80fc885ce46cd24e7d0d20084706bd8ace8200214d10ba486604617018600cd40ea703b801fc01f96a3440567a2b390aa20847042583f59115e84e405ad01a691ebc8690062983558134c8a1e0288043440f848c664a1896a08200214d11af68d7e4bb9a1a401a4e0a77034d01ab1080c10010ba4933c0f43a5dcc0d34a0b9456721a401096055e06ab02eed17b6134611fc853445352198109140a37028e028e81476074803b203b2c0efc07c607cb83e681f3607d103e90241812140cca0667887dd15ac216e461905b245b70400469901af0115e8847159d0a6a5166a8b4c0fa88d1710fc230284bf0225c115e949a138d21f143672346c1a560d32035802c6808008a6a501d88a6045948f3f461f831ad1ca48e53472b21b800dc40dca06ef01bf00e640de706ff81c44213804584220820bc083009f603da22928152684e04f1309b385ad080d041360c6a505d133e8399280c50dc00ca72439053447ffa343c43ec853e4a1b06ce9104a2bd86e5a4031054c222822c414d11ffe8d0f029f235b90d708d1b034801b381aac06d810fa95b282002174944b4a28b114b88a6045588d5343562346c1a4e06ce06bf02eed159c8acf42af2299820021749134e89a6514ea1af11af68d1b034801b380d340bbb4261020690830116208008ace4567a212c0aa8206a0b183ffe0ba48fff468d234991a360d2706a981af00da209a645dda2fd8f3ac3ffd154e228543562349c1afc6b8e08008a6a42e92269d134c9653025a02f680f688f3f452502798187e22661137a346c1a34081a4210825f83c8215851ea7053447ffa34dc1adc06c61120a11980a7c85cc165d040047ffa897c10348d1a468d81631120c10011096042402b326c8447bc3ffd0b180400511e289051a360d1a1124235590d588690069381a681afc08af4567a2b3915546da2080085d244d3a269917b604b4105c96e582e92354c0d7809a745ed8acf82e9288b11a34868e46932346c1a3c0d2706990354c0d782104034c01b44115ea0eb177704005111a346c1a640d53108201161134e84181035040042e921b280d9c0bbb510b0269d134c84c2040d21060106c20b908b10fff4355235590d588d1e03480349c1b260d9a06bf02de80b9ca0c935010a6a47ffa2d4843f20b5602d501f511a2e0a3603e524f9c21a21142439721b800e6450a614d489e61e7f21741f2513dc0ba505d24f3422f6865d469f05ddc82c42e9410011ffe8b7202a8886c941a621da468d81af00d8c0d9706d502b29159e85ce455d818180b3c081a459521651119619060ba48d7f036708718177686060567a35e91af68d7e468f01a401a4e06c206cd01ab0415a09a7456982f5c56f410010c081aa5455d035e91af68d7e5064234780d200d27026101b081b3406ac040d282b4134e841805698adf82e9286451a360d1a036201b382696219c05dda1810354a8d7a46bf234781a4e0d8e06d581ab01654859444d3a13e8320c17490c0c0acf46bd235f91a3c0d2706c701ab00b288bda134f040042e923ffd0d7806c103630365c15948acf42e722fb80c0c0bbb46cf21b410da28d1e03490349c1b2c0d8b069302e392696055c057982ca91034882f15bf0534453523ffd08a80b1710a2a28780a200514028903de90fa887b4468b829a91e7e89e60525023fd14d48caa047902d7c197c872e472fa1cc50dc00dc70373037780e2006ee084e011f91526846a3b6b0caa047902368197c872e4398a1b800dcc0dde0377174b853523ffd167620fe45a9084f51a2e0b560fa90401447fa29a90cc28fff42d502d581e7e87ca43ea22798146c13e70868848f0242013b708a1242700e5c8e5e437001b881bd406fc03990374c1bfe2113020b2213c109c047e446b024990890114902e4025390ce0853104d993f68200a23fd14d4883b023601070083c047e486ba23b8206609264b4e82938ed6c7870803c10011a640d530457a21184d342dc82ca410010ba4a0c6022c222bd110c20e7040d234690d1c8d26468d834781a4e0d53035e01a600da220cb4302069f0134c897f113d040042e923ffd108e08460226083210c0c060405dda1b391b3c8d1b068f01af01b2e0d96056522e3815b6173a0ba48d1a46932346c1a4e06bc03688832417768606364506042f4309a64d3c0ace82e9234c90d34a0b9468d81a400aa40d1a0367035ec17768604354b14a7291705d2469921a691a3606900367035ec159e860603020bbb844d891684bf081a87ffa2dc90514249914cc19c21b7e8dc643700371c1ca40e67267d0e52413f0fff42c482e182e7431a9406e31ae18d4902d18d720750cc3208f0635a39490e5491ed03700371c36280732072fa0698dc4081a883f030e80c3c1e1718d50fff45b902c5c2fc8173a0f100f1a100a95a38af204fc85d3236fd1b969e7c437001b981ca4072e0392031a9197e8cbe45fd961d841704168390a39190dc00dc7072901cb81cce0c6a4635a32fd197c8cee20d90ba64330a32fd197c8c8b0322112c85d321985194c06542275040044d32269d0980096610350c6a501c8c6b85198a6a8330a3ffd0b9420340635231ad2916872e472f21b800dc40721039901c700e40133e0a4c82cdd19e4170626444d8240680c6a4a45a1cb90dc00721039910368b1a8670851b0a6a8f0c872e861f030ecf0bc18781874785e097c271e20fc13bd48f69b1485d321cc91cce86e006e3839481c8c107118d705d2433023ffd19cc063c3cb505d243302354d1aae8d1b034901b380db40db20336232e90cb8863c03270bbb862909d68a09853485dda19b11b3e86901b6f0434255305d246cba79886cd4187833d43878549c10010ba4866047ffa7d3c3fc88bb70637018e00eac0ee705d502ebc369a9e7406d7236bd0db089a744d32346c1a3c0690068d01a880d2c0d4f06c701a680d700d9a0f74a7bb00b740b72040d22228108c22ae080088fe429a217490cc08fff4fdc2205c116c045c045d0201c3f4c8dae46d7a36c91a360d1e034901b380db40dbe06a781ac41b1c0d57035f0269d134c9fa702cb22cad17b60b7305dda12d90cd88bf602fd02fc809f88ace453582e5867f4100111fc9fa4443b810f0100c1fa6436c21a40f2bc14d10ba48bbb44b3814900a7c8a5a052b898a831f161e865d218f8f8bc17493e721f9b468d8354c1b5c09a6432e217e8f6e419811a3406a2036201b380db41f6d0fc8832e93ea2697a080085d247ffa36bd0db08db2468f01a400d24069606c701a681b340d5705cf2269d134c9f76040d21308108c1ec605dda18f817b60b2e4dc188ab8200219811ffe8833041b02ca9165c8591463d105d8200223f90a6885d2433023ffd0b740b73048b219b114b61f5146d7a1b611b648d1e034801a481ad406b806ab814f9134e89a642922259c12cc1e6a1777065c43261edc829a219811ffe8f1a0ad1a354d0d548d5646aba346c1a3c0690034901b681ad406b806cd036c80cb88cba463d031fcf7b4100111fc853442e9219811ffe8a96054d03ef810140bab0f8ba36b91b5e86d846d92346c1a3c0690034901a880db40d4f06c701ae01aae09a7425b231fc0b2c85944495027cc16e67b220a68866047ffa197119748c7a063f87c0c096c09a746a9a1aa91aac8d1b068f01a400db40d6a035c03668f7b414d10cc08fff46a72353d0d508d1b068f01a400db40d6f0366035ac0cd88cfa033e014f9173c85ba0a490bdb025a015991096206a08008833041b05968200223f90a688fff45cf22cad0b28841a025b2232813e609164250053e847f214d10ba4866047ffa32e93d44863e063d031fc0b740bbb43672367d1a360690035a035b81a8e0db72bc509164aef866c847f217491ffe8b720f51236b91b5e8db246d9a69851a360d1e03490349c0b120d1a0351035fc0d9c069c0361036381aae06a10b1402b4c177689a744b3818f817b60bd7025a02cb90ae4849408cd05d2433023ffd0cb88cba431f031e8177686ce46cfa346c0d200d9706db847c45cf419811aa68d57468d81a480db40db203362193032e42c687e5c15705674212ca81c3ffd0b1875961cd44cfa1ffe8b72058b05d187ffa1630bb94226848b42a4d0dc0387a1b7e8dcb437001b981ca40724080f0c6b82c60ace82e92354d1aae8d1b034901b381b641b4d17770cba4ed709a78261081a85f9856682e923e680fa2139446b721ae11a3606900367035580db00bbb44d3217e832e42e7917769a7d1b2f069a11571b1f174d0fff43ec03ed81f7c1d6d0fc508fe429a21a881ab609164296022684e541a4068fc4f1c69f4314c4ebc314c27642e990cc28c73063b05018200a39491ca686e00371036fc1bfe1b04082d084f042710488330a3ffd0b940aee42bb2223c19de1702174c84e04270a26cd0974408a111e12720cc2888f05bf8770c338423fd14d486614298814c8124c867042350223c16fe12721cce8dc706e313608370036fc9b042e990cc286280627158185ab0fff85d32313818a6779210ac2c3a09c09b6918d7040145d3231991ca48e53437001b881b7e06fc038101c841bfe04e04270a26cd0974097304ed22f3d0994105a174c8661484e25d901bbc86f1437921b801b9406e606ff039481cd606fe0735031993746067046290189813660bcf425d09be8200223f90a6885d2433023ffd0a2809df0607010c43b489d9b42da01f600ba286cc46cd2366d1a3c0690034901ae81af60d360567a116117b60832155705344ed60fff8ab4076d10dc40dfa06ff9aa68330a19c137468736458d01b881ca631ae0db032ea10be206a14be249a14d48661470f8394c15268d0718cd119e1aaf09b309bd074c03f203b4c1e5c8f92028a02d58181c053447ffa254cecf430380a688fff44ef8163008627642080088fe433023ffd3ade89a7443b835593b20869002da11b28200217492ee60ace4567a2a5c3b0a895a041b02f6c36806d12080085d24eb7a269d3af688320355217581a3c06ba1557053447ffa277c0b18043104d3a5dcc1aac8ace4567a1a400d346d121ffe858c3ad9058c2ed50431029a2303813be541616340c4e18cf088f2a791773056726d10567c29a9174c86614e6a873d115140d1603448754d17940c32030d01d500ee21d291ee71cff461f874d91d2e0ed203e401f680fc20faf47b5a401d12dc07324733a1cd10dc00dc706e5037cc1bfc0e0e070581bf8135e89be446d026cd13fe898b13dd1d3003f503e580e9c0fdb076b9d20847fa19853a4c8521074901d981ed4896e04df270406ff474783a3e896e07bb81d880f701cf7200f1d153a150401447fa10f810fe049203ac01381200e918c1bfd0401447fa22ec117c0490077581d89200e89ff439921b8070742e990cc29cf70e80a31cc18ec0f77428027040707471c40f70401e0cc28f9303eb01fa01d340fca03b5019c11cce8dc706e316b785d32198539dc8c32061f8732c7e3c73a039d21ccb07e3a3e58e6fc732c7d7c29a9174c86614619818681ee68c664525025b8df846f78393a0f6e43a703b5c12dc0a6a4e4e83db91494713e08028a6a45d32257812be04b00783a1df1135e8c3f37eb08ff4330a72f1147c0521074901d980f900fa707b523e4d12dc0c3f04df27034df9c29a939101c8c461f872751d2e0ed203ed03dad1494096e0e20239490dc00dde037e0427014d48e534395239590dc40dc706e5037fc1bec071104df226bd152684e613670401447fa29a9174c9c90445d822f8123c049003b12292812dc1c0d37dd1c894745225b8381a6ed60fac0e9a03b5070fce4341fa1187e6f7a174c9c7f461d82f3d0e4886e606e596b78535271d90f708fca4525025b8378e1c4e43701bc38535271c00f6c8a4a04b702368dd2423fd14d486614e2306ed4389e8a7e0527829382d6e886706dfa1b851b8c86e44a8e21b800dc40dc706e5037cc1be40e1603780399c0e0c09af4493219c109ec06810a15a11d8286470401bfc0e5204df26d402d6e89b346e32371c6fdc2e9909700bcf4390a1b801ca40b1a18d70ba645e3070b912dc07b6461f8703d0dc00e523835066146dfa37190dc00dc707290399c2028319a38541bfa437101b84b5bc29a9187e07b64525023682d6e8dbf437221b801b940df3070701c18135e89ff44c789ee86270c6687ffa34c91a6c8d1b034901a881b3613310ba10e524370036fcb5bc4e907294100511fe8a6a4330a292812dc1bfa4371037e81bfe04e144df210f80a4209b346278263818cc934e135f0ba6437d0394c135e8bfe18cd0a4a0df786fa8de386f0d0dc037fa1ca69358137d09ff47072383d0e1086e003710371c0df8072103990394c0e000e6e05e7a26f92a8026ce14d48ba64330a31cc18ec075807bba292812dc050047072383d0e1086e003710371c0df806fa072981c00135e89be4a9709b385d32223808dc1bab09c3040145d3236fc0e42041645e7a2abc0c900bea4725a1b880df40428135f0aaf0aed0401447fa29a9174c8a4a046d06e91087c087f0270237f90e0086e006e381c840e1017fa179f1ba22d6f0b7b27470dbf46e321b801b8e0dfe0bfe037ec136626fa0ba48660430b030bc2b8417490cc086380b230a6a45d3230ec187e07d607e923f1d179e8d17028d02d689f3c110848b41741171605c4157d1b8111fd08fe424a088a849f815f044f43ffd0d340d9a247b08ff449321140dae429a936e486e006ff0394809c28a8a18cd08ff4535237780e64092648038293818cc84e149ac0e538423881a847f23ffd0ba285d0424b048e9111486a2468d8d2b82e8a6d202e8423fd14d48ba646df837780e040721049324cdc179e8531062789da86f9837f82a5c26be0ba486604637031bc65bc65687ffc3ffd0b740b7331830adb0ba304004bb9022bd3652116215568d33468f06ba87ffa1630366a8d1a468fa346c0d200d47263904004d94234fd0d408690034901a680d7c08af422c22b39159e884735f7047c447ba4c850d34869006bd9b1d82a90acf835f21a4835046c505e7c6c6c159c9b00159f0fff435e235ed1a360690035103668d59c1c851c8c86e006e3839481cce10070c691007450da542c733429a90e08070a050da1439145613da12e6088e09c309da422904168200211f111ee841a0425081a8419081a824b05d1847fa29a90cc28a934ab4014c40ce0892645bf8321833d429a9174c8e524729a1b800dc4070403908383c179e84ba032415aa82c60acf853522e990cc28c3b061f02f3d0e428e4643700371c1c3c0e67080384278338429a9174c9abe47292394d0e548e56437001b881b8e0dca039081cc81bfe0df6038882f3d200e09be430702a4d09cc26be174c86344633a401d0c1c5602280e2f3e18a618d211fe8a6a46ef054ecd59469882e8c10051b7e06fc0381010591364513a1bbc86f14370037281bfc06fe04d984e0820023ffd162c5de61076137a34e21006174c8c2a45e7a52e8727423fd14d48a4e04932227c09d489da426d0137018b46a3218a6276a15ae2bee124c8670432902e48685423fd14d488b3444f82499149c0a93427404de841d84e1837c01c28132e286e34f82e3a1b2e993f468d86ce87ffa1628156e2b3a1556159a0d588d271afd040145352143114348a5e021409978535219850e6407380803819c10c500b8f02980d0a85352292c11b6281e0cc29007295312e70ba10fff46d72657c36c431e83364401c81b42e990cc28c3206198c678200a10d8a00c36fd1b8c8dcb43700371c0dcc0e52073381c9080dc2dd88d8c100111fc853442e9219811ffe8b3b0d142102408140877021e011591a648d33434d234d91a360d1e034801a480d9c06da06d5835ec0db00d9b0bba817450ba08bbb45b902dd8180c066c433e19b18200223f90a6885d247ffa65a5102c081702030241c340205d046cba36691b368d1b034801a481a5e0d5a06ad81b381af606d8069b05dd4177684d8060302b3917ec0bf302fc02adc0cb8853a029b022bd138e227a0a6885d2433023ffd33c605d146cba1b311b348d1b068f01a400d9406ce06d5835ec0db0177505dda3018159c8acf45f982adc0aa2065c465b22e39144c06620c85053442e9219811ffe8b7205bb066890aa40adb0ce4a3018177686ce46cf2367d1a360d1e0348034c80d300db7022c211590cd889de05c5089e82e9266a0159c99bc05dda1b391b3c8d1b068f034c81aee045642be0abe829a2174917e60ab70cd8234cd0d348d1e0348036ac0db019410cb90534422c211590a7409de032e222792c3e36ba0a688d7b4bc521a400a74069a08b1053442e9219811ffe997b0567a5e290d788d7a46bda1af90a740536028881450144c0d1b068f01a400d240d2f06a9035681ab606da06d581a681b64066c4457a2e280cf80cfb026c02279196c89c7432122e9c262417490cc08fff460303028177686ce46cf2367d1a360d1e034801af01aee0db70565219b117142afa080085d247ffa5d2832b08a96054b82b290d788d7b468d81a401b3405d142e822ddc16ec63060a6885d247ffa64dc327e05d142e822dc816ee0b760c60a346c0d780daa06d705dd417768c060567a2b39154c0bf30bc4232d9144c190a080085d246cba36691a360690068d035ecbbe4100111fc853442e9219811ffc0fff42560256812b604ae039f03adc1dfc078103c301e241e2e8f1b0202020380bac0bb20c6d863dc0ba08d974366236691b368d1b068f01a400d2406a206bb036180da806c206d3835ec0db00d360567a2b39157c961a429d027780cb88cba4c7d063f008ac8af6044d8245916ee11ef0ae3056c04550afe833023ff819ee312a11fc8fff4c72017451b2e8d9a46cda346c0d2006920351035d81af60d36056722af91716057c0ad5891687ffa2ddc16ec18c1468d834c80d7818bc456d8acf847f229a90cc08fff4301030381dde89e70c4122ddc16ec18b04c60a346c1a6406bc06cb862f127d40adb056522af91aee8d1e06a3036d88dcc23f90cc08fff435101b688dcc23f90a688fff422c2115913bc093f048b2486d1a8c8b8a068f1506847f214d114d4866047ff03ffd0ba08d9746cd2366d1a360690034901a881acc0d76036a01b681b7c0d7b069b024590cd88a5b057902af815948adb022c211590a7409de049d81de918960a0a067f23be9192e0a330b5ba23c813160a5e050da542c370c14d10cc08ffe07ffa17451b2e86cc46cd2366d1a360d1e034801a481a5e0d3b0351035981aec0d86036201b500db40dbe034e0352c0d6206c206c70369c1b760d3f06bd81b601a6c134b0779260b015948abe4b0d229b814e4053a04ef060bc306288870455051b130928594463d032c80cd88c37067f215e88d8419811ffc183d0336230dc15bc857a067f232c8193609f70ace08ea833023ff80cc40c4a057f22b6819d4959b0659023481416047c11d50456457b0adf847f23ffd26a44dbe11fc88ff429a229a90cc0866147ffa15440f0897df42e105f9114dc0a72029d027780ef497f9022b224fc122c889e4493824bd17140af70230019b10ae286710339032dd13ee0c97077ba28bc1494096e0bfe21b801bbc0732039c02499200e0670429883148685438382e0c8648140f08fe4535219811ffe888702b7024590b8c049e03362282819d48c7b077d23bdd1466098b04b705add135e950a1b7f08fe422c222bd110e093f122d08fe429a219811ffc17cc429d014d80a700cb3032d0586808b088af4443815b8122c8cea044d05e88336423f914d497b7022c222bd110e044a048b224ec127c089a050501de91df48c5304c58297813b496b7470321b88370c14d114d489de03bd228cc2d6e8dbf4370a37190dc006e206e3838781ca40e0603780399c2138100706298590c6334312c67f42ae8567419811ffe86ce46cfa346c0d200d9706db817450ba08b7620bb053442e925e010a74176505dda30182f140ace4567a2a98bc4419812dea3ffe080085d242af02fcc1034865c468d2346c6d7410010ba497720bb985dd417768c06056722b3d0abc0aa61035055206050acf89228fff87ffa34691a3e8d1b0348034c81b2e0d47247d040042e922a58152e12091e5705522df70a6a4390a39190dc00dc7070f01bc021382a4e080085d247ffa2dc80aa211b042e8a153015a68d97468d8d7f8399239a90dc006e6037601bc8213811fa11fc866047ffa1b391b3e8d1b03480365c1a8e0db702e8a174116ee0b76237305d246cba36691a360690036701b6017768c06064f065c8200a23fd14d48ba64330a10591b7e86e146e32372d0dc006e206e381b981bdc0df3070d038780e240e37072b838181ce406f006fd81c902d5a09b20b85a17c40be0061c0338214c8292a04ec449322948128c2a4e174c897a05e7a26384d7c17c84d7c2e991be60e0e04d7a27fd131c098b05e7a27b91c8e8dca0e0d0534433023ffd1a1e0c0a0567a1af11af686be468d81a400d2406da06cd036c80ba285d0432e22dd88f8c2c5c7ffc57a03854277c29a453ac40d4351c48b4553c200c10051074041e167508fe447fa3ffd0b700b77024e024591274249a0ba486da4b590db78200a29a90cc293e708a121cb91cbc86e0037101bf00e640738038e05818082c883a020f043680ce08532032902e3c6854100511fe8a6a44278533d08fc853120e104014437154d8200a10c810d6105a1a36069006a98367c2ca62eee11fe8a6a4330a30ec187c151c4559019c10c920cab0299052542b9c342a14d48a360b290100514d48ba64330a41f818d496674397239791cbe8731437001b881b8e06e606df837780df006fc038101ce01bce0728038801bb821381606020b2590c10dc083a020e026c808fc9670453f033cc13ac84ec4338218890b0405de068521428266423fd14d486614549a52780a6409264338233c824e42e990cc296464b2421c850e448e4642f8033b80dc006e206e3838781c9e0e06037805950311426bd136e275a2138590e0c0c570a0cc28c520814219c10e428cee061f01b800e5c0f524535228d865fc29a90cc28a3620cd08ff453521985187c0670429902a4d149c09ba0493222982764533c20b45430729458689f542e990e648e6743700371c1ca40e4608110c6a86e32520c803c1cb81cce07242c450400447f211f111ee8462046395b4853521468993441187a3c346c697c31fc25b417c05e7c14c44ed458205354100111fc8d9746cda346c0d240d1a0351034d808b088af44430221c1136044c048b21df80f8c206a26c08a3623a504014535219850850084e0a67a275d0a64152b13650400447f21b391b3e86d1468d81a401a4e0d3206a383498115e8916444b081a8535228b813260cbe4839a579c397438ed0dc01cba0dc01c9a17240c5226c50d3e468f06b1848b219b10a480a5b0a7d0bdb134f0a6a47ffa172814640646065fa39790dc40e0f038e01c80140e90da059d2292c2e0c2e48493454246a9c23f91a648d33468d834780d4406c2048b215c1092c2b7a12ce269e080088fe4330219b128c406da46dd220691a360d270699035282a1a22be103488df122d05d24a8409a784d7a275912dc26ca2a6819c216ec33aa110e115a140c8a07451589ee8493227b811b614060898206a080085d244ad959082e922699133e8bd6096d08d208f90534463d8291c675414d113be1e620a6889df1ddf081a44b3099f8457a1130a6b410010ba4895a04cf8eef847fa29a90a3008da0549a11f91496427618a60b1a18cf0e0643710e66833822f3d280e399e29582bba080288ff45352394d0e548e5643710371c1b940e2f06ed81c4415268531058d024990af088d6020e011f9109e105a14d48c5202990319915268e5646e50711858d05788200a29a90cc2842804270533d09d48c5204d92293c33841005174c841e055781059179e8c4f299f0428042704ea84338416830f14848733867086e381c40549c1b9873541a391a3e8d1e03480361c0d800ad215f50661461d0319918a44de60b7c12720a62249a1c4e86e0039081cc8200e4d1a0dc41cda124c8e6a437306f2839221b981b964d8218cc89cf137d0c66461f06708535219850e428722472321b800dc40dc706ff038181cce13f6033823148a1a42e991b7e8dc646e5a1b801b8e06e607290399c0e481007278b07040385013d850b425bc20b4225848b41b8038141b8870b41b806f9c346c3514537ca81450d4a7d41a6044f411612866269e2864269a18162eee0802883f02100a078330a32fd197c864420ed1364080109ee0a030400447f210f01d0c902b1d1705d2433021858185e0ade1f97040042160267d108c22be29b8198618a419c20cc28cbf465f2321883b4100511fe88bb045f812309aec1749134e8bef133f068106830b4b86db933c84270416852789be832b06708200223f908b088af44430221c1136402e0802884e021409da85c785848200a29a90cc28c530314026cc0ce08b7b052784fd9274609be420e04bc825e04e184290107020b415589b0c1b80390c4630803c100111fc8d9746cda346c0d240d1a0351034d810348916422104588635a38bd0dc4394e0ce086280c69118c0e5d04584457a22189ebc346c0db44cf2187c19ea0a6889df0f2308ff45352128809482a4e2080356e174c866146450321c80ac23fd14d4948f059d2126809302a4e11fe8a6a4499024dc549c1985197e8cbe485c2321c0d020e4643382371c733c23f90a688660468fa1a401a8e0db7048b219b1148c0a5728c508ff4330a2dac16dc166a110c0aa6042f01161106e8d33468f0694847f21a880d4c13fc122d073022850d364a1121a481a1c0d720a7d0534468d2347d1a36069006b7036dca06c41009fd430fc4df4374c1bde0dff289f0c8a061d832fd280a319a1ba40dee06ff01120a0bc100509d8885313ad0dbf46e5a1b800dcc072e0392114284538b0f86ff237fd0dc006e203908397885c439490e5486e006e381c841cbe450a13cc1e9a0a7c8d1b1add0d1b1a35053209d9069a43480d5683992399d0dc00dc70397039189e5431480c4c266a16344cfa282e1d0a1d0e84ec42752313c26642abc5f5414d10cc08d32469b2346c0d2406da06b904cf00cd88a570a7d0ba6426f213810be412f21aa68d56468d81a400db406b8099e053e87ff01fb10c243cbe146c05180f790dc71c8d0caa1df713db1cbf0a6a451b028cc79d4219820b423fd0cc28a3e029013ad87ffa2e2c250c35681ab64efe190e19c211e44fce14d48c3e052784e08535219580a60050c4549a292827b410c011ee92e8115f0fff42e822e2c9ed419850e428e46484521b801b8e072e0733832f9197e865220c90c0b274b0dc70e550fff42e8a4a102e84100111fc889a044b820691a348d1f468d81a401a640d47022c2221c48b42e99197c93c2197f0d1e06a5892f88230c6684778416885c0c6a8645019505e7c2398250c13604e341944685439490e5486e006e381cc81cbe44ca1bbc86f2437001b980e5c0e6a232308ff4330a16d816dc2d2e1ed48646046d032fd0a028e5e43710e0f833f09cb86038bbb837007388647867a829a214b014b4486e08008d9746cda346c0d240d1a069b022b9115e88860216081a847f214d10cc0851c051d053e8200234680d4c0d7f06c30206909428ad204250afb839901ce00e6c072a27010fff458b8fd285d32198526ec06324627018a0179e8670464702dec33d42e990cc28c3a030f02f3d0ce08b8f269b0b8b122d0b7e0cf5097b1397040043512351d1a36069006990347c115e842c0217081a83290d0a855f856888600401839901ca880dc1c700e4047ee11fc866049a40fff83710dff8200220690898088a08ad05110ca10887022b22bdc56fc221c22c44cfc395432ac0c4c342a080085d2454d059185b9816e890b4389d1c5486e006e381cc80e544cfa08a2105a1b8e37da18d6903c18d50534433023ffd0d0c0d0e0cd9040145d3212e012de0bcf4264041687ffa34c91a6c8d1b034901b681b3612e20ba30401421c021a820b41985197e91e608328c6682d8123c820021161115e882f0211081a869901a7896dc17491ffc0d7b06d302b39159485ea181f05d2433022eb8175e19b2080085d247ff01528152c0bba074983a581d9c076803c103e3c1f640fb607db83eed1f7c0fbf04050203c175605d825970fff4976817451b348d9b434801a481a7e0d36029a2289c13be4b6e0a688a2704ef84b9d247491331a7f08fe423e223dd1254049e122d08fe433023ffd17160b8a048b216f0336411f125a023de1b7e8dc646e5a1b801b8e06e607290399c0e4840da11fc88af422c224ec0928245a0a68866047ffa23d8242411d807ffa48c4254c8aca435e235ed1a360690035101a681b3405d1495b05d0860d018205e7c10050a688ba64925848e9082c89df06e5a3cad0dcc060a030701c905e7c1005203c886f200512a0254909df1e570aca48e403eb916b64a6a14d48a33051b03cad24121f8a1b8c105a164c04014925810591b7e86e146e32372d0dc006e206e381b980dd8072e06f581bc01cce0724084e0401c226412830fc50b8a243708fe447fa14d114d48fff4565248240d788d7a46bda346c1a3c06900351035481abc0d66036d01a701a9e06b1034d036680ba285d042e1048e913bc0a6e0539014e81eac898704b58495c08fc88d60493224e80a62091644a7212580894115a0cc08fff446f023c80f7c8a0a4507a27a90cf8066c42de03398905414d11ffe886e0795a2b2913be06bc46bda346c0d2006a2034d036680ba2923a0ba10dcb48061237847f222bd243e11621b7e8dc643700371c0e5c0e67226508fe429a23ffd10ce0f2b45652277c0d788d7b468d81a400d44069a06cd022bd08b085d142e8224fc092c245a0dc0072e197d08fe433023ffd16ee0b76048b219b11a948d271b75053444a98fff837621bb90dc006e6039901cc4899423384fdc3ffd08620aca435e235ed0d7c8d1b034801a480db40d9a06d90174523f017420cc28fff42e510b4829a219810a2811a446070197119cc067c0cd904311e570672186f06e01ca50e52439521b801b8e072103990397c84a436fd1b8c8dcb43700371c0dcc072e073381c9084a414d10cc08fff442b847250d0c0d0e033621b691a3606bc15950dbf46e32372d0dc00dc7037301cb81cce072423230aca447f219811ffe86bc46bda346c0d2006a2036d03668236e05d142e8216e816e6091642e3066c847f214d11ffe84a804a9091686cd05d185c5066c87ffa2dc80ba28ade482086cc835e219b11a361b6a0d241afa0cc2868106830b4e829a21450181c0564465d21af90d2436ca0b0005810b4d0d8e468f06cc86bd234786c741a406cd4100511fe88d7023510b186e386f085d3244f8330c2d482188118b22fb06e00e650a6a47ffa2a3c21388dde437821bc90dc00dc70373039480e5c0e46073510c88200a19851ffe91414427010a010a4084f05ab016a80fc48fae4868845a50e428e4643700371c0e5c0e67211b08ff4330a45090e5c8e5e4398a1b800dc406e606ef037a81c760726039901cd80ddc047e446b024992292067046438452d208a05c80535225390b4c8a7e0597867a85d3241d48a3429a914cc0b92129d0a6a4633215008244321c33d444905d343ffd227005aa1f5d0cbf465f21948194e067046430bcf85352447513cc1e8622561121226506900d350ba64330a32fd197c8c8706450417c33842e990e648e6743700371c0e5c0e46065fa32f9191441ca0cc28721437001cb8846c10050cc28fff4883a1c851c8c872443700371c0dcc0e3703970399c1b960416420f011b016ac07e24845232f921b441da08028fff48680105910dc083b020f011b016ac07e24868843d90e6486e00397042602170319a174c8661481b22c6821ae9033084c21cb91cbc8e5f4398a1b800dc40dc70373037780df00726038e01ca00e2006ee0821011f9179e8560086d042b433841985190e0cf216750ba64330a319921288628062710be8849866187ffa36fd1b8c86e006e3839480e5c0e6705ab01f892130109418cd0a6a47ffa345c16ac1f8a0868086f082d0e5e433822f3d0dc40c8e07258bea85d3232fd197c8c8a20cf0b3642ce233bc2e0c2499082c86f046e38dc6847fa2e9911dc08f2049324108179e8cab053522e99179e86224300a2938132c8532152708ee124d08ff4535212a812ac249a174c8cbf465f217c0839441b8330c39490e5486e006e381cc81cbe0cbf465f2321c83b419850e428e4643700371c1ca4072e073383199197e8cbe4643906c8330a39490e5486e006e381c840e640e5f20cd06520ce1061c05e7a329c300c329c5e7c30e85e7c235849342dd85cfc32f920d606810ce10ba6465fa32f9190c0bfb179f0cbf4831833b833842e99197e8cbe42f8019445e7c2ddc48b42e1c336423fd14d4866143140314c0ce0861e0635a39491cac86e006e5037781c36071104932299c0a502a4e1a3c0d8e165505c8129d0d1b1b2f0c3b179f0ba6462702f3d18761e861a3c1b0a1a3634ca08b086c2468f0d3385d3219851874061e202b0fff42c5057e8635a40cc635411d849343138174c866145e7a18700c5019c20c50061e0ce105344295012f84e5c2e990cc28c4f062902f3d0c3819c2189e2f3e1116249a0a6884ee20270ba6460d818245e7c2e990cc28c6b4635230ec187c0bcf43130670829a214a8097c271a08028ba644b7812e0801c1b9839242069122c8d1f43480d478535219850d120d160ce10bcf420b21c910dcc372e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19630 23725 == neg 8 ||| pos 22 ||| neg 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19630 23725 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = true) (b68 : f 68 = true) (b76 : f 76 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 73, 137, 153, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b103 b107
