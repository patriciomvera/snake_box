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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261243017))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 81000834017453136196747268) (leaf 95118293082253))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 1187857) (.fork (leaf 26939175854093) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697043081) (leaf 120900256599719085723467916))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 30238650327047)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307817394313))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579275))) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112241189) (.fork (leaf 57728185999399) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402121) (leaf 101716168319113))) (.fork (leaf 128104447385737) (.fork (leaf 128104984289417) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130304812884133))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416572945)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834789) (.fork (leaf 64325524299827) (leaf 33538661720085))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 131779851142528144019587220)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 42336231399437) (.fork (leaf 59928551710733) (leaf 51132458639373))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 112713566560397)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 130306155323533))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 52232104534031)))) (.fork (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 131406606508239)) (.fork (leaf 122609573945487) (.fork (leaf 113813078204559) (leaf 122609439694991)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 53331750395921)))) (.fork (.fork (leaf 53331750363153) (.fork (leaf 132505178595533) (leaf 132505178595529))) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045637)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))))) (.fork (.fork (.fork (leaf 134704470319253) (.fork (leaf 134704738771141) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 52232641470535) (.fork (leaf 65427317907527) (leaf 103367511432038939215151174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 135804250415303) (.fork (leaf 135804116164759) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348809))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693)))) (.fork (.fork (leaf 70925010313297) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232))) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291503)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 132507192107241)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 132507057856689)))))) (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 132506789224625)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 151125025727869210456654004) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440295481))) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315739))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985951) (leaf 140204578889967)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 4522495) (.fork (leaf 4424193) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))))) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092))) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 116560447045686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83b0f1d82cec294e1e6704938b60242d317f10fa8823443b9209490b444e9a612ca08330fff85bc4521223710fff8c6245952153504f5877ac3b16084b051582b2c2b360c5d16d48217247531583044187cf25b530c0104b28597474922b8905a087ee43a761d4f059d82a0c170609270f9e4caa618022f010fb08a002595320a912544d2a63f721d4e9254c54d444e2175f0ed68aca2415315650e6285b143a9e3209051f4eca62c760b409594c593418023a4905a087f6c1876163b0e9d820ec14761e3b059d826ec174e1d7b043d8799c124e27211e008a64470520a3e9214c5474761138298bf887fc412ca15650fff854d4641209eb0af5877ac3b16178b0425828ac295617ab0b3582b6c13961f2b063582b2c2b360c5d042e82874571217b90bb28539415ca16af0f0c875a47a920bf10b58859242b920c650b4485ca416920a9105a84f52610661fff0bd8853c417de15050f82855e413e609b304f6859cc54113a4984b287ffc2ec21d4f0a9a87ee4689309eb0ef58762c10960a2b05658566c5f130c5d1bc4cae2410b927898e9d898047b112b898bf887d447e1208d09ec4c7f6c2c76083b0f1d82e9c3cce299098c4c5fc412ca1fff0f308753c2a6a1fb904f5877ac3b16084b051582b2c2b361f5104688317410ba3f098fe48bc26169216889b84c20ec4e130ba70be94ec262fe208330fff87bb42dda2d098b44826cc2a561e4b0aed4a42612ca1ca90fff4842613760bbb041d82cec14ce0c6714c84a8262e621df89904c7ffc18c2153504f5877ac17d61d8b04258292c15b6159b0a6d8317447e2085c9df8c30cc3ffe0a9d12d048fc612ca083304a2892c42e0609d314f8c59cc63e309f304d9487c618c21d4e9f78c29cc3d852ef1841d8529a6de314a70553820ec3c760c27053387e9c4a412cf18fed858ec3a76083b0f1d82cec174e1e670493894826ee30965041987ffc3d42327111b8c2c2c2e1609b3056d8762c13d6153494b8c7f6c2c761d3b041d878ec16760ba70f338249c626132718a9a889c62fe208330fff827ac3bd61d8b0425828ac15b6159b1ed88317410ba3bb18576873b467631689058e826ca7b6317f104b287ffc115214a90b444a6c62b360c5c98d8c5474136521b18fff853b418ba17b518208266a756309eb04d98cac63b160ada9158c292c17d53cb186198302c2c16172c9258c2594128a1703049a8574c7e630beb1798c292c29b5373184068303416593b318b8d85e2c133533318af588cc62f16171a9e98c212c2b352d31860087fc43d620ab118d04a4c63c76087a9898c59745f220c329f18c52b448c23a311be8498c610760a669d18c55943ffe1f15139085eec10f60a7b041d878ec167614a705d38589c2ace22609be8c300418661fff182885c84114214a10f9085ab4155a0a3f0baf8c58465a20c270b13820ec3c760ba70f338d88265a31ff106198a144174e17a70633820ec14760b3b0bdd855ec3b8e0b27053382d9c17760bf10b588592464a208730f098e9446882089d10a8c55942e520b2d0bf287d3415e53a518b2e8d70458a132518ab285994293a17289628c55942cc6081511204e1463c260af29428c92442cb930518fff88e44155a175e97c8c7f4c2fa60a530f298ae4610e616130f9e48e462aca371116c8c59e4185d35919d488c24453213991842582b2a5323165d061987f4c2fa61e130a8989a467e8208729d48c597414ce1e67041d878ec174e16271248c7f4c2fa6151314e04c24618660c27041d82e9c6c4137118600830cc3ffe3c1106138589c124e083b0f1d82cec3d8e0ba70f33874ec16820bc104d885ab4147e2a210be98ad845b813c11860087ffc42c20b410bb087704178209b10b56828fc62c22de10533820ec174e23211ef0c8e842cc52de18b2e830cc5b02158d1eb08e60446420ba70bd387e9c18ce083b051d878ec167617bb047d82c9c138e08a7042382eec50820bf10f9e820d456c236a104394ad8618661e130a79857327ac3165d06198598c4a4208a30b918be8262c339210619485863ffe1fdb0b1d820ec3c7614a705d38799c44c316ad051f88c844a4216629230c55943ffe1e8b0b56828fa40c309610fb082d025f4317a7043987cf4147617130e93855f24743165d0fe985f4c2a263cc092d0c5b34139a1f73060e4c6862c920b41043d878ec2c7536a18ff8859742ee214f10b248a1043e7a1d530ab2859743e7a0a23060185c942d322f218532872526e4317710b2449c863fe21565055485aa42c9123218b2e87f4c2fa6087d14e0494865d820c329c90c529c154e083b0f1d8299c3f4e36218fe985f4c3c262dc09510c30cc184e1627041d878ec294e0ba70f338598c3fa617d30f0989b025f830c330a5382a9c10761e3b06138299c3f4e2cc096e0c294c10e535c184e187cf473831e5306014a7063ca61f3c98e0c570c3e7921c18b58859227d8316ed0fce4bb062fa63ac11360c302c10e53ac18b2e87f4c2fa616131e60c77f43e792cc18fe98d306718224c18bb9821ca7183165d0fe985f4c10fa3f41862987cf25e831eed0b444dd063c3a09b293a0c7fc42aca0c3304518728c10e60bc30eb18529c2d4e083b0a9d85eec3b0e0c470b2487994114a1c949520c5e2c2e36154c9120c22742e513c418ec587a6a58831dc30f9e4d1062cba17230f9e8a1063b860c2e9820c5e2c143520418ec58532a7f0308d1050d85e2c399527818b2e830cc2b860bc31a8048e063ffe0a8d05fa4b6063ac639810ab14960616e216489cc0c5c8c2cba0c330f9e8270c114608729b40c228c178608729d40c2594154a0be90e9c48a062cba0c330f918528c3e7a09c304394a2063e461f3c9840c74442c91208184b282ee472012f018b2e8760c19061f3c9d80c597418661d630ab18770c2f8635018f9e89406164608729c80c2594154a0be90b1c484061802165d0fb4823a470012601859d8249a740315810b4487e2c4403084b0f154f0062aca0c33064585a2c10e538018f9e8a00616823001849382cec3a75) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6105a049956178624249d2ac799c10e52a558f1d8211c39292255859d8559a78ab0b8b0fc585e2c10961e1b040d852d42be9205586198570c2cc614a319ec49e5617da09c89dcac31942c912b958f23820ec184e0a671e008b1626b2b0a3b05b3496562c921567059d829ea632b0927059d874ec41b12e958b3187ce42fb126958b318ea562f860872954ac559418660c2705138589c10760a3b0f1d85fec2c0e1e6716fc821cc6e2b14a312c249c562cba1fdb0b1d874ec10761e3b059d8529c3cce09271e008d1e2622b090705438f85616f21684970ac7da4168136158b4885a224c2b083b05034e85614761686950ac20ec39f532158ec5828aa442b3f65140a4f0566b0a2be4960ac232c2f21341584688e6143cb1381594c285962502b1d030eee4c05618021fc10410878125fcb0c330fe985f4c12262dc095f2c9364100133e58bbc8301247cb08010bf8827842c2e3a810e8b4e79614ba083305a187d0c2f6a1d3e9772c200413421f991d72c58843ea12ae593b2830ca65cb14a3043948b9618661fd30be98584c5b8124e5860087fc43ba21fd104c48dd627ecb0a5d0f2c87df43f31276586058582c3a592b658f6d89e6266cb172105a048d963e4a17d89eb2c2d4c10e52d65840085fc411a21f510b08878443b223a009f32c30042e4208a10adc499963e3a090c9d32c30042aca0c330e518228c39b208730ef687c945bf238b90bec8270413d12fa584f4830e26f4b14a113d2c270416813ba585aa8c362574b083b06134ce964c623c0091d2c20042fe21e9b0ecd8762c1496158b051585b2c2b0216890508823424d4b1d631d52c7d1c14761ca69952c21cc114609629e52c98c4174d2ca5846887d442c223d789c52c762c15b627989852c5f0c15e520a584b287ee4189d2f258ff885594145209290e4a4ac9640821daa9992c5974186615130f098d4026a4b1ff10ab28f8942b9a0ac90464872527c4b1ff10ab2853243d921c949d12c30cc3fa617d311d08784c181616271212c21cc704b1e3b0f334a0962fe20965041987e2c10961e2b0f6d85a24136616250f528a3127b8b1ff10619875b42eda0acc9ce2c58442caa17a1046887b043996178b04a549b162fe20a2b059589fe42d1122c584338a142798b16cb14428292c2e1614eb05f24a31612ca158b0fc58762c1096176b0f6d8d812768b204115fc4ad163f8617d899a2c72ec3ef61ffb1f224b5162a261dc30fe98d0142cc529458a5d85dec2ff63e4584488f4125c8b0c0104dc872842d713a458fed874ec10760b3b05d38249c50a134458f2887c32488b17fb0ffd8a11610760a3b061385e9c47412f858a5382a9c10761e3b061387e9c50a123858b3c82cba7b0b0be516c2c762c2ed535858ec58562a4b0b0a6504dc4e61615962985842585aaa630b0a670f33820ec3c760ba70b138a9e2750b14a3059185662650b158d17cc48a167a0a0a169e42c785c13720ab90f9182662710b1f550abe4a21612ca08330a6585b2c3b160a4b056d853ac4f3209b30f5282f927a0b165d05ec820e414fa09e89c82c72ac2d561d8b042582b6c11d6360593cc82f924c0b17ff04df8290c3e9d32058b628231413dd3c058f1d8589a580b15530efb4d01676f21fa69202c55942d8a1cc50ae74c0162cc20b409002c7fc4186617c504128dae24ff31fff0e8e830a257f315ab0ed58fee247f31e1304394f7e629e239f896fcc55942f861f25041c4e7e62aca0b53043282614392a152505bc4dbe610c21ef1117487d4255f31fff042e8747456f13cf986198309c2c4e2a21041d878ec174e1e670be987f4c14a624c093bcc740c69713b798f1d82a9a56f31fff062e890a410b93d79840085fc42b221e910ac08562c3f161d8b04258532c3c5608d10f0885a2254f3165d0be98a1e43fa53c798bc5874ac3e91347996208598a48f31f7105a04e1e647421562943cc544c12a61f3c903cc59c418513fb9846c858e25f730c530a854dee6294e0aa7041d878ec14ce1fa714c84f6e62f760a7b041d82cec174e156718984c6e63fe20c3305b685db43a5936b98ab789ae6162615b10fe983014457317a71e5cc28ec3e0d2cb985f9874e269731e030eee492e6107608e69c5cc7c4c15e528b984b2826942b4a3b089f9cc20043d361d9b0ec58292c2b1616cb0ba887d442c2209a10ac0494e62fe209650419827142b8a0be49f1cc20042b160b2b0ff58586c2b020c290a5a854843be92c3985338239c16ce0aa7101c4a0e63ffe1e8d0a5f480e62cba0c3316ec8298c2e4608a30f9e8cf6610e617130ef682bca5bb3165d06198570c17861f3d18ecc21cc3e3a36589f6cc74742d112ed98bf682bca6db31de90e9c49b6610020a2b0f158762c109614cb0fc587d4449b309a105d08560251b30a530a854c3663faa08b4906cc818418013f59853382a9c7601375984e38209c77e13b598bf8820cc44b21ffe91acc28ec3ff53d598400856041322151105a84e566188a085294acc784416a21ef50fda4f9663c2208d0972ccfe64154d36598ea982c8c2a153a598400829742b2a0c4c912cc73b415da2d08962cc791c2a8e083b0f1d8299c154e2f98902cc314416813f998f1d85bea5f331d6313c08558a4f330965041987ffc1616170b04d94f6661802165d047487da43e7a089905a04c6663ffe14cb0b658762c14960adb0ecd8a3a418b932998600823842ac20b40964cc30cc3fa62cf11a608598a5133086d13c44c266100208d10fa887d0414421580938cc532c17963b68958cc29742ffe1deb0b2d85cd42a6a0abd0f814e46614ba08330bae87d7413653e198400829742ffe0a950b4a85774392e16970b9b822dc141e1f1f0a6f85b7c3dbe1ddf0bef87f7c2a021f010eae8237474d133e98fff8dba418ba159b0ecd8212c14961fcb0b65825943c8a1fb91db44dba612ca1e450fdc8f3a4571222e99cc887f2a79d317f104f887bc42a920bc90b444a3a62fe208330fff874742a3a37698b44827b413653b6984f8885a43de133698fed858ec3a76) (ReplayFast.packedGroup 6 0x14d304d987b0c2fe60af510d84c90e106617ff1bc1826cc3d8617b5057a85fcc29a61d930f7c89cd42ae13783841985ffc146615230bfa856d42ae63b350a69852c43a0a09f10ab84c60e16a216f50fda4fa0e2fe21fff14ac8fb624d0717f10ff8825942aca0833061987ffc18aa090f1fbe8287449fa17650a7282b942f720af719fe82d443f9216890bc8879243e92151d0f7a820c413660c750639829cc3da61ef90f4987bdc3e8a15250bb489ff4107617bb05338239c2c923c010439831942946150a93fec5c1c583a2bfd84498781267fb17f10ab2820cc3ffe1e1105da85a24163a0bc904d9854142ae61de30afb87bdc398a1d190bb48f6b43eb22a150fed493f62fe208d10fa8878443f9216889fbec5fc412ca08330bff899f415ca0b6504728734c15a62b0d046887d443c220bb50b44855cc2b2228bd04d9499f62fe215651ede823443ea21e11054885a243b9217c90ac88541415ee15f70e51874642f4a15b91ed68581c14760c3a9edec25942aca17b9057b87314537b3dad0fed830ec2c76083b051d878ec2f0e14a70b03821ec3cce27211e008728c709a1662945ec748c2fe530bd8aea85cd2417b08330fff82e6c3f361d8b042587a6c3db60c5d042e85bb46e81353d84b282974407a0ae51a6e877742c062a3d0b9a87cd42caa223c951ec20cc6bda1ffe911ec200414ba0bd50e7e8560413a6158b0ec585d6a407b0801052e8a77473ba27dd9aee877742c0633dd8b9a87cd417aa16550ac04d77614aa15030f9a4e77668921ffe94eec7ffc2b161f8b0ec58212c29961e9b0f158be2255bb0801052e85a543d2a32090ea74d37614aa3bec926ec5594184e1627041d878ec2f0e087b1baec9c843929275d8400829743ffe14ed062a886c418ba09950e5a87a6c3b161fea98aec299c2ace083b059d826ec14f63a5d939082fc254bb17f1041987ffc17361f9b0ec58212c3d361e2b0f6d8817618ba085d0f7685bb46761279d852e87a6c2b361d8b042582e6c11b61ddd0b0185e4c13a5299d860087fc42aca165d061982d043fb60c3b0b1d874ec10760a3b0f1d82cec2ef61cfb0ac385e1c148e1ec70f538581c29ce087b0efd8249c6d5a14d91d0e831f410fa09c30439829946a4a09b90b24852942c521c949d0ec59742bd21f3d0b8c87d62783b0a7d0fac4b0762cba1cfb0b8387d643ff217190e8c87cf42ef21e270a9d82c1a77db0965041987ffc3e1615030f9a8d7b613d61deb05f58762c10960a4b056d8566c29b60c5d042e8274c2dda31f09176c7a343ffd3ced917a82a1a59db1fb904b24d3b675ca15809276c78ac2d1138ed9f2a8300251db0c010ae082f042b993f6d8bf887fc43ffe08ed0f76827242d1215c90b244f5b614ba0adb14d687b6a4adb0c010ab2830cc79f2285105d385e9c10760a3b04fd8299c11ce09c7160682d042b820bc115b0821cc14ca0a531fd6c7c742a152fad860087fc42aca1f211f3282fc418ca21c09ed6c30042ec236549ad6c300414c21d6105a04a6b63b16084b0e5587e6c729a1ddc9b56c7fc42aca0c330ee185f0c4e2a14d504398324c3aa60a651a928b9d42a1520ad8ab285b14529a372d8600855942cba0c3317e08558c799a0ba70bd387e9c18ce083b051d878ec16761fdb0bdd823ec13f60a070473879ec114e084705dd89c84581a0b411c2685d842b8209c10a6c82fc4439a17e50e7985ae41372087305118283417ba29cd8a8582a14133121cd8ff88559418661c951792829942c9208730a7982722799b165d06198b134449a0c2705138589c10fa1773041d828ec3c7617870f938581c10f6254d05114b5363eb21ed90b5c495364e42384c9ca6c2c0c50e9294d86198528c45020873061385dcc2f86083b05d3852bc449b15650b6287f4a589b1565061985b145981384d8ff885594186617c3043982994392a17250aec8ae362c92165104dc48e367cca0b409ec6c9854294d2d8d95868abe26b1b165d05338799c10761e3b0a538589c510215629b46c58ec4d1b38251e004ea36174e1e6704938a232451b08010bf8827c43de20a310f18896d2511b156505628b262411b2c410f174fc363b161f4a9786c7f8c16d1370d843e87cf24e1b0c650adc4ec36441a15649586c20042fe21e9b0ecd8762c1496158b051585b2c11a21f510b08878443b2209910b4482fdc163e15809106c83642d8a29709606c30042aca0c33045085c847cca1eb905328ea5429b137f5840085fc417361f9b062d8762c10961e4b0a65878ac2c961f510b4485a442b013ef58ab285d14393217d31ce08f3d4174d32f58ee388bd610760ba69e7ac20ec164d2cf58a4e8528c51b124f58be585e2c18d528f58b44826cc124a3f758ed282f925eeb1dbd0f2c4ddd62aca1fff054e8531416261fd30bd3828ec3e0e09c704138781456c215cd0e92830725ceb149d0b244d9d6642a1caa933ac5fc429961ccb0ec585e2c14560a1b0b44821d4169217b4943ac79a43cb13075840085fc4106609b3146282b6c2bb615810ec58792c2996152b1b0a87d424b6b15810fd885a22536b0a5d110a87962436b1f590b5c85da429b136b592ca821ca4d6b16ed0ab94ead63c220b50955ac58143c0a1d450bbc4f2d62c9217790ed883012496b09910ac04e2d610020a5d0ed4884d2416b0a5d0b2c87e642d7a0b68939ac52c413e13b3584b28778c3c4a1572919ac25943f7208ce969ac25943f721f76929ac56042cd21f98949ac7d4413222d64909ac200414ba15a90fcc87dda4c6b1ff10ab2823142b621c9505f8874946e4134358e51856343cc538358b038a0d614761666981ac21cc406b1f3d1e028799a5fab26a50bba4df5618021ff10ab28729c154e16a7051d878ec2a761f470edd8311c392a0c650ac68592411ea16b11d6ac270417e21f2105a048b562aca14a305328598c392a16a70a9d8311a61ab158d047a48356180215650619822842e423e65055c8528c29b21f2504394b5561802165d05e087d5416821f3d0f918f9927cab08a10b9082ae26cab))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9490a884c0ee3f9209f50bc84ff6e3ffe0acb0acd8de224fb71ff10b24821444eb533db8ab28a76c107617fb0a53830e42a2a166294edc7fc42aca17bb053385924780217250b31830e465b723590e5348b6e3c4215809e6dc5fc43ffe0c5d042e82d245712151105158762c3a952f5b862e8896c10b9275b8ff8855942cba1fdb0bdd8281c184e16491ecc87cf418ca1f230adc4856e39f617fb174a87d626cb70a5d041985d8c3ec61ed2992dcad4c3ffd225b8fff82bb439da30629a2dc76d418b9245b84008a7743ea2329b04684816e3aaa1ccb0bc582baa6f371fff04c68d66c5737158b0fc58762c10961e2b138c4d66e1002229b0fe5820ac10960a4b056582fac3ea208d10b9a87cd465371e211df548a6e13e21ef1184c82b2c10961deb1b8d4a26e14aa1f34984dc2fac1496082a9f8dc946c3e792f1b9d8d8dc6e2e6a201b0f9a4ec6e3ffe09eb0ef58762c10960a2b0acd8e6aa4a370c270b13820ec3c7614a70f338f00412c5361b9e0087614742a1666950dc5594120e0a870ec282e143a8a0b78920dc73a42e220c38940dc56e414a20b40900dc200413e21ef10560854842b013beb8a608560257d70b49062e4cfae3fe2156506198725445aa0c650439859243fda161305794fbae2aca165d0a538729c10760a3b04838309c3e0e1f3d05748224c556938eb84c687cd251d715650b2e830cc3b8617c30f9e8309c2c4e083b0f1d85e1c3cce3c011790821ca4ad715650b2e8beac294e1ca7055385a9c10760a3b0f1d854ec184e0a670ffd85bec188e1f3d1e0085f6417061c95059c87d625f57165d04b18798c78020b83101a4ceae780a1f3c91d5c728c12c53dab8ff8855942f763b9514d54e6ae51960c5c94d5c30043fb609fb050382d0429b22e449355c5eec18f6083b0a9d85fec17f62cab8e6c820e2695708010fff85a3467b928ab8ee082f62615731cb0600482ae2cba15430f9e8dcae574a17269395c7fc42aca17250b2487e44157215b9056c827642b46262a9495c728c2b71312b8f5a877d24257164904398294c293a150a9315c7fc42aca1cd10fc8859242e4a1c95045c82f6248571dc1061c4e0ae11f60a870f4c87612405727cb0b8e4ff2e3d363f931be5c762c173527cb8fff82a343daa173499e5c7554166923cb84d58792c2fd52dcb860085594130a15850bd28c72e11421e9890e5c559418660a6704738f00410e608a30f8e821942a153ccb8ab2874943b621e049265c30cc780232a49465cf3a410b930cb8fff85d6c7ea608da97a5c578c1365374b9e008b6024e97165d06198530c39861e6291a5c300416c2300496a5c7f6c2c761d3b041d878ec167614a70f338249c7601364b8b768c6c24c9708010bf88259414ba08330fff8773445160c81054087b8413c20b510a658732c159616cb0ec585e2c10960a4b05cd82b6c3ab61deb046d8766c6bba0c5d042e8777429da16ed0b01826cc13e631b29145c20042fe20965052e87ffc65a616810f4082c043c12300b042e87a6c2b361d9b0ec58212c14961f4b0ad5876ac17361deb046d85b2c6bba1ddd046c8580c2e6a16fd0e7e823f43daa09d3057282d943ea21e390bc84c02e12ca0a5d041987ffc71e60c5d0f4d8266c2b361d8b0bc58212c15360b9b0ead877ac11b635dd0eee8580c2e6a1f350e7e87b5418aa09d30b6985c742c8a0a3305094e3ce12ca0a5d041987ffc29da16ed1459829543b6a32730b01877741736179b0fcd8762c2f16084b0a658232c3db608d105a8826cc2f72151d0bc84c9ce14ba22b30b9a89ecc3bba0b9b0bcd8762c2f1614cb0f7582d4413ea17d493d9c259414ba1cfd0f6a886cc39960acb0bc58212c3ab608db18d9cc14c13a521b384b28234416a20ae50bdc8274c2f223f0d0bad48ace12ca1deb151e8212c15ca0acb04684a2ce12ca0a5d041987ffc77a61f35151e827ac2bd61deb05f582b9416ca0c4504a2859143b16178b04258292c3e9614ab0ad5876ac15b61d5b05658536c13661f510a8e827cc3be608d90bc885b4c3c720a130f2e8246277a70a5d041987ffc2c0615030eee82e6c2f361f9b0ec585e2c109609eb0f7587b6c2a6a09b30a8e85f5265a70801052e87ffc54ba23530b4a87a542a6a09eb0ef58fd4e3b16084b0acd8317410ba2b538f7685bb460c5235384b2829743ffe3d931fc98317410ba14ed0f7685bb460c61d8b04f58556c2eb635dd0eee8580c3e6a17350b2a873f4447a30538b698814e2c8a0a129fc9c200414ba1e9b0acd8762c1096158b0ef589f727b2708010bf88259414ba08330bff87ffc135215a90ed482ea417ce1ed70bfb8303c161e0c8f0f478763c1202170105ae8537476c63de3042e87a6c1336159b0ecd8762c2f16084b0525828ac2dd6161b04ad8286c3cb61deb046d85b2c3e6a17350bea8ac3415ca17b904e98574c57c627e305a885bd43b2216890f768fbc418e927e384da855442fe92be3841985ffc3de615229ef1c5fc43ffe24e3062e87a6c2b361d9b0ec58212c14960a2b0b75877ac2d9617350bea8747413ea3ab50b444938e3ffe1eed0b768c18c3b1614cb04f589e8c4ec71db50f9a4ed8e2fe21565041987ffc140617030fbb879e450461eed0b768868c60c61d8b0a65827ac3d3627a3157c876d42a6a17d50f7585e2c2c5616db19d84c18e2fe208330fff828ac15b633b093d1c5fc412ca1fff046882d442f721fc90b448ec242c56151d0bc58b052434717f104b285594106617ff0fff821743d36159b0ecd8762c10960a4b0515859ac2dd6095b056d85f6c3bd616cb0b44826cc3b4a14f50bea854d43b6a08d105a882b942f721dc9057b8748c2a0a17f30afb87a4c398a3dad0a78874642f4a1d851d0a830ea50470965041985ffc3ffe0c5d0f4d8266c2b361d9b0ec585e2c10960a4b0fa58772c1456166b0b758586c1236095b056d85f6c13961d2b06358286c2e361e5b0eed87f2c3bd608db0b658e96429ee26830a9a85f54561a17650a7282b942f723e8318c1878442aa226c51921825342bc6) (ReplayFast.packedGroup 6 0x302f8fff8263453b93fcf8ac885a225f9f1c95041d85e1a4f9f1fdb0e9d820ec167614a704938bc043ac535cf84c685cd24b9f0a5d0e5587aac3b160a4b05cd8536c6cb61ddc9367c574c5d6e1e589567c28642b0132cf8e7e82cd2459f0a5d0acf8317c4a72176b04758a33e3b16084b05cd85aac11b6374f8eee85964769f0afd04e94ad3e2f3a1ddd11a7cdf2c3d353d4f8565875425a9f3f1b0b2e4d53e3ffe08df0b6f85f7c6dae0a3e90a7c5fc412ca0a2b0ed585a24134a15910a9c4c93e10961f8a9127cf1e42f953c4f8e5187ae2589f1ca304dc4d13e2cba0c330e7185b8c1809304f86008529c394e083b051d87f6c3ff6241b05a04ce3e3e42172111204f63e18661fff054e85dd416ea1f110fb982072431f165d041c830e439b20ae914404ea3e3e2209c89547c30cc3e221fed1c3b821ca591f1ff10ab2830cc18ca0a650b24821cc15621f110ff6827224e1f1e670f1d858ec41b1330f841d87f6c41b13d0f8b2e830cc11461723181a4e43e2d5a1ffe9487c59742e461ca3127b4f83e2d42170c9707c20e465b61d629307c30042cba16630a538729c10760a3b0fed827ec140e0c270ffd820e418721cd90574873a42b721f3d054c82d0247ef165d061989c8449ba17bb063d829ec1076153b059d85fec294e1d6705fd8559c2cc638bb04398528c164624f78e6c87cf415d217d8987bc20042fe20965052e820cc3ffe09450fdc85c0c18c224b71d9b825b411be0c5d04cd8566c3b36178b04258292c15d61deb0b6587cd411a21dbd0a608755268ef0965135b87ffa70ef22d512db828ec2bf63fb78ffd8b2aa5f6f0c3304398e2ec16ce158d051d8729c3ac53db7846d8574a5b6f1fa10ac04d6de3f4a164892dbc559418661f870e53872543c161662975bcbcc43d5536b78e6c82f624d6f0997049f872dc2e9e149f04a285ab42e0624b784b287ffc39522f36985bc5c0c12ca1fff179bc7ee4131a0c61109b4ecde100217f1041987ffc7dae1e590f7085aac426e084b04b68a6c2426f0801052e8e7742e6a1f350f4a8d0dc2b5216c10ede8816c48b534378400829747dae1e591deb8530415560b5d0bc589f5e15d61d549debc25943ffe1fb904c6831843cb239dd0b5585cd43e6a084b05658916a7daf1fff04c689b5a6daf098d156e49b5e18c209650b8187ee4682922d78ac685c8c3cc52cd78f8889e5269af39dd0b9a8916c3e6928d78ab2859741866356712f3854542d160c8b1cab854f429860ac304ab831dc652e1cee9cabcff9c3f862d970f4b852dc113e0adf061f87d7c3ade3c010bb48299c3cce0967041d878ec2a761cfb0bfd85c1c3a0e0bfb0fac85f642b621cd90ffc874642ef12d9790cb82afc2d3e0b970edf87adc412d21978ff8830cc592e0c250a4b82cdc2ade32978bb485f64420e17fa964bcbc5c7e2e17690f77828dc11de20979ef38f0027e2f3517150b4bc5e18021ff105f087f84149208d7118bc20e4780226310bfd4d45e18021ff10ee885f4410921d77051b8f0043ff20a67041d85c1a542f165d06198f79c602e1ce30b7187bbc100a21070b834c05e638e08ef1e004ff9e18661c9f05af822fc2b2e153f055b88f9e10e63de78f33878ec2c763dac92f3c597418662ee70a6187f0c74ce1e3e9773c8b9c65ce3a670f1f85a7c7ecd32e79d3387d7a45cf15650b2e830cc39860ac30e778598c2a4a176910fd4fd9e5ef637270bb782e5c3d6e17690ab28dc9c2ede2d678a928f91a6acf0c010ab2859742f521fa904348783c13ee1f590fe18d7ea74cf1ff1061989e9c2f8a0c250a4b82cdc113e1e5f0ab78727c2ed21fc30bec8d81c73f527a78ab28889c4c4e1fc31b9387a5c296e0adf0eb7854942ed220470a53820ec2f7609fb139085594394e0aa70b53828ec3c76153b0ffd85bec188e17d90fac8725416721cd89b93c30043fe215650b2e8849c3ba217d10bc482124146e15250bb48d81c5df5212799138545c2ed236071add4989e16be1597055b8c89e7f0e2c269113c22fc3f862f7a9613c59747f8e1dc30f9e8a09e124e0b3b0e9d8f6b27f8f156516e3823bc2a7e15250bb48f1ec5c8e083b1c3d4b71e2aca21c705b7854942ed231c78ad8892ea438f1ff10ab2830cc588e35bb1f2385f943e4a17251ed6879843fb60c3b0b1d824ec4e2a083b051d878ec2a761cfb0a7d85a1c10f61e67058387d642c92087305bc8302c750a214785b8826127c8f21071723c5fec294e17d910ad8f6b439b2163b0f1d877ea588f165d047487cf4184e083b0a538811e2b1a1d629fc3c59742c7a2e870bb482dbc3f863e07041d8529c560d2d87861987f6c2c76083b0f1d8529c3cce25010b314ba1e550e2bfb051d830ec7b592a878ab287f0c16de15250ad88f6b43fb6093b041d854ec39f61707058387d643ff21f190bbc4ac1e2e4616629983c7ffc299616cb0ec58292c14561d9b18cc82172620f14a71083c20ec7c0f1fdb1ed64b81e497214a69b03c30043fe215650619854942ed22bfb051d857ec3ff60c390bec82f84184a1cd90f9185c642cc62e590fac4afee2cba0afb0e5387d642ffa16629afdc54947df60afa9cfdcf1ec70f631fb841d85fea43f71ca71f7dc8d642fb12efb8ffc85c1c3e0e0887041d828ec3c7609fb06138299c394e08070bb387cf42fb220550e6c4bdee2aca165d06198738c2dc608d70f77854942ed208050b8387c1c110e083b051d878ec13f60afb0e538201c3eb217d9174a8736278f7165d0b8882ec475760c389c3dc30042cba1fdb061382d043e7a1f550449855f43a4e0a3b057d822843eb12dbb8faa82dd26b770c010ff8855942cba15250ad8892ec17c21fe1041c8eaee2ff60807041d878ec184e088715fe87cf2497728bb1ed64e2ee3bda38b8945dc7f6c2c76083b0f1d85fec4ffa1dfb0e6c85f6256770a5d041982d0c3e860874969dc2974106608e306264e4ee2aca165d0ee187f0c16be14bf0f1f87cf43d160ac50ad68f3e244770a110b444f0ee10ba1d1d048e85f524877303b0bf84e0ee2fe2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d410f2c82304396a1fb4a9b0c2974c4c21d8b0ac58246c17363a59273087774120634ab0af585fac2f161e4b0b8d8756c1356154d04a68796415f20c12a730c297416061f350af585fac2f161e4b0b8d826ac129a15bd0f2c5898610020a5d0fff827ac18360b1b0f4d854d43e6a0b9d0bbe82c0c3bba179b042d8316c2f160a4b0f2585a6c3a36164b0b8e8e96413aa1cf50aa6856043e821fb4a5d0c25942aca1fff04a887a34d1425da18bc282114128a0a450af78257c12de1e8b0ab287f3c934316790a92946863fe215650aa9853c43f5a17d305d387e9c18ce083b0f1d82cec2f76084705dd89c8417e21c9505588d6daf94315530a78856c4994317d305d38319c10760b3b0bdd82eec74b968a18ab287ffc3b9a5fc10a569bc843d1616ad04af5bc8618021ff10ab2830cc3ffe0aad0b5687f3c153e095f0b3c85b1479f2316113c4884247b722851139082e9c2f4e083b051d855ec13f60a670e5d87fece4420b410f9085c8417e216b10b248224464a2089d0b94821cc18ca4a218e6c8b7e2e4430c010ff8855943b8209b104e082f0417e23d610bb88e6042c92372d0b928dadad043270f1e0052086100214cb0e55980863ea216210b2c5ff0629da094cafe0c200414ba58c1046887d442c2279c10ac08562c1716164b0ec585e2c3c961cab04f58232c18b674c13ae0c240c4f9616590ff485e42f3830801052e87ffc3c42162104c891304160609030eee82e6c2f361d8b0bc5827ac3d36169b0a9a85c7495831db505ce5cb0614ba158b0b258762c3c9609eb062d99304e9831ddd05818a26ac9830903185e513062cb223cb0b9a5630614ba14cb056599d043b16084b052a8562c17361deb0eee8240c695557419e528e892ce830a5d0a6582b2c3b16084b05cd877ac3e6a634185818240c3bb97d418ec885a22ba8317e90ac05b5063ffe14ed28a05d5062c9216650439595063fb6163b041d878ec294e1e6717cc5c506294e7e40a8a0c7ffc191a161d05ce5f9062ac67b010eb15b9062ac636810eb15d906d7020c32ab20df1043ac614a705538dbc410761e3b128d8299c3f4e6580a120c88ec2b017c4197e08570c17863d0f0ab15d1063ffe14ed0f46893f41739784184478563cd40238b4a420c93d413f170418b2e87f6c3a7627cf041d82cec294e0ba704938558c3fa617d30efe8dc32b703174105a05ae06184e1627041d878ec294e0ba70f33976062ac61d630fe985f4cab0317731360596062cba0c330fe985f4c3a26091313485c6062cba0c330b298254c57217e818400859643cb208190b3485602ad03156333808758a8d031cc50ab25ea0618661fff054e92c042ac61d631d1282e9c2f4e083b051d8309c14ce09c704138be64664a1ecd0a798307291032899106c5c206960215631d1282e9c10760c2705338b6029e03358d04395dc062d8a1564ab80ccc3c174d67018be18770c7a1d7b0185e18570c7a1d6b0185f4878e296032fc11bdc8dbc44a3563018b2e8299c3cce083b0f1d8529c2c4e31c10eb15940614ba08330fff859cc13c62b4ea480c297410661cab0f558762c14960b9b056d8536c136615d304e98278c17261ddcad00c528c2d716a019c828259294031ddd04d987e6c10961edaa100c258465517c01852e87a6c519e159aa600c2f0c15e574018bc387252a8030801052e820cc3ffe3e5f127f87b742ec608e305ab879dc2aba1f5d1b2d8973c2eb61f5b046d879642cb21d8b0bc58212c2b160a2b05a587cac2e360acb04758566c65de26ef0576853b42b0215110b108754249ff08010bf88259414ba08330fff88efc3d0216d104e8857443c022cbf0bad87d6c29b61d8b0bc58292c17360adb0bed87cac18d6171b0f5582fac3cb216591e5f82d343a9a1dbd0e768777416d209b30b7e82bf429fa09f90b9a875942d3a17f291dfc20042fe224bf0f70827842c022cbf046d8212c7a9d3ebf84b2829743bba1e69049282f942b4a1ea50a8c4f2fe17c62f0c965fc574c17c63d1e925fc2974673e3b3f0ec5872ac2eb6165904e982bf44edd3b3f84198562c1456091b05cd82b6c6dbe313f0ae98c57c5e95313f8400829743ffe1f5b046d8536c2f16084b052582d2c2e360acb0acd87aac2f3a1e590b2c8b77c2b020a190b108b1bc3bba0be30ede85d3470761d5096efc200410661fff0e6085b042a9a174d06268578c6e8136df840085fc412ca0a5d041987ffc15da1ced0b44826cc3b4a315f0fad8236c29b6178b04258292c2ad608eb0f5582f943cb216590492879a472bf166915678777262bf09d304c989dba7cbf0965041987ffc2b1e38b50e5582aac2d561eab0ec585e2c10960a4b056d855ac11d6159b0a6d8274c2ba615e30ff18b7ba673f08010bf88259414ba08330fff85a542b2a17df0a80875747a3e175b0fad8236c29b61d8b0bc58212c14960a2b056d87cac2e3608eb0f558796416d21fe305a6825342a921cf90e76889ba7a3f0965041987ffc13a615d30af187f8c703e0b690f2c872ac155616ab0ec585e2c10960adb0ab5823ac2b362dee9c0fc259410661fff0b9587cac11561d8b0bc58212c15b61f6b04cd875ac5bdf09b30af9827cc17ca179d05768249243df1dbd04b48bbbe166a36ef8e90856024ddf08010e6085b04169932ef840085fc412ca1fff0bce87534129a0ac105b4854c439f21689041482f924edf17f104b28297410661fff0ae98a2bc17c615e30ff182bb43bba0b9b0fcd8762c1096096b0bb5878ac3db628f49137c5a247eea09b29637c5fc414ba1fff0a768a2bc2eb61f5b0a6d8736c61961d8b0bc58292c3c960c8d0ac5828ac3fd60b9b04e58286c2e361eab061588a34396a1ddd0f2c879a417c61dbd0f5e825a42e9a0a7504a482cc2515f0a5d041987ffc13a615d305f18578c3bba0b9b0fcd8762c10961e9b0f6d8c7c42f39392f8419872ac3d561d8b052582b6c29b609b304c98274a545f158d0e9f4c8be13aa17349117c748470293c2f8fff8263469ad342f8ab38be62485f1fff0a7685a3418b9) (ReplayFast.packedGroup 6 0x8d120e48c0bc1616170b0f8589e6472320b430fa18795c10ee0b9f043f82bfc2d8a74f138149e7242a6970298bf887ffce39217f10bea856343a7e5cf1127e9d104594a1689042685afc2f5e1dc905368728c105a1e930be997726174e1fa7041d878ec14ce0aa722e4cdcb42cc579c98fff856343a7e24fd25605c72613ea1d91178482e72839317f1041987ffc12da156d05ce5db26100217f104b2820cc3ffe7b492c64939242b027a8904b6855b416fe507105ce87c2c128a159b3e008212c2d564490ac64c200412ca08330fff82acc15fe1f0b04a285c0c785e39dd25a482b2c2e6a222f0ac05ed2611a66e893ca4939229693080126a482344682a0acb0b608212c3bd61f34a6a4c2004118214c10f2c88f2c3e697949b4a49b92411a169498e6585e2c14367e491517585263f320b050a8c5f9262c221655159d5b9262c222a2ea724c7ffcf892507131f082e6c3f361d8b042587a6c3c561edb3124c9e6484933fdb062e5f126100217f1041987ffcff12096d0ab682e742b361d9b04258292c3bd616cb0f9a8530411a17f8984008259414ba4d890f728f0bc73ba14cb056599d042e6a1d8b0425855542d820b9b0b55877742dfa0c58a6c4c2004f31267410a6085b046829798984008259411a23c2f046087d9439ca6a010f2c5fa26299638a519835ba2610021581061094a24133e0b9f3d44df1c4c4621d8b05cd82b6cae61528984008259414ba165d041987ffcaf6209030581941c4f8e20b430ba187d0c11861e57043b821fc3c660b333a788532c39960acb0b658762c2f16084b05258552c14560b2b0ed585eac2cd60b5b04e587cac18d6156b050d8756c2d561deb0ecd9902415aa1e350f10874843baa1521049c87e4c2f5e158d0e51874fc73ca26750a7685afc3a5e15ad3b808f3e45a8a1f3d0f298fbd4143e08450b5287c12c8131535042a856342fe215650e9f831542d7e08132e7885a24429e16910bd78728c2d8a17f10fff957c410ba33e905e4820a42e620b210bcc82e64103259f10ebc857e4124955f184b287d9439ca1ee52cf8c2004180216f1053685cc44f120b4104d887704b5e20c290638824843af21f993d78c27e416d15af18bf882f241642316105cc8598c3bf237750a77573c63ffe1e110f76831d2e9e308010bf8825942aca1fff0fa88234413221e21051085a443d2217af0ac68728c3a7e1e110b44874bc1456162b0f158762c2f16084b0e55827ac3d36089b0b4d8546c2a6a0855062a876d42d7e084d05ce831742e3a1ee506168bb943d260a690b62829b42fa60ba70fd3820ec3c7617bb05038309c14ce0847055389c84709a3d60be38c5fc43ffe63e105cd87e6c6fea1d8b04258532c3d361edb046889e6457d550718bf8820cc3ffe096d0ab685efc173a234f31f055ec6100217f1041987ffcc4621d8b0ed582e6c15b6158d34d895cc412da156d049f82e742b363f390425878843bd61734b4d8c200412ca0a5d041985d0c11860ab30f2b821dc10fe1d3f245887cd42e6a0c550f10874842d7e1f51049c856b4159617af04258728c2d5616590bc28211462c20a1f0b318c614415948b18400825943bd617eb1cee8212c3c961ee50565826acc04157318400829744f323c2f1cee82b2cce82173504258748417aa16ab2e98c77743b7a0c58a698c5fc412ca1565041982a243d8a09c50ae287714112e09370e9b82fdc163e1e9f0acf8767c18be0a5f0b04854242a661f333df085ad4bb424c30a918c29b4eda1623184008532c13d65c318fa8878842e694c318ab29b344e5a2095f0f4591f84a06158318bf487a443ea22b250b1c540c6c7c20b9b0ec58752c2996086b0ac6820042aca77012328953443f9e1fc30eb18529c394e16a7041d828ec2a7617bb04fd8299c3cf61ffb062389c8411a20c110fa0823042df2096f0a928725410722c8f0e6c53b462b5a76d1a5809d9042ac6574117cc5eb4614ce6301041d8794c4e1172d184b287ffc3e165be105f28b61417356cd1b2089bd4299a31d3b130099502a9a3151104685934612ca1fff0f8582f942ed608eb0ec58212c173616ab046d9af8453696f51840082974ad2274513d28919449aa21cab04d58762c3c960b9b0bf5877742e6a1f3505ea999429aa30801052e879642cb26e5104f5877ac3b16084b05cd82b2c3bba0a190ac08230411a16e51840085cd43e6a1d213328c25542b01465184c687ffaf4a30a5d0fff8562c2c961d8b0f25872ac13d60c5b0b2c877742dfa35ceba28c7ffc3caa685104d58792c2fd638eab428c20042aca0a5d0f2c85964729a09690ade825bc3f9e15250b3c87f0cb3227d910ec58562c2b020c210bf48c13c686a1caebec8c25943ffe1ecb0bb582c6cc1220b3105f2826742e995991840087ffcfd2215810ac58762c131a6090bf48c20043a420921059a8c26c3de156918fff8263410024f1130488762c2b1644910b55826ac10961e4b056585fac3ea21f350b9a8555445b544918400829743cb216590ede825a4ce8234ecb048c2974395609eb2f88c79643b7a1f34a788c29749a22158b05c58592c3b16178b0f258532c395609eb24108232c18b65d118fa89d7043bb94d1184009c4443b1614cb0e559208411a21e59046085602e2230801052e82a6c17361ddd2d08879642cb20a190ac0823042d8267410468568463ffe0aab0b55826ac2f16084b0f258726c2b3617eb0af682e74c982202ab208c55943ffe14ad33f085ab4155a095f0f4585b14153e3cf918b08a144174e083b05338ca12cfc3156523f0c59e43f9d7be1a5d08527ab7c32779052e5af8614ba22cf0ade8574aa7c327cb0eee58f86c6820a5ca1f0c20043ffe14ed062a94d84e58256e10ec5827ac16361e9b0aad854d43e6a0b9d0eea82c0c179a15810aa6825343a620c12ab70c29743fd60b9b2c708777416061f350af5877ac2fd6178b04258792c1436159b04d59b5043cb21cb50f5e85ed2b1c3080104818d2ac2baa15eb0ef585fac8982178b04258792c14320a1b0acd826ac2b02)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6285057f8f5e42f5e76853ac285a24ee026584bac2d73c43c223f80b2c2c200414561e2b0ec58212c13d61f8b0ac087884394615350ab183154a50a16bebb42c5fc43ffe1fc905ce853b4394616bf0ab19dc04a50b0a6d258058a162fe209650fff87c2c128a1703042e83174d3d21fc917a05e21612ca1fff30429221615fe1f0b2842cc0bcb19160858fa88532c39961d8b0bc58286cb9e2214f0bd78728c2ac614a70553820ec3c760c27053387e9c2aca16c52f0c5b4163f6236f8a682c3154ff8175058b088fe04fc9165058400830043a7e14f53aec828042e824dd9266882d042fe209650fff957e42f0a1ee505b282114128a0a451cee8287c15fe14ef291885afc12aa15350f9a82b542f325ff92b9c8217418ba1fc9057685a242c56178b046582eac3c72243aaffcc5fc42aca1e9b0ecd88e943b160a4b040485b2c429e08d10fa885ebc3a5e0c1105488728c2f4a4df98fe1854944c1d55f98bf887fc42aca4b490b8182bfcb1f21e9b0ecd88e943b160a4b0ae4820242d96214f046885ebc39461d2f3b808558c3f8652310a538729c10760a3b0bdd8299c2c8e1f470b2489c84857217251547563e62aca66792f3c8762c145667790508823441596084b0ef5854d412aa4f38b3bcc5fc4429e16890bd785724394615630a538729c10760a3b0b2387d1cc97217f10fff8593412aa15350ef58212c159608d10fa890ae43f9208ed05ce579e6100214cb04f58234429821534b33cc20042aca1fff056a878d4ae720a913c5c916e41456162b0ec585e2c29961cab058d87bac11a217d50608823043e821f990e97877a43f8616c50eb1948c4294e1ca70b5f820ec147609fb050387fec2c8e1f4736dc976e461aa08ed2eec576e6a972165cb6dcc55943fb20c390e6c85f94525545b98bf887ffc2d1215c90ac887f242f5e0b9d0e51823b42ac614a70e53820ec147616470fa3992e42c9a42b904688532c3b1616eb24ac50ae62cba0c110e9787f0c53b608f52a5cc25f439a964b98b5f912e6ee025230bc5cc5594142208d10a658732c3b16178b0b7585c6c2faa63d9279cc5afc2d8a5230ab9cc5fc412ca1fff136c87d4429961ccb0ec585e2c16561dab0b758252c2e3617d5341c87924142263d90b5f978e42f5e1539049c87d9417320c5d0aa487b02bc731ff10ab2830cc3ffe1ca305288558c294e1ca7041d828ec2f7608c705338f6ac16ce16490b8687f0c143a1c9d05ce821cc11da1f251c285a0e62fe209650ab287ffc2d12214f048e85ebc10ba1ca3052887d942ac620790a538287c107617a50a4c8281c2b7163d98fff82bb412625dd985ce82f342a994dd9b2ec85592ebb3156522ec997662cf21d2ea2ecc200412ca1fff3d6c82bfc3e1609450b8190fa49db2084b05658f0ba9db308010b55877ac2cb21d210b9a5eb6610025f590515858ac3c561d8b0bc58212c3a9614cb0e75827ac3d36169b0fc585604100208d10fa8878842a6a1d55370c8544281b30bc30ff6823d2beb3080104b2931642b02158b05c58312c3b16178b05258752c2996086b04f58232c17561eeb0fd5823443ea229dd060887d9439ca1ee538ac925663b9a17d4b8acc5fc42aca17350a8882024129217910e97828e4d5d21e390fe1875e417321d630b7c8529c394e14ef041d828ec2a4a09fb1fdb531663fe209650ab290e642f0a0b65042282914b0620a1f0a7785ebc2f4a1ca30ab18529c2d4e083b0a9d85eec13f60a07062389c84392a15250e928536457194399840085594b8321d8b0ed582a6c83321d210f10824e42f5e16c53c8c52666294e0aa7041d878ec823141998bf8855943ffe0a9d2d8c8566c3b36084b052585aac3bd616cb0a9a8bb9411a21f51042a829a4182216910f4885b14a46216890bd78792439461d2f0ab187f0c394e16a719ed828ec2a760c65055487d1c104e0c470e4a9e86411e95b198ab2958643ea21ccb056585e2c10960aeb0ef5854d43aaa16c5370c8853c2f5e79198e518558c294e0aa7041d878ec184e4119853387e9cbc331fad18985b8662fe21fff040498862ac3317f10b48968642d117a198f9282072b43315650fff85b14a46216bf310cc2bb4173a1dcd0b8e570662fe215650fff8532c39561e9b1772823443ea20a69060882a442d221e910b4485ebc16921ca30e9782e742ac61fc3050e8529c67b6083b0554831942af663e98bb885ca287d315810ac58762c39d609eb0f4d85d6c3e6a0c5d0ae9879343aa969e98400828ac3c561d8b0425872ac13d61f8b0b2c8dbbc2e6976e9840082594128a17030f9a85b043cb16ae984b282a94d60172e98bf8823443ea20a113ea05f3a62aca70e92e94859e43a5e092f3274c20049c9278e9bd44856043f16466918175c3a63a861fbf3fb485634167d7f69ab3498f84e6d26769051596da4bf516769af34995a415b65b698b2a8762c13d61f34b9b4c29743d36159b0ec58212c2b161deb26b4cd2ac3e6a0a550eee595a610025e69056d87b6c3b16084b0e55873ac13d61f8b253485602bcd317f1041987ffc4f32205cab34c7e6c54ba466984258ad92f4d317f104198eec43ffd4a69840085fc412ca0a5d041987ffc3e6a173505ea874842cb20c590f72876f410ba0c5d0eee87e6c54ba084b0eaa87b6c77615fa984008297414561e2b0ec58212c395609eb0fc587e6c2b0263e10f9a85cd417aa1d212e98576a610025f2920e493aa4b3524aa905159c6a43c5559a9840082b6c3db671a98ec58212c13d61f8b0fcd85604c7c2322ea754d92a495520adb0f6d8762c109609eb0fcd98aa295531fff13cc972a418b962a9b1f09d2a4f95315550f9a572a63ffe2799147482172e9530a5d31f094f82c9530a5d0515878ac3b16084b04f587e6cc7c21f3513e5855543bb95f298400829743d36159b0ec58212c2b160b9b0ef598f843e6a173513e58275486531ddd0aaa85602ba5309650ab28297410661fff3b648562c17161f8b06258762c2f16084b05258532c13d60c1b0f4d87bac11361e2b0f6d8746c3ea2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b30fab855dc2cbe157f0e7f855743eba16330e999525481e960f5ac2a9aad281eb080104b2956d42f0a084504a282914123e1dff0b77909d418420a01040087ffc73ba6a75326a905d418ba099b0ecd85e2c14960aeb0b8d85b2c7cb208d10fa8988943c426f24a0bac30043ffe08ed0576856fc14da2789058982d04449a4cc514765a9d62b922d310fd68554c29e24ca0a13ac20042fe26fb523aa8e77453ba158104aa93494e0ea59350b4490c941455707584cd8766c2f160a4b0b8d85b2cda496fb58400830042b7e0a6d13c482c4c2b62224d05d38319c10760b3b14ee85eec17761581139085d0448f20bf0aadac20042fe21fff2daa9a8d4a96a39dd14ee856042caa16110a9a82344299616cb0ec58292c145616eb0ecd8f0ec2d116ab5840085c0c2ba625cf0bad8536c3b160a4b0ac582facedd21580aa5ac2004605e15810bf887ffc73ba67350b4488e9414560c5d0ec58532c1636149b046890f142bd96735840085fc4b26a1e9b0acd8766c3b16084b0525852ac2cd616ab0b65823443ea208c10be4856443b926148ac9ac5fc43ffe0c5d042e824743a3a1fc90fa88532c39961d8b0bc585bac393617d50af6825542a696a358bf8855942ffe1fff0610961543bfe16c521ea87cfcc9aa16910fa88532c2d961d8b0525876ac2cd6095b0ecd8217410521d1d05e482c141246091f0aa987eb429e2158d35e28205418f27cc51b6c831ba87ab0c010bf8825943ffe47550adf829b44f120b4104d882704c9aa16910fa889b647e7214cb0b658317410ba1d8b0525820a41792166b0a7582f94160a0a25048f8554c2fa60ba70bd3820ec147617bb0f3d89c847ed964d5840085fc43ffe16890515858ac4db21d8b0bc5826443c420a210f4d8226c2d360c2d0b8e821728eab242f1d989ed92b6ab17f10fff82024df2a4d550f76831743b360a4b0b658f9629aab08010bf887ffc605e15811cee9195418ba085d057682d2411a214cb0e658762c2f160a9b0575959563aaa4da50a9a519562fe2099b0acd8766c2f16084b052587cac18d616ab276c85b2c11a22ee50ea482524173209f9105a56156100217030ae98973c2cb214db0e908292c17d61734b7cac200414021741364a87cfcc72a1dff0b818574c4b9e14db11589dba2c72b0c010bf8825942aca1fff0b6282844474a08d1062e8732c2d960aed0aa485d242f160a4b0adf831ac29d60a6d04fc82f944f1216ef0f978729416821f210a92856c42cf21fc3126e88fdc42120bf0b64ac7ffc3dda23a5062e5525612ca15650fff87c2c3eca1ce50f72877fc812a16790f9750256cb4a16b53ef296054d62a17f130928762c145616890b489b412d62b7701040090f942e8216553492856fcd82a08ed2a8a8762cd64955158bf887fc42cba0a2b0b44857242b5a3cf914288f6e42f4e1649051d87c1c2c8e09c7350a93c942dde0b130ed890852d42b165d0418858c42dde0b13210acf32c2b9a5c1584be85352d82b14f53592858443b1608d10ff59d794399558158bf887ffc10121eed37f298f9412220c311127827c2dfcb08010500853d43ffe3e59309285b2c3b160a4b054d9dc943b3663c4b1f2c200487cb2b9b0ac05f7962aca16c53b72859548bc975e58bc5872d414361fb4a2f2c5ffc2c2208d10a658732c3b16178b0ff58286c3cb61ec3043a853d4396976e5b0b2993943b1614cb0f65821ac16362ca53db2831bc2b7e17310e51829b413f216ef0589977243fa564e5840085fc42b160a2b0ac085a24184215c90b4887d443996178b04e5831ac2e367b650adf829b4b6c97b65a68287ffab6cb0c010ff8856fc2e6227891e7c827e416823db9142885bbc3b8216490bd382c4c79723ccaacb2c7ffc13aa1d1d0a9a8c4ac17396165840085fc42ffe1fff040487bb4ab4a1d8b0ac58552c3b96166b0ff582a6c2b026ba50f088f96439960acb0b6585e2c10960a4b04e5874ac18d60a1b0f2d93b643b361f4905ce822c43df20b990e8287b0cb9e216750e5a878d4a2821ef525525ae963ffe0c5504a685c6c2f1615eb04cd854d4173a4da58eea827542e3955a58a658f962cb4b1f3f0ac693892f34b08010bff8562c2a961dcb0b3587fac2c361f1b04ad85604296a40a504c882754470215230bf487414954b097105905ca96100217f10fff912943b16158b0515856042d1209910e8e8f8e2894b17f10ea58532c7ab21f510fc587644109624eca052c7ffc2daa161d0fe65bc963aaa1534a792d210413e1772584008562c3e36158104388775418596b2584008532c179608d10fa0827c2864b1d8b0a6582c6cda4b43c50468534963ffe0a110576824c411a2154d11988732ad24b1e3104f882d34466217cab092c200429960bcb0fa8828843de14e258ab285b14d7895625840085fc43f9216910ee4820b42b02089b0bc582e2ac44b17f105a4825243a995c25840085fc43ffe158b051587c6c2b021dd5061687f3414420921053887a743ea216890e6582b2c2f16084b0f9585c6c2d561d4d0a98882d2d78b1fad3b2092664f5a22f98b1e2c5c74173943c58400825543e820b4cb6e2df3a4a48a7944bae2c7b94ab8b09650fb2873944f326a01056d87b6c3b16084b04f587e6cee897ec58fff8562c3f161d8b042587a6ccd8b1edb062e9e9a410b95ac5862e821742fe208330fff87874123a3768be62cdc2454355cc58fe987b34998b17a7051d8271aa98b158b0b258762c3c961cab04f58316cee8970c5852e857ac2fd6178b0f2582bac13562f750eaa5dd1614ba63e13048859642e6a5b458b7e87772d68b08010f4d8566c3b16084b0ac582e6c2d561deb31f087cd49db21e590b6085602f28b0801272491914a0e241c90f4d8566c3b361d8b04258292c2b161deb0b65970c42b014645bc7482002f48b7f692838907243d3637cb39b4549162aca0a5d04198750c168617430fa18230c15661e57043b82e7c10fe095d0bae82cccca0a65d904009d414d70a1e9b0ec58562c145615810bf88fce4eb0a3614b5c2c5fc4f10a) (ReplayFast.packedGroup 6 0x8650b298289c49ba0a3b0a7392772c07b156506198220c12a67e410a5385a9c1076153b05338239c188e0873043292774392953dd8bdd9ee741076088338a0577762b061f3d3d2e8309c164a083b0e4a8759c3f4a565d0b24527763fe215650bf2874942a161c9d0b2457b762f760a7b041d82cec294e1d670ab38e2ec49955add8a538559c49954add8ff885594294e1ca7041d828ec2f7609fb0ffd8592439b21725041c5137617f6153b063d56376164a38bab46ec5c94187148dd8bfd87fec10760a3b06138729cfd3a172304b153d7614ba6b5d3dae87774f33a0b68bdaec200443de0a5cb5aec20047ada1669156754d761516088b043950d762aca1c950602832142ef14d5d8b2e87cf46e560942b2aec29a41871455d8b2e830cc2b860bc3181a525763fe217bb048382a1c2c920b7910a35797610961f9b31f053976393a2fb8bb2ec21ccacbb0bc3048987fb415e57a5d9e878b53ab4bb1c9d0b945a9761866157b053385ca4393a0872a12ec597418661f3d16a7899542c4d745d8bc38311c1076153b061385a9cfd39685d8a7d85a1c61561684a82ec2594154a0be905f29a8042cb2176b1be598f82af3b0aa505f49a8042cb17b9d8bdd821ec10761e3b0a538589cfd39639d8b2e87f6c3a76083b059d8529c124e1f3d0ac18570c3ac5799d8400829743d560beb0b2c879642dfa16c1059a5fa762cba7e410ac187cf29d3b17f104b2820cc136615ed0af985d2417c96a9d8400829742e0654012c8e99474e13a1e590b2c856f412d215d30bad8536c3b160a4b0ac582fac5ddd709d8bf88259410661fff0e5582aac2d561eab0ec585e2c10960a4b056d8726c11d6159b0a6d8574c13a609e304d9827cc2be6179d05f285d242bd9651d852e876f4137a26ceac8ec2974f802581d0b2c970749c3a0a192576877746f961ceaa70ec200414ba7ded0ac08562c2c961d8b0f25873ac2eb60c5b0eaa8274c659e1ddcae0ec297413d60beb0ec58292c173614db1da787772b03b17f104b2820cc3ffe1cab0b5587aac4b9e1d8b04258292c725e0a9b04758536c146615d3248092fb63ce6167305f285e741052171cbef6c2974f3da1e590f558973c14960afd0a6d8274af3db0801052e859a42d820b350b7e877741736179b0ec585e2c2ab6175b0f758574c13a617d5050985f34ca014aed8400828043a4233cab176c54e418dd42ed84b28559414ba083325d68742c3d167f6d0f6e827742ec608b30f3b855743eba1dff04a2983d2fedb0a5d041991db415ba16dd055985edca109476da9369e9b46a9e636d04db8743cd68a41c8b1b6c200414ba756d056b8240416ba7df4bab6c20042fe20a5d32748780418120b770b8195004919a42cd04f582fac2fd61d8b05258792c173614db04d58dd3af4db096504a2828fc16ee1f8f3ca2549b612ca746d04a282dfc147e0b770fc79fda2e8db0801052e941b42d2a1e95046f828fc2a6a1703151e541b6ff5a09b70e879e912ff5b080123d695eb415ae09013efa55eb6fed2264b05bb51eb614ba0b5d1a6e82ddcfed14bad840085fc412ca6e0d0b4087a0415a216d10f68827442ba21f0904f3854dc2b6e17b70fdb879dc12ee1e010580830243c1275c5052e820cc3ffe75cd2b9685adcbe5a6b2d0f2e82c0cc122548d052a87cd43b16084b0bf5852ac17360adb0eb5823ac2b361e4b062e826ac2dda1e590b2c8fafc13655f2d84b285e14128a6b0d05bb55cb63ffe242f0a76831545482099ab596c559410661fff132582ddc2d8a562d048198f841736179b0fcd882f43b16178b0425827ac3d361eeb0f6d8317410ba16ed04d9854742faa7dcd0a9a558b614ba1fff3816827ac3bd617eb0ec58212c3c961f4b05b582e6c15b60acb0acd826ac3bba0c5d042e859649a1a1fe90bc887d42e05b0a5d0fff87cd42e6a0ad53ee68762c2cd60b9b0eee85bf439fa16590b8285aac2c6e084b2f268566c143a085cbee6c7ffc29961e9b1a2d82342eb9b0965052e87ffc396e474d05bb825142e06540124669f00418ba085d2166827ac17d617eb38628762c14961e4b05cd82b6c29b609ab0eee9a33447e142cd852e87cd42e6a1d550e7582bac3b16178b05cd82aac3bba68cd8b7e85962919b0a5d0fff952341096159b062e9e2342ba614db052587aac17d65f10a3a6c25942aca16c53a4685934e49a08450b1b87ffccc9a085d050e87eb42aa614f10be982e9c10761cc70ee3829342e59714d852e820cc3ffe64c10f0e92802bc9b1fad0aa9853c4115a564d997a85f4acc9b099b0ecd85e2c14960b4b0b6595342e49b0a5d0fff94a34e09a0c5d0f4d8566c3b361d8b04258292c3e960b9b0b55877ac2d965d10b826c7ffc39da0a5d041987ffcb51a1ddd0ebe91a343b161f4b0b3582b6c1366758d042e8566c3b36084b052585aac3bd616cb3ae087d42eb1b0c010ab2820cc17e609f30582856343f5a163735e28554c29e20815063c85f4cf98a0ba70450820ec7055468d8e55827acee895a8d85cd8762c3a9614cb2a6854a3616061e552a4699d04109608d10ba585442e91b430d0b5b5523614ba16ab0ef597c42f11b0a5d0419826f42ce61f350af6857ac2f161c9abf86c7a6c1336159b0ec585e2c10960b9b0575877acc7c266f4b586c2594108a0a450b1b99fd4186d430d8ab28563489726d0d8b3c82f5a9a1b0965041987ffc4f961ed50a8e877ac898209b3042587fa418320973047582e9417c96e0d840082974841a16950f4a8237c2dbe17df3506c54d413d61d8b056d89e6473b9420d84008259414ba46f505f387b5c2fee1d0f05878223c2b1e090105ae9f7d48fea17850422829142bee77f50f7b53fd62b1a6bc4bbfac5594934214f6b3fac29b4f94147f58fff8e2d4395616ab0ec58212c14560adb0acd98922fbeb09650fff87e3c3e1609450b8195004716a1cab055585aac13561d8b0bc58212c3c960a2b056d82bac2b3617eb2f3499bd63aaa1f34a37ad2bd416c6097f0a7f993a295eb0a5d04199b7142ec61f6304718538c1166))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e030f8885c449105461384b287ffc3fce6be3055687ee4a427541305a85884e3e6a1e553a545f04e10661fff062e8217439da31b0aa09c259414ba14cb0e6582b2cce821d8b0bc58212c3caa0b9b0f9585aac3bd61ddd31f085cd42dfa1659062c8291416d16be38ecb856b4bbc573e3856d87b6c3b16084b0fcd91a32bbc709650b2e9898c14061583044187cf4184e1627041d878ec3d8e14a705d38799c92c61fb9253189e6429ea74e304b287ffc2ea269a30b6599d04148a0a4b042a8245c3b360b130ad898a8c18b974e38419830cc3ffe1ead0e5685d4429960acb0b658762c10960a4b0ee585eac2cd60a9b0b558766c3ce27363043985bcc1366171d1f605cd8e12ca083306398784c13660bd30f498554c3a2e08450f5287964510a0b05047c855e292c709970ac68b3b42ea214cb0ec5876acb4c616231e878728c47ca1e130aa982f4ab4c709630fe18305a94c70adb0ec58532c16a16263a15189e242b1a096504cb87ee42ea214cb0e658762c2f161dab05cd82b6c14360965052e820cc3ffe2f851e7c8a144174e083b05039d68c2cc616c312b6831d410ea16170b768295413661ddd0ad28788c2a7175a38b11830343946080d2f2688f92b347279935515a68e12ca0a5d0fdc85d4429960acb33a08762c10960a5505cd85aac3bd61ddd31f09a3342e696aa3841987ffc18ba364b042e58a8e11da15cca151d708c12a272230ecc9328e18021ff1061996c8c3ada0b6d0bb68be143ac615633891820ec3d8e0ba711d08289c14760bc7351182d0413620bc10b6656c8e3fe20c33384085f14104a0c250ac489ae45f0a1d630ab189114105e1fc334918cd14508a2944b491c3004138228aab891c59743b8e0c27142885e9c147609c723118597410fa0c7d1ee25188e3e7a1dfd05fe8c6e2d44708f1061a82cb2e44762231ed68533ac4473dad3e115088e2cb61f02be11c553ce1015c238fed874ec10760b3b0a5382e9c124e3878bc11c200414ba63e11ca68796472be1658b011c2634f28940238ff8830cc3ada176d047782c4cb98957c398b08558acf8722b9040251f0e16261fd3115c82812d78722ed165252f0e3b365e68b9e1dfb0c3ffd53c3859d8261ac7871f9b046d9270afb8717bb043d829ec10761e3b059d8529c2c4e15671ba55670e2c76268d19b45270eb7c215d2b8e1c58ec4d1a2d4ab0e1c300463421ff0bf61c5a34f4895ec38ed08b6dadd8708330fff8562c3f161d8b042585dac29361e9b0bad87b6c2ba67cc304e950b0ea9861564be61c278c17c609b3274e827cc2f3954c38b3c873dac98715650e519bd0c12c614a70e53820ec14760a070ffd85ae42fca17d8b7a1c5594142a3c011c1a85ae2ce8742490fff51d0e2d6209c8bda1c5fc43f92171cb5a1c228c7f594b438fac82fe42d095343b720830cac6870c473a2e854ec110616a73f205350e3b821ee8baa1c5eec3f76087b041d828ec3c7614a70a738589c5bb20962b0a1cbbc412c541438ef19710afc87156505e196372dc87156505928244c1809564384dd876ec10761e3b06138299c154e47831ba55490eecfa717d23c1995f46e955c438bf19b10e136609930eee5d10e14ba15030b018777288871cf111205e10e2e8e537d0fa35a10e18020b110ff6827243f8230d4a021c7fc41866090b0594879929f071d3b19b482cec124e47838b2e82a0c9cf95b83860087fc42aca165d06198529c394e16a7041d828ec2a761fdb0bdd827ec118e0c27053387fec188e0b410b2487364780266830b918228c3e7a0873047488d92cd070c010ab2830ccf90609150bf287c9410e66a5d0e4e8f83af9071ff10ab2859742fb208e90f9e828d42e1a0b290f148756439294883860087fc42aca1ca32d818529c10761fdb0bdd8281c16821649062882c644e195b038f3182a0c5f554b038ab29b80c142a15151e00975f414ce16670f338559c3946083b051d878ec1676251b0bfd8581c2c760a7b061c923f47b3215b8b701d080cb2fa417d04b18758c107616270e5182e0c2ff61e3b1e87877ec944142038600855942cba0c330a538729c10760a3b0fed85eec13f60a0704638309c14ce08e70f3d87fec2c8e1f4705b393df4a9fa66fd0e519a7f418721f6904748f66416821f3d13ed856e415061fe505328aa3c10e608f505798ea3c399a1cd4b4fec7fc42aca0c330bf285c943e4a164904399a974393a150b0a9685c32cdfb0c010b2e830cc39b24add16fc87f6410e61f6904748228c393a0b410f9e828d42e1954fd8600923f439b24add0fec831445c2948fd860087fc42aca0a510b2882d042c921f69346e53df618021565060a8245410720c390e6c87da47b321ca3140d54df610760a3b0e53965f2fafb1503335e575f678027a7d04b3873642a760bfab2bec799c3c76163b11a5565f6184e0a671e00905f2e2fb14a7041d87f6c4695417d8b2e8258c3ac61efd273ec2e0c3e79767d849382cec3a76234aa33ecc7ec184d7a7d8ab285454462d6a7d860087fc42cba0c330b28829442c920b410f88830e42dd208210f9e85dd481b21e0d1b2c821ca90fb0a0704dc5c1f618021ff10ab2830cc2e4a1f250b24821ccd4ba1c9d272e82a8453997bbd8ff8855942cba0c330b9287c942c920873352e87274fa7a1d710a8585c343ffa0998a2dec5594a6ba0c32acdec7fc42aca0c330632829942c9217bb053d820ec167614a70ab38ea5412c566bd852e820cc2ba609d30bf18778c3b261793250058af610020a5d04d48779c2dae1ff7050785c3c151e0b8f2c5e5e2f615fa1ddcac5ecf6c414561e2b04958762c10960a4b0e55827ac3f161f9b31f0879642cb27b5d0eee9e674559d6b3d8ab28d13c140a15250f7458cf63b821e04a19ed74f42fe17d3d85b896972ba7b0a2b0595830a42d11753d8ff8855942cba745d2eee87fc42aca165d06199f904c60214a70e5382a9c10760a3b0f1d8309c16ce1fa70f9e8744c3ba61653043982c94acba423d9adb87252f87b15650b2e82f0c2b863d0f301e915743e7a) (ReplayFast.packedGroup 6 0x4bab8aa9853c4e3560ba70fd38319c10761e3b059d85eec120e0a87042382eec4e420985131a82de2e357165d05e985f4c2a2608830f9e8289c147614fb0b438c2ac3b0946ab8ab285974394a0c153f958207c3f4a15530a78912ac8f960bd30be98799c2a26088319d5512ae3fe20ba70633820ec167617bb05dd859242d620bf0bf95c2fa42cb260b30e5585aac13561d8b04258792c3b9615ab0ed5859ac16b60acb0bf58200414ba08d10fa887a442b021e710a6087c1411b21d350fc9823f4d601512b8b2e9b54c93e60a030ac18220c3e7a0c2705138589c3c4e0927041d828ec3c76153b059d826ec2cf6177b0bfd85c1c2f0e14a70f5382e9c3ace1d7b0a7d8581c170e14c705e38539c10f61dfb05a38799c160e16c70e9d9d32cca1547cb8ab2830cc10ca155304398784c17a553cb8bf882594154a0be924e59792c395616250ec5828ac7f9e2bf8bce5c25943d4a16a527655272e14ba7e810b2c8e5348397164b060c8792c18b61ddca765c5fc43ffe1cab0b558762c10960a2b054d82b2c2b3616890fa88234416926a530fce826442e3974cb8ff885594186627211ad69622c39b2684b051285f944c6a0b7937a59152c41496f4b84b29192cd6964b4b057b9e104b4160aa50afb5ad2eb416458aa5a5dd52c16f20c2f05e78773c12ca5e4b05529682c2f9d754b8ff8855941866454b8f9285c94b29708730b248294c293a177105e982fc4119a172caf25c2004518a6a010f2c859642cd25d40a325c25942aca1d4f0fbb8293c4c6a0b790b279682c3c9e1f85055297e2cd786174f062787f0c3e4a158d12655a12e2aca1c950e5294a2cf91620a527c58313abf1709651e6287ffa9f1714f70617830043fe2798b0b2485ac417e259f30f90853c417da0b410ba08773cdb1717cf0b179af0c7af20be91da25162e95160964bcc5c30043fe215650619859942ee20b290a94821cc17e21e132cb9826c4156a0b410a50885442f461ea3058652a2e108a0a450f3754a2e162615b121ae82f4af9170c01349182d0413d21f210bec82fc43f8616b114a25622e3fe2156506199dc2c392a0a650632821cc2c9217ed2785c5ac4b3e5770b8600855942fca20d505a08570417e21ff10ab2830ccfce617710a78853642c92099904529542eb4020872b285c25942aca1f4f052689c843f726a0b051285f949ee60b790bb782914ac164a730f175582e12ca15af2d0595e743fdd5a0b8a789a172d4170c010ab2830cc392a6ff3380582d042b821dc105f885dc429e21e650bbc856cc14a61ff90b4982f4ae0170c01047885284165a1f2d0aa99010adfe71ff10ab2830cc14ca0c650bd2821cc2c92177924b9830043fe21e2f1475997cc17e259f30f9085b2448560b40b2f9c7fc439621cc917d2567ce18023ad504e4527ce2aca0c332fb98309c144e16270f139d90410760a3b0f1d854ec2f0e14a70f5382e9c170e0bc7043d8799c2d8e1fd30be98f3e4149a27211172993ce14a6155317f285a4c11e617730e4a8598c39461e650bb88dcc2bee773531edc921ca9ee71ff10ab2830cc2fca1d250592951cc2c9208730bb88f2c2a6e71ff10ab2830cc392a597304398782c2cca16630b24855d43aea4742acb9c77b43c264c00a4b9c2ac4dc8571738ff8855942cca08651e5a5f9ce3fe215650619929cc2fca0a650632821cc2c921e130be18bb6294e71ff10ab2830cc392a17250f928592459ea0872a639cc054176215ccaa39c7fc42aca0c330e4a87494164a212aa439c53d4c4a6272124cc8d6b4e6662851108482e9c2f4e083b051d855ec13f60a670ffd92b4c39b272b310528df4429ee162f2159966ca9b6715650589898d42b6267f50bf28cf92b3671f510a6582b2c3b16084b0ac5856ac3b560b9b0b558313c3b9e6ab3046c82f3c410267f50be75aace12ca0a453c115cace1802722119b29b2ca85670a9124998773cd9670c010ff885594e4420b410f9082fc42d6215b10b248cd142fca4442b059c562c2c961d8b0f25872ac18b663e10b2c55cce3fd6081b0ec58212c39561f8b2599c7e6cf04573338baf87d3c121e1e3f04b2859743f7245330eb18558c2e46208ca299d20ccec664ad30ad7924ced78614cb0e658762c2f160a2b0ff58286c396a6e52bb19c30042cba0a670b338799c10760a3b0f1d82e9c178e0ac70fe985f4c149a1e530f9e821f42cc61ca31b98856bc3e425b811ebc520ce12ca165d0fa889b6429961ccb05658762c2f16084b0ac5876ac3fd60b9b056d8286c2d561cb534e98299c10760ba70fe985f4c3ca615530f9e87fbc3a2608453c1185dbad3a7313105d385e9c3f4e0c67041d828ec3c760b3b04fd879ec3ff6084705dd9934ce5a615af2569c728c8b9172d3ba6985b0c2cc6162304068303475025e4d0ff75d34e18ea28b93aa95934e10020c010bf887fc42aca0c110b08878443c5e15810b44830842b920b410b24872c43b82172505f8830e4d24621cd0e6c5cd4e3fb6163b041d878ec174e1e6718985b54e148629711ed65d54e10020a5d041987ffc10ea0c750b2a829542dda15810eee826cc2c321e230e9c5b94e2fe21fff1ebc856442caa16110b4487bb43f696a53840085fc42b160a2b21205894e2b1a7e413e29dd90493315c53840085fc43ffe0c81054085b843dc209e10af08778419120a97052b858043a02090923098766414865b930a5682ab43b2e7b9393c48f6b2b727589334c98265c182e53938fe198e4e18021ff10ac694f74fc824e133701933443e2217110b2488164b7056993841987ffc16a214cb0b658762c14961dab056d8766c4f32242f062e821743b2e16ed04d982fcc3be615390ad68c5842c2e27891e7c8728c50a2166305d3820ec140e256cac49c25942bca509328895c24e171a5242a849c25942cba08330fff82d442f7214cb056585b2c182e16170ec58212c149616eb056d8766c18ba085d2cd1890bc2dda1d9704d98728c3c3a15ad1e7c8b5143e7a1d7d0bea8ac62a227096504cb85ee4182e16170fe19384e2b1a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e4785cd87e6c3b16084b0f4d87b6cf8255a478fc588804fd894a4784009b11c3e6a0b9b04aa8762cc4621580b623c200414ba1f350b9a825543caa158105ea87772d08f1d1d1dac5211e9a860c00b823c597414fa1dd905115011e3f221648bfc3c2594181e09df05a787ee4f289578785d387e9c8f0f083b0f1d8299c154e5342a5c3c30cc3b8e0a671572821ca870f0a67047382d9c108e7e72a6c3c5fc411125c52aac3c5df43bb965878e559a61c2d5579878ab28bf3c543569878ec58212c14560adb0acd979a2830f34ab0eee5fa1e2b161f8b0ec58212c3d361e2b0f6d979a28d0f08df32435ea1e14ae17f104b287ffc19120b570a6b8265c3e16264aae43c5594114a2ed8a643c78ec3a0d7487852885944c385648784db8743c2f7e1e7f05bf907247f96093ea843c77b4178630d4a043c5fc4161217b71145872da9e0f3de70ff88559418663dad0f3085d843fb60c3b0b1d824ec3a76083b051d878ec2a760b3b0a5d859ec39f617870a5385a1c10f60b07049389c84d40e17e5043287e9410e616490bf685ac413925a07194283242b40f17c3265d5a81e2aca1c952e0387fc42aca1d2512c092d0ab80f0b790a7885a12980f1d070f438f852a80f0a6d3dc95901e299616cb0ec58292c14560adb25e15c01e10964222a803c200414ba1e95046f8f862bff75ac50fff5bfee3ffe14cb0b658762c14960a2b056d8766cb5896bfb8648876c4139173fb8fff82ab42d5a20973c7d923ecdbf77b9304b28f6b43cc217610fed830ec2c76093b0e9d85ee410760a3b0f1d854ec167614af0b37826ec2e0e1787052387b1c3e4e14a70f538539c10f61e6705838249ce38627210ac69d3eea8f66e7b0e518dab4997578fba25d85ad4e1f648fba81d82efae1f77b930fc7828fc90f628270ab287a847b5a1e610bb087f6c1876163b049d820ec14761e3b0a9d826ec2e0e17870f938529c29ce087b0f3382c1c4e42547b04f7852bcdcf61c95265d929ec7302299d35e1859badcf71565061985f942e4a1f2530e1821cc113a08a3285d529ee12ca15650e529a8ec3f0a1d1f0a7887e9417e216b130e1551ee2aca165d0ad8898d417e217e530dd521ee2aca165d0512853847b5a1e610bb087f6c1876163b049d874ec10760a3b0f1d854ec167609bb0b8385e1c3e4e14a7055d8531c10f60b470f3382c1c124e2721055a872548d7615b105f8986ee29e217790ffc830142ed214e90f8987cf414462d86a35dc5594186614af265d8e604533a17c3138a821cc106a090b0b328d11299771663172385c8c420164bbb45d8f6b289773dad281d852fcd177158d2668522ee2f4215a10ac0542ee6cb22714b05dd37e42ac940bb84688f9642c223074b79dc2974b7c229b531e18274c2cb215bd3c5e56cee3b16084b05159ccee2b366742a99dc29743cb216593f40879a483956d3b8419830cc3ffe1cab0b558762c10960adb18318566c13661f9d0b79823b4614a0872af1dc56b42fda313105798d6542f4d663b8ad690a8a8c773cf914285e8ee2aa61d84ad1dc728c2d716a3ba88d825929477156505d387e9c10761e3b0bdd8211c6eb96c3b8ab2830544e4224dd1edc590ee13760bbb041d82cec184e0a6706338c4c2a0773dad0fed858ec3a76083b0f1d82cec294e3a8cabedc30043b8209c1061c5ef6e2ff61ffb041d828ec14ce17a7189858f6e10020be90f48894d2bbb70c010ae08770417e21ff90a7885de28bb71e910ac89a94ab3b71565126e937ac50a23db90fd389c8454a97edb860087fc42aca1fff055687ab4395a71eb05f085f843fc20be70b4b8215c3b0208410ec482e5cf0364f9b0ecc9756c9bd60c2705138789c10760a3b0a9d85cec1376177b0bfd85c1c2f0e0ba70a7d8581c2d0e0b0729ad9896c3d520ae0a5adc554c29e20984a9adc55942fca0c15294588a12bab715651e7c8a14442120ba70bd387e9c10ce083b051d878ec2a7608fb05038241c150e1f7b0ffd8211c11760ae10f549896c2fca22850ad889ae417e208850bbc5896e12ca15650e4a82894c8b60b1704229216c7909645b8aa9853c4130a0bf10bfc82de290b7096505529417417d26a0113cc85964bcba1edaa7cdc25941066081705218f3e450a24999108482e9c2f4e0867041d828ec2a7608fb05038241c150e1d8705938299c11ce1ffb0f838229c3df6741b0f0b9e46c89360b170bbc9bc6c154a6c9b0a8b9f26c29965f8b0ec58789415b60a1704d985bccebd57c9bb5e193fd42b2d6c9b8619856c4dc860873324dc294cd685449b8ab28554c29e209853e6282de412b20b130ad887814122a0bf0b78dc25942aca165d061982c5c2ef21f850a8b856c44d7247c337218245412b214e9043982fc43e7a0a5305918d9643c5a0c02bc8dc55942fca1565270d821948835511b8a6585b2c3b160a4b056d853ac6c094e1b8b2e830cc3cca15b30f058598c2ac65c1b05ee9f06c17b20959041a8e702f837158d05115706e2cba1f3d0acc8f072e8371565162782994883775eb050b5e06e12ca156533f58205c14863cf9142882e9c107617b905038285c3c2e37153af559fae12ca156505dc8785c142e2a9526f58a144174e75eb041d829942946487ca6f5c8ea42cb975eb861982e9c2f4e083b051d8299c3ff62df904395c7ae2fe209650419944ac12da156d0e878237c3a1209330b99872fc95d608cf0fdc9cbaa95d70a433dc95cbae12ca15650ecc9c3ace2d60a45042287dbc103e0b130aa9853c497560bd3060a87e94895570eb8b2e955ac2b0608830f9e8309c144e16270493820ec14761e3b059d826ec2cf617870eb3853ec2c0e14e7043d877ec3cce1d3b13909622aaad73cf9142892664174e083b05339894c95a5716b8400825943ffe1daf33d58280c160663e11e7c8a14417360c5b10848f6e4174e17a70fd38762c3c962721041d828ec3c7614cb043587a6c2ab6164b048387c1c108e08d10fa887e7410264db30f48873943ede15810b3487d043bf167ab84b291aac9756081f35d5c2a94fe55) (ReplayFast.packedGroup 6 0x4df71217831542b3670070f9a537dea80e090ebafbc583ca1ee08d106089559c29ed59f78400825942aca0a5d0fff8234c3e16302f1cee97d5c92ee15a905d48563c1202170105ae85374398a69770b5a943dc11a20c1127eb855943f8648f70f7b85da42a4a7977061c919f48f0548f784b285914c6ed50f78fff8532c399616cb37fd9fa243b16178b052585bac15d61d9b0bea8317410ba1535112d87552c6ef17f104688f36c1336178b05a5831ac2a22383b0ea485be2f2ef15650bb48b59ad2ef264b0b07525dea4ee61773e3b87cbac2ef1fff3a219c35c785e1f35311882b2c2d961d8b04258292c16b608db0ecd95edc10b95277852e87d743cba5bd6be3bc297410661fff234094edc14063c2f0f9a8532c159616cb0ec58212c14960b5b046d8766c10ba57b70bb187d8c2da557b784b28297410661ddd35a3826f42da668d70ae954ede100217f1052e820ccc86e17630fb18238c29c6155d0b19874cce16e1f51046895adc2c223e590ac09fade3c4216910a9a85a24642a7dccab5bc7cfc3f866ab70f489384c18dd6ab78400825942b0214c1050887d04118278b7146b859142bf21ed3063585e2c3eb578b785a69c1d41636321536735c2de100209650ab287ffc29961ccb056585b2c3b16178b04258292c145615ab0ed58586c12b609cb0f958236c3b3608d91b2d8317416ca1545062285914123e15690b7785494ac6e15812f1b8979c15da6ce6af1bc7ffc738a1eed121787cc2ac6f17f10bff87ffc18424c370f76890bc2d1215bf0b48965949e0e09230e8c98bb2986f1f3f0fe18c13c408d643784b2829746a7a74430eee8f0bc3e6a4a4704de82b2c51ae084b0b228f6da9faf0a5d20eb87d7429ba1e5d0a5796f5e12ca0a5d041987ffc2c063c2f0b9a9291c39960acb0b65873f42f16084b05258756c11b61d9b0b698274c18ba167310295075e10020965052e820cc3ffe1f2f0a579235c2e021ddd3a218f0bc3e6a623135a382b2c2d9609bd0ec58212c14960b5b046d8766c2da615d3042e9a35e13e63958a46bc53dce1af0801052e856043bba74433e5457d5e17361f9b0ec58212c3d361e2b33a151d5e2aca0a5d041985ffc39ba16dd0ea182d0c2e861f4304618795c10ee0a8f05cf8277c10fe1f7f0a7f825742eba1e3305999809cc0ce1d990e6290c5c412e080130cb9f15c29961d8b0ac585604ea0a1d3f292bd095cc4af282723c15095e2b1a5066be2bc5fc412ca1fff0fa88234418227f9704049d614142223a50e9f8f36c3a5e1f0b0fe19079aff2f17f132cb85a243f92080104b285ffc3ffe1d2f26b3856042b1629dd0ec587c2c3a9609eb0f4d8296c3e06151113b182e72cb2f08010f158212c3f1615813a82874fcaace1d2eb0cbc200412ca1fff061082804ad2e1f0b36f355a5e605e39dd0e9787ffcb92e0a2b0ec58532c3d361f5104689bd9c18b95c97a78b874fc3f8644970fa887a44bbcd44978fff8532c399616cb0ec585e2c14960a9b05758766c18ba5be7042e53c5e2fe215653ac285a242b923dad0bb087f6cc386083b0b5485c94e8014317840085fc412ca15650fff87294142a1d2f30b39d39c29961ccb056585b2c3b16178b04258292c145614ab0ed5859ac1536156b0575877ac11b614eb0ecd9579c2b026de70f858317410ba5be70f768853c2d1217af05e4829942f4a0a1f0e5183114620e0be5049299f9c140617350ae98748429f21504b3f3c30cc2cc617c311f356f9e2fe21fff0e9f87f0cfbce0809057695952fbcf214f2ef3d384c2f5d6de7857f8290cebcf1fad281d5579e100209650fff82804ea0a1d3f0fe194b9cbdce1f0b20f3c2bfc14866392af73c5fc412ca1fff062e9b39c2e920aed05f285afc188a0aff05219501aa5cf1565050f824642f4a1e390bd75b39e2fe259350b445d39e12ca1fff0fa8823441822476705158762c13d61e9b22b387c2c18ba4d6737b3c20042b023cdb0f10876d42a694767840085fc49ace15810f4885a442f5e16890e5187924eb0a2a2f2cde5359eea0a1d3f2ab3c56343f864b02a2b3c20042ffe09eb052d87c0c3e6a62311df55859e12ca17ff0fff8562c17161f8b06258a7743b16178b04258292c3e1614cb04f58306c3d360a5b0f758226c3c561d1b057f87d4411a21f03052185cd4c462702938e18f6b2a0cf59c31ed65819e3fe209650ab28733c3f7242ed05019c09c9bd61583044187a2c2d8a0c2705138589c10760a3b0f1d85fec3af6087b0efd8799c4e4242a718178f0bc29960acb0ec58212ce54e084505228287c29de6aa7126e87e942f4a16490bd787924429d6aa78ab2854943a5d72a7840092d249db21580a153c25942aca1f650f7292d24d3d265270bf2874bc2fe21ff10ab2830cc2e4a1f250b24821cc2b9216893ac2874fc3f865b270bd78528c2b1a2d4ead93c2004b06215810ac582e2c3b16178b0a6582eac3ea26ae905489f4f4143d65278400893743a5e66270bd787364b06215810ac58762c29961cab04688796418220a6905ec5989e100217f10ff88559418ca28eb0b24879242d1278270ac08562c3b1614cb0e55823443cb20c1132ae5e09e9db21691042582b2c3ea1702784b2922143ffd60278ab285ffc3b7208953be3937643efd77c78ab285ffca78e09a90ffb8283c131e1e793ca2823daa78f15653e63879e42cf265c7041987acc3a1e08df2fa35971ecfc271c73ce3c200414ba16950f4a9a832e38f09653fc39db1c3eca1ce50f729e104ab8a0c4ebb63c200414ba42c70ad4876a43eee420d05019cb1e18b252c78e5596cec2d5542c7bca28313af98f15650bff87a3c3f3e1ddf3ca285b3c14f2172ebc63dd71412c958c7852e959a418aa275d0a9a852f4ab0d40c7851582b6c95515f47bca28233ade8f1cfb0f7d9dd1e1076153b05338219cf68f0c330ad68d882d68f0801052e9e51caa8e1f350b9a8212c2baa1dd50fc587e6c865155478f158566c3db65ffabca3c27ac3bd61d8b0425828ac15b6159b2ffd5051e3ffe0c5d042e85474d08d))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e70ffd87d1c3ea263db16ec852bc965e166ea91fc25943ffe1cab055585aacf3961d8b0bc58212cd4021c9b0acd858943c4a15ed183187e72a07f1ff12c2f94d7c295e1fc33f6f89c848dbe16b104d8859242ee27ddf041d87f6c2af608c70ee38569cf4bd7ddf8600855942e7614a704b182b84394617210450859bca7961d1f0fd29301c88861e3b05bd5fb7e2aca17bb053d952bc10760b3b0f9296b728dbf1ff10ab29d37c1076173b04dd85fec17e208f10bb882b842c9217252bed5d37e2aca1fdb05339837c17e21dbb0f1d82a9c49961f253b575837e18021ff10ab2823c42ee214f105a0859243a3e08d505f685c94a79676af1bea859baa6bf1ff13ee19670cfc8227210a538729c154e083b051d878ec2af608c70ee38569c3cf61dbb3d2f82fc42ee214f10b248747cb75e49cb05129e72cd4017a5f860087fc42aca16b104d8857c42c920b41044e85c84186a44430b868c944115a1fa50b9187d4ab0bf0801060085fc43fe20a0331f09f70cb3867e4105cd87e6c18b627210a5382a9c3b16084b0f25820ec3c7614cb0f158592c14ce1dbb046883044295e1fc330cf82fc42d6209b10b2482d042b920c2121205867e180208f10bb8853c4168227410ee08cf6aad3f15652c4f827bc140608c50ad896bbcfc8214a70e53820ec147614af04fd8309c3ff61fc30a928a43cd1dd789fb01187ffab13f0c010ab28597418661fff0a5687ab4155a1cad3a8f8738c15c616e30fee876fc17fe1eef0f459dc042b620bd30bd3828ec3ef61f07359e877041409751f8fff82634180215650b2e9bfbc3d1677012a0f876543f2a14b70faf875bc2b620b1304e687b1c138e15c7041d828ec167617bb04838771c14ce08e70fc385e9c190e272127b994a2aa83f0c0138f58254417020c410f5b82adc2b1a4ed126f58309cffdf083b0b9d82b82dfdf15650b1f852fc13de177705df85634118a15b12d779e7bc395616ab0ec58212c159614af34778728c2cde08d122ed87d42f3df15650b2c9ebbc2cde0be90a578747c3f8615253477853c41146172318ae8fbaced5e2fb6bd77c728cb1dd5aef8600855942a2a14951e008299c3cce315d041d878ec11e209bb0b83858ec3a0e5ddb05a0563be295e68ef8ab287f0c2a4a09632f6e82a9c609e27210f1d823c43b760bf0abb7c200412ca0a5d0fff87d9439ca279935008a31415b61edb04ed8762c10960a4b0b95827ac3f36782331f0879642cb24f5d0ace979bc2d8209692da2874d2bcdf0801052e8560416d21d210ede874d28cdf08010bf882594395616ab3ce58762c10966a010ac5828ac159616250b44823443ea2446f8b48858442b01586f9f2c8234490df16111bfa5c1bec28617baa837c2d4c92ba6b43041d8539c39ce1787051d878ec2a0e1e871efc5eebe152209b8add7c2fb49e156baf8b2e85944113a15b90b949110c2bfa0af104cc5b6be10e60b5310e55d6be2aca165d06198728c14ca59bd043987c4481b26843154782bcc1872097d0e6a87c4c13d176af8b2e8258c49961ca30f7e877b441561fbd0b8982bcc3ace1f67041d854ec13f60c070e6c8ad12a95f165d0bdd831ecfb86083b0a9d85fec294e0bfb04b18728c3dfa1cd9105587ef45689772f8ff885594392a17250b2485944e0fa15b8a597c200418021ff10e519a9f42b721de90fcc829a42cd20c390f8885c442c920b410ae48308415421581352e831cc50497e2f8b2885922bc5f0a0339e75b8be2b1a0b5ea717c583c2f1a1f8d2217598be39f616fb0f7d820ec3c76153b06138299c154e086712908b1342cc56c2f84f5877ac3b16084b0acd95b3a885f0801052e826a42b521da930138e774a58e1f99109a8825cfc1d6fcf85cd87e6c3b16084b0f4d878ac3db64aa8ade7c89c4b48e4e4736235cf3e14ba1fff2b349fa1ce6d20c5d042e8c96c3b1609eb26b45973e73ba520ea2e7c89c4b18e6c46ace7c297418aa15350b6a87b545a761ddd0e5e91d52bd9f5f571cee8a774de1d76cf8bef96b3aad9f1fff05469031a8d9f2b953d67c26b461b15acf8fff82634f38d4acf9b0d9e61ae59f0a5d04198562c3f16164b0ec58212c3c96175b0f6d8316cb7c215d304e982f8c2bc66c42b867c2d543faa7b4f045a5033e2cf214aebfa7c5cecae9e08bab7a7c5c5c9a62094ebba7c59e42a5d574f841d854ec184e22c4bda7c791c128e1547041d828ec3c760c27161c50d3eb38620d8bea7d253c12c95d4f8f159cceada9f1fc31a1a5353e12ca0945379d5553e3ba6210705d35153e2aca1cc50fac5653e39f647870b7d5253e3d9e1dff04a28d96ac29f544f3b27855dcde1e79452c2785ddaec9f0a5d04199d13cb89e17630fb18238c29c6155d0fae858cc3a6640f50f675713ef28a6f0f2c278573ae89f1d9936c75513e3eae6f0f3ca28735cb09f240535e25a13e2eb65b3b046d5c13e135a3ba4a827c5594e71e4f8f2cde856e4e0fa1c94a7c7c7fc42aca1e890f2485c9467b6151119f585d0413d1738f8ab2830cc2a4a60bb1c3b9d974b3796d8fb8879743c8d021ff10ab2830ccd91e7d0f0eb687db4161e157f37879483c2efe153f0f4585634b91e6b0f046883044d51e1fc30a975aa3e3ac63aa50fba5ca3e3fb6639d041d85c8c294e1562ae47d98ec157d6c8f8ff885594186617c5061285fdc2cbe520f0e4f85634de1e155f0f4593c3cd61e663b0b4f5bc3ea4ee6176a787c23441822082f0fe18b83a8e1f1ca304dc8f6342ac56b0f8fff8532c2d961d8b05258766c5eb57d0f904b9b43aba1f17df3ce35b43e14ba0833308785d8c11c659f70eff9243c8eaa6a0ea487d501c2b7d710f852e82b748ead610fa7079783cfc1f59f72ffb5783e3b1a4f83194c5383e39c2520f2cfb9e83cebce14bebd07c56349f063dacb507c77fc3e7e53930f975483e100217f116c69d03cc80e1f511f2c9fadae81f0801052e856042c2216550468854d43e6a14cb37fd85df43b1616eb0bea57fde10021565052e85ffc2b1e09010b8082d7429ba1f8f05628290cebee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f11047a7dc863d0ab7219e7685f4bae430a3b05e365c863f863a6516a769c862aca17450be99c6043fa5bb218ff8830cc2ff614a705ec8558c3a2214a31b5a6cc8618660a0705339542bc643150b17038558b864315650589853143fa5bd2186198281c14ce32e50adc6b4863ffe1e8d3f436348614ba08330ac982e4c136609e30eee6948614ba41430419614862cba0983042187cf3b24308330fff8317453e2085ce490c760c10c609a305d18320c5a9d912184b28253c3f724d30e090c300414ce083b0b8387814180a1dc105a087c8411421fff054e8299c2cce1e67041d828ec3c761ec70b7385a1c178e1d075910b88842ef27a3b04c56c88618661d7305b985733c4430c33040587fcc115982218ab287ffc3e520c150f5485aa44e4224dd0bdd87eec10f60c7b053d820ec14761e3b0a9d82cec2976177b0bfd85c1c2e4e14a70eb38581c29ce163b05fd8559c3d4220d91ed682634100217f104b287ffd478216810f4082c242e121f090bdb879dc3c020c0905bb8575c3e1609450b5687ee42e06526d246690b342fd65c1d0f25826ac2cb1a3c1860082594186617ff0fffbc7042bca23350fdc882942f721fe704a78733c3d9e0acf0b678573c149e16ad44e09f90c3f8608732bed8528c471989c199698d1dbe38317ff0fffbbb05e6829cc1516087bfc3d1e1f9f0fbf857fc2d5a789ef760c20042fe209650fff8320415021ee104f08322414ae0b570b008282429ae1fe70ea887c2c128a16ad0b818732cd34667410bc5923344fada2c18b2ea7504147a0bdd79a0bb30539830b1f54a07b30614ba08330fffa93042dba0ab30b5982bfc2d5a7026d260c5fc412ca08330fffa4304138a15c505fb8317c9a62095f050185ab4128a64d0c860c30cd8e821dff05bf87e3cf13e5f7f0b5a8c76418021f130f0287704908e0b41044885f0c4d56218f1f3271d0612ca1fff0f8585ab4128a30f70b5a9d1b48d0e684f3ea77cd0612ca1fff04678253c399e1ecf0ae78753c3eee1f0b0b5697b3b3a83165d42a087cf411261e05057487ef4de9e0c4f0fff90bb42d5a14aec2a0c5974186614c30e6185f742a861662d4a0c7ffc11be16df051f85ab4ba1dd1418ab2a210417e208f10bb8853c56c821c950bc387e1c10760a3b0fed8241c3e0edd80db20c30042aca0c330e52a09041076173b0bfd85c1c15c25ddb0ee08741c3c0a1e3b0f89877ec3cce0873053287364d24614aec120c30043fe21565061987f6c2f7609fb04838299c168216496ec085d04110e1e3b04bd8201cb3e617ed0439829942cde1cd934919b62b10831ff10ab2830cc137615bb0edd820ec14761e3b0fed85eec120e1dc706138299c39761e7b0f838271c16ce08470e4ab760567020c0538b985de410e61fa50b249721c2fda17c326399afeb6703165d061987c4c112608730f9e8282c12160835045677606180208f10a7882d042ef21ff90e74852bb6b03165d06198530c39860ac30bee85bfc3d7ed7012a7faf2042b620b134540afa04137615bb05dd820ec14760b3b048387c1c18cea400df40c300417e208f15b40820ec2e761707319e82b836d030c010fed8241c16820bc12eed87c1c190e0a3b059d85e9c2b8e0bd30b168273315031565060a89c84947617bb043d820ec3c7617070e83a9003790309650e7782914aede0b2f7780828ec2b76168705c387e1c178e17a75c408587c8cde49cadc40c559429e2155305e9a4204182a272125ad821ec990e0b78c840c5594392a0bf10fd285e942d6209b104669c02cc385ef01860087dec3ff608390bec85f0413d1d70184b285594144a09150bf2907fc39de0a452bb7a74042c3e14f10aa9a8c041376083b048382a1c16f24b5ad180c2fc42d62495d041d85cec174e8a00ce80d216c8cde1faf299d8280cc7c2166305cd8529c3b16083b0a658281cf75e1f50dc80c25942aca165d061997dfc29861cc305618255c18ee17dd051e85bfc3d7e0b3f0f4585b14dffe083b0b9d826ec2cf6177b0bfd85c1c294e0ba70b318280dd80209150bf2a28042c3e08452bb796efcfdfe1ceec500c300429e2155305f882f4c136208cd05708528411421f2d0ec294f0c2f8dec01ec00821ec3c761d07520082cbc10722b450b88827a3480315b1058982f4c180a15530bbc7600618021ff11390b800411e217710af882b842c9209c113ca7800617e215b13e3f873bc8b16576f3e7f5bffe3fb617bb047d8281c120e0a87139097bfc2b620b1320ff997fc180a17790a788554c17e20bd305dd82cec18cd65ff8ff887c1c110e0a3b0f1d856ec12f60bf12dd78dc8283ff15653f7fc5494165d5eff84b28559439de0b79052295dbcf9fe0a250bf292d6c2c3e505d0fd78e3b4133216b8be7fd53fcb77e0b2f0b0f853c4acfd54ff850198f842cc60b9b0e538762c147614cb0ffd8234418220839059757dfe180215653dbf8790439ae1e8b23bfc5b14fdb57b7f860085594f2fe1e8b0b62944ac17020c410f5b82b84daff173b32bf9fd3aeaff09bb321d995fe10760c2726f55e5fe297e177736df82efa92ff0c3305338f59492b9617f861982fc462ba09bb0439820ec16a6495cab3fc7fc42aca7c7f05f8856ec3b760a3b0f1d879ec108e2cd7211e5f1fe18021ff10ab285ac4136216490fd2872542f0e083b0fed8c45411420b40a83fc200417361f9b062d8762c10961e4b0a65878ac2c961f513974892d2b77f523f24e55aefe2f76087b053d820ec3c760b3b0a538589c685d6dbf84b2855942b1a5cbf315f85e14108a0a450e8f827bc29e215b118ae91afc17e20c15048a89c84bdba7dc30f519d50a8d7f0c3304dd856ec10760a3b05b39f90cdb5d62bfabb795a7c3ef26b3eae5fc7fc42aca15150b8a8525478020a670b338799c2ace083b051d878ec167609bb0b3d875ec298e0bc70ed3858ec14f67a5f2dd78dc8462b96b3f8ab2940fc162a1fe50b0a82d143a3e523f299d8280cc7c27dc32ce19f90417360c5b0a538729c3b161e4b041d828ec2996164b05038309c14ce) (ReplayFast.packedGroup 6 0x3ab0c7a8c20cc3ffe1f3504f5857ac3bd61d8b0bc58212c15b6171b0acd8553410ba1ced1ba072d4618029d510f9a99d042bd608d10bc5830442e36154d04768c355baa30bc10e6a6754618021fff042a9993418ba085d04768287461aa37a50b866954614ba08330fff87d4429960acb0b6599d043b16084b0525879543b560a9b05cd877ac3b361ddd0b9a82174c98216fd047e8b2e42e39ae5185c89391c3ea20acb33a08212c3caa1deb3a5469946100217f10fffb894419020a810f708278414ae16010ff382ab412ca1fff0fdcada43c4a308330fffa314415661ccf0556b714612ca1fff0fdc8263418c2710ec628c25955f221db90af288cd412ca1fff05568d2a412ca1fb978287614617361f9b0ec58212c3d361e2b33627c14612ca1f774fc891944bc5e20a50ba785ee43f86158d11d58293b3f231fff77c8c26351121af918fffbee443a9e08cf0fbb82ab52f231fff04c6aaf85b1229be125237ee463ffe0aad55c88743c11becd90d5c8c200414ba1fff56c8b36442b521da9063083164395616ab0ec58212c15b6279904c69753b5b230c612d677364618c299a0c6c8c7ffc151a5da8dac8c5595a5221db90b3c879e42fe21fff0556a264563220b090aeb8263418c242ecc4c8c253c18c26f4ed8c8c7ffd83220b570f6782635e521c191840085fc43ffe9691064082a043dc209e1052b858043fceb69184c683184a42596918fffa1a442f7e098d5e4861a463a5e1fff04c6aaf85b1228a915948887c5f1218a918fbbbca4618c26e0cd948e6f84a78dd2918fd6ac24325231cfb0b7d820ec3c760c271fac7f24737c2f090de48c26dc3a1e08df0f3f90724119e1e9b0acd8762c1096158b05cd877ad5621c4918ec58562d37c1f8918400aa24414b9d89184f58e29444e1e891afab9d13b512316950f4a854d31123abe14df07c2479fc2fbe0d848c5fc410661fff4588879b412da156d0bcb8215c136e1db70e878267c11be17bf0f3f82ab48ca20b9d0f4d8566c3b16084b0ac582e6c3bd6ab11281d8233b5623507175f09b11b16234651041987ffd8a221cb305ab87d5c2aee165f0abf82ab4a076d1110f677b4462fe208890f8b9714b1a231fff0a7683154ae5a154d13cc8cac41635c5118bf887ffdc2220ad1058485c2413ce15370adb82ab4a07615d76888cb3b418c24bacf088ddc043ffedbe10eccb7844155ace10ef08c5b843dce1f170fcb940eb9c231ea15908ae8458c22ea11058787a7c29bea210e308c2f9c112e169751086e8463dae1d37045ba8843d423f211281d87b143e3ea210f908c5fdca075b2118f2b821dc173e087f281d688463fe2abe1560887e241092cfe17df093fd4156dac11860087fc42cbaffe1480882f8410220c490ec0b3f85f7c215970ac69f104fc82578717ea8729c3fa6167d051d8591c39a99011e7f0bef84a0761c9f57f08f6b3ffc30c571ed6b3f85f7c2153f57f0c5634e51dcfe1840082594fd126c2f37e7a9d8504c2b1610af2a65844f31fbe184b2b91843ffddbe18f50a2f8337c348bb04007af86bd860800d5f0c7e2c8cd25a46c5f0c7ffc155afde10fcb82c3c3d3e14df043fba184299dfde1852e820cd10c2095142f085b74168617430fa18230c2d660a570f2b821dc173e6066c2f0fa7843d8a1f170bfbba1842a9de9e1840085fc503c20c810b7087b8413c215e10ef0822243dcec060c0f0c259522429ee10fdc90bb33dc31dd7477087ddc5a6a42ecc770c25943ffee861040bab5854ec2946104b2859742e9e158d31a19f904af0e564129ee9d904f882e9a1246e8529c394e36f10fe98593c10760a3b047d827ec140e0a670473879ec3ef616470fa38269c16cea7210f2787e159ec29f610fb2873944f325f8b056d8313c3ea208d10ec582a4418221d4b2827873645bf21fd90f3e85a4b3ec322712d2397d5cc29dcf6184b285594414a17b905279dcbc2fca75aed3b0c200412ca0a5d0fff9bf3cd85e7e890b6a8587504c215350b9a8795412aa1ddd05be8f1542b0209910fa887fd42bca161b1e209051b5ac3080104b2a3184df9e6c2f3f44a098562c21f650e7287b942bca27991462a65863ea215db04c88792c2b02152b39746c586100217f1052e9691c828e5bcf0f4d8266c2b361d8b0bc58212c14561feb0b0d8246c2e3614b51d2ca29843c6a1ed504ea877742b021cbd21e282d3416a209313ea06298610020a5d0a9a8ac6412aa0b7d0ac0826444701826184b283154526a1f350af2890bcb39eaf210f4d6318612ca1fff27fa85d3d28c37e877230d901d90c20b0b0b8587d9439ca1ee50af2902ebd0c309650fdc9e27b90c3566922e76218610020a5d0b4a87a54392e0b1f0b6f8ddc380c316010e80824248c25bfa18b4fa2e83bf431ff10f329010c2a52150ce7d0c30cc116a1e470aa38751c10761e3b0a9d8299c154e08672ec06ee86808e0ab8edd0c77dc2acafaa10bf282054a3418ba18a56aaa83e743c5a104776ce86395ad3a1dac0ae4032743098d3f6d78e863fe20c330be2820942ade789f4cd0852b42d3e15b1058988014180a4deb15d285c1b2b437c3d3a9e796862b620b130f0271686f13e14ad47507e6862aa614f12b2685cb3334396a10fff7a6862aca1f1535df89c831343156506199edfc2d6ad14105929b6bb434315b12d7770686640a1564c0d0c55942ffe098f0f458213b3d43528b0bf2898d35d430b130ad8afa031d431fff43509e27c155a0abecb50c2ab4f13de6a185b885a134d43178d266871a86e08220d8c350c56c48045faa18aa9baa837543165d0b4185e0c3e79eaa1db9092d6b5543477f0ab272a86f8a65680c550c30cc3fb6163b041d878ec294e1e67134a70a862aca0c330a788f7e417e208730f929f1fb59431d1f0a5f919bca675f4a18ab287ffc2d5a1cad0556828fc2d8a098d16c89c7ab71431d8d21a7762862cced7210f967a286100217f1056d87b6c2bb61d8b04258792c29961f8b0a9587d447cb208d1223785a233e4308730b518feb35e431d8b048d73c8617da))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15655dc485a5c116e1f1f0a6f87f7c2ebea5890ea76ee262acad38905688279c2a6e15b704bb85add4b1215d6e9c4c55953b120b630fab855dc2cbe157f0adfa96243d9d9d898ab2a162513121ec5044b874dc3d3e0a5f054f8253d4b130a4305629501b0b1315650f7387e5c2eae1fe70562879e48ca2ed10c4c4c30cc3ffe095104c69809cee02abf17e4487d3c121e16bf0e5f87adc172e169f0edf89814a07664bb0f1f9901db7e21e2f0ad78728c7b5a1df10fed830ec2c768aa1138a820ec14761e3b0ad98b61c2f0e1607043d8799c7099fc8984b2a8c24139e1ccf0aa78205c3bae08cf0fbb829b516120a0304418560c9bd60c2705138589c3c4e0927041d828ec3c76153b059d826ec2cf6177b0bfd85c1c2f0e14a705d38759c29f6160705e38539c10f61dfb0f3382c1c3a7627212c45873652f620a4f05bc85ee4189e15653e45828942fca6f4ac584d0a8c2b1a174f3203b6fc4aad60a4ed184c290d3a12b509042b876dc133e5406ce84c597418661ce305718235c3aee554eda84c30043fe289095a0482f842fc21fe1062482f9c3cae08410ec4829b4f0364f9ac484c30043fe21dd105e887f443f121ed7043b82e0413120a6d33179ea059c12158d055b738262d6a64076df885f5c106eea0906138a88410761dc3052387b1c3f8e14d51df87a8262aca21091bdc82fc4182a165d0e518b5142cc61f3d0be185c643eb21ed92d1dacc842c0e083b051d8291c29aa24e4da04f902548120b9f2a03790262fee4df6d204f3fc4a80e1ff1061985f143f8a0c250ac48727c7b5a17613203b6fc43fb60c3b041782abc10760a3b0a5d85fec2c0e089105ec82564b475cff1aa03820bc14da3dad0fe187f6c3a76083b059d8529c174e09271ef076fc7c7e20964cdf8d973dd1422798d5f8c315c176e1d7f055f8533c14860a6d51f878fc62f726bc2d1f8ce9147b59c3f18419876655be20ab30b598295c2f6edc50d6f8c5fc41066ecf10f6285714178a1717044b824dc3a6e0bf7058f87a7c18be0a5f054f83184100209650ab287ffc131a1fb948908280c11064deb30138309c144e16270f138249c2d8a0a6d041d828ec3c76153b059d826ec2cf617070bc382e9c3ace14fb0b038539c10f61dfb0f3382c1c3a7627212c45a5ec4395e096f2c1882914969254c50ac07b3c7a9e21f970adb82c3c29be157f74d8753c610020a5d7078856a43b5215e7056b8743c2b1e0c6104b287ffc131a1fb9454891fd414061ee53963783c68ca2df710f8b854dc3e3e165f74d877dc7f362156553b8876e42cf20c6105eba5dc4392eb370cbb8c7cbc182ee9b0d3b8c259412a21fb90630a36c516e2d37105b185d5c12eee9b0c5b8c725c2e6eb371846f9db3ba6e317f10ff8825942acab271058487c243cee16b725d69e31c1106158326f58309c144e16270f138249c2d8a0a6d041d828ec3c76153b059d826ec2cf6177b0bfd85c1c2f0e0ba70eb3853ec2c0e16870a73821ec3bf61e670583874ec4e42588b4bd88736461561fd705bc830dc148aea7105eb9f22c2fca1725735085923d4e3163705eb94174144a7c8af938d1f2c9755b27184b2855941066dbb10a5982d5c2b7e46f505018220c2b064deb06138289c2c4e1e270493820ec14761e3b0a9d82cec1376167b0bbd85fec2e0e178705d38759c29f616070a73821ec3bf61e670583874ec2d8a0a6d13909622c18de97b10b77829154f622ca50f9f85635cf6197b1cf5085593cf6397210f9769ec629960acb0ec58212c2b1672a6edd8c20042fe2156574d887b8413c2160126c382d442f0a14c50e6582b2cce8269a3048b85e2c10960aeb0b558e5343aa98db18b708279c2d2e1f5774d8656c612ca73c32b3485794c7c273cefcd8c2b443dce08b70abbba6c618c2e860d4d8c597418661fff0b26a2ac416c61ce3057185d5c12ee1d8f052f87f7c12fe14ff0556bbe442acae86104e78290c158a1e790ee9919443f4eabe10f1d82a9de12208bf0ac68758c3f8608aec558c5fc412ca1565041987ffd6b220a0305218220c2b064deb06138289c2c4e1e270493820ec14761e3b0a9d82cec148e17470a538531c178e087b0b63874edfa620a890f6285c5c112e09370e9b82fdc163e1e9f0acf8317c2c1215090a9987ccc129e0aad063087ee4131a60270b6289c8536620c5521f087cd43dca1deb1e98890bb366309650a4fa4cc4148a084504b7857bc2b1a95a0c998d2d24a98a528d252388f2c9aa1fd31852e820cc3ffee0310f6e827742ec61f6304718538c116614b305ab879dc2aee157f0fae874cc3d9e0a4d0556831843ffe098d04b287ffd60621fb953188f0bc53ba52c71cee85b2cdca20a4b0b2c8766c3f5a0845042e8247c143a96318aa9853c42e59a631840085fc412ca1f650f728de6c969269e95c18bb0c42d1278270ac08562c17161d8b0bc58532c13d61eeb0fa885cd4ac4a17d4f618c20042fe21fff040482bb590621d8b0ac582a6cb84a15810b8e919541739b8318bf89ca94101279a50ec5b20c629960b1b31128234360630c553db28ccc43e69e0318fffb5f443cda1f970adb82c3c29be087f0a6782ab5efa2e860c7e8c5794aeddf7d1f5f09194557c1d7d1840085fc43ffea6510b4087a0415a216d10ae882c243e1209e70a9b85edc3c020c090f048575c149a0aad4688872dd11a20c610fff8263412ca1fb93c63be7449c8e621304f5877ac3b16084b056d8566cf825f9d1852e87ffc2b1aced10fa8a9544299616cb33a087f5c3b160a4b0f2a8728c17360adb0ecd909743bba0c5d0b79873b47231ced18548b2b4418021fff0f9aa3d442bd61deb0bc58212c2e36159b0aa68217411dadd516a6872b4618021fff042a87954cc9a0c5d042e823b439da0a1d546887eb5a9a21735056a85c34165a1ea3047889e9461a9d4d184f5877ac3b16084b054d82b2cf68608d10b79830448aba08f4d468c20cd5ea21ffec468c55943ffe1db9063c8318c3f461da30feb8263418c278c75728a95441522cb50d7a8dc5343c3a) (ReplayFast.packedGroup 6 0x16c504b285595b23299190fd6a0c64182a09151390928ec14f61fb90630a668416761f5f0ab39ed1b0633096504a887ee418c299a10faf828bc62c257c3750c8758cc7c21fc305cd82d7c3b1614cb0e518b2943d5dd9198b36b3e8332331fff0e56ba6c352330a030621825942aca1fff0b628254418c2e9b10fdca6684295a1cad0faf828bdd4320c15048a89c8515021fbb043d875bc14761e3b052285a1c3a0ed56905bcbcaa5c831ea1984b2ad0643ade0a456ab4bcaa42fde14f10aa987cb4ffde1dc6c10cdfa1dd7c295b0de0cc7fc42aca1ebb0fc38725439720c65184087343683315650589854954831e419a5ad85fbb483315b104e687b1c138e15c7041d828ec167609070fc385e9c190e528ad80cc59e4145dd0198ab2859741866a1e9049e8750c29861cc305d985ecc2cae09570fdb831dc191e1d9f0f6f87efc39fe16c504b2855943ffe83e906218290c159e465104a8ba6c418c21fb90a5682ab4395a0b2f0b3cb4e8307d31fff72f4852b42cda0a6d0f5f8263557c2e9b14df082b3cc04e31070b31797a62aca1ea111c2825943ffe16630a53820ec3fb620d91ad68f6b4159e098d74d887ee4155ab3a0d0f4c559551d20c437b748315c176e1d7f0b62859b42aca774f51747dba62cba0c3375748738c11ae1d770b3695c044499fae98f72a93a375d3165d7780879f42fb1eae985d6b0ba4292e0b370ab285b14105e15650b3ca8ba63b1ac6a0e174c5595d9d21679050b85f5c76199ce98f468583bd9d377016a7487634ec8249992b408285ba9d33b0d0beb876359541a4e984b287ffc1616170b0fb2873942bca6a3b205d6a3a618021ff10ab2830cd5362cf890a56a3d250b92b5690ee882f443fa21f890424875dc17020c4104c487adc2d8a757f799482fc412a2091536bf82b841486463b17c29ea04174e17a7041d828ec3b8e164704e382d9ddad2597304398f2c42cc609750aba85b33dad3165d1bac853546e620c7d0b316d5a6ee029568eab4e3f4412c995698ff8830cc3ffeb2690f6287f14104a1f170a4b85fdc3e3e099f05cf8597c3cbe169f0e5687a8502d298a90aa7605a63ffe098d04b287ee5c7420a452bb7b19a414064deb79548289c3bde0a3b0b4392d6b8cd3faa12151877bde55263e105cd8762c2996158d0468a52a4393db2698600825942cba0c330fffad6a416c61ce3057185b8c3b661757046b8763c14be1fdf04bf853fc2c7a1dbf05e9872b4174e17a70fd38319c10760a3b0f1d82cec3fb617bb047d8281c150e1f07055382eec3d423dad13908273c131a1fb90457bd6a43dde0a452b9995dbd1b52151f79548280cc7c20b9b062d941fc3b161e4b0e5a8532c39560c1b0b2587d44c7b60a6f0e518beb42ac6166305a0856342d861741045f973c46fe98da98a788b72beb53caa90ab26d6a63fe20965061987ffdd1521e6d05b685db43f2e0c57058787a7c29be087f0abf82afc395a46514c548533da5520a0326f58309c144e1e27041d828ec2a76170705e382c1c18c21fb90a97a58c4183e08452bb785594120a17797954823bc1626caa98a92856c41809f2a9a4e5919bcb77dd2a984b290a8df3420c1f04228318412ca1fb979d095dbdc952466f299d98f85e9530b9b0ec58532cb0dd94a99f2c921bbc953158d0a9f692a613760bbb041d82cec184e0c671428662a61486a3f0f454c7ffd0e52c0a9505487b3c3fce094f0e6787a852741a0a98521940eb81530c010ff885b8417c217e10ff082f9c112e1697042b8795c3eae08410ec482e5cf0361ea127cd61ca63b3283290b708225c3cae1f570fff8263418c27edaf994c299c3cce083b0f1d82e9c2c4e4deb1ac860ca612ca0a5d041987ffdf4521edd04ee87d8c29c60b570adf82545f8520c613abf9c3ac3f72098d063787cbc12caa6291e7c8f6e48c760ba70bd387e9c10760a3b0f1d8241c150e0a670f838211c9b66c2a122c585bbc123e0aa505f4874142cd6d5c90f35698a63fe215656a14830cbf453fc2904a883184eafe9229561487f3c3a5e1fff04c6bb445554192298fff8765c2d7e0a9f04c6afe83f8531565060a8245449ba4deb361d6b0a63fe215650619bbf24e1d6d4298ac1937ac184e0a270b138789c124e083b051d878ec2a760b3b0bbd85fec2e0e178705d382f1c10f61dfb0f3382c1c3a7697b10e6c9152cf915efc984b282974106642a30446bb44522427edb056e85b742e8608c30fdc9d5fce1d635911e7c85ebc174e17a70fd38f6e410760a3b0f1d8241c150e0a670f838211c9b66c2a10a779162c143e6ae90ed582eadab931d8b0bc58532c39560b8b48a461726100217f104b2855942d021e81056885c243e1209e70a9b856dc2f6e1e7704bb85adc2d8a4aeb3abf8575dde9209513875831843f721fd705ebad3244f12359117c297cb499463cf905d385e9c3f4e7bdb1edc820ec14761e3b0abd827ec120e0a870533879ec3e0e0b670423873649b66c2a10b1b9216c144a537339596d3262b064deb06138589c3c4e0927041d878ec2a760b3b0bbd85fec2e0e178705d3821ec3bf61e670583874ede4e297b10e6c9162c2c6e7c8b05129216bde931565060a82454b3b58f498ab2876e43e2a08150f0a874542cf21e79063c825e417ae1f2f7f24824bc2a5e89910beb822bc182e0c4f063093764105efd490a7baf523fa9316971f186f52612ca1fff0f178285c3b9e098d1ac89d5fc174e083b048382a1d5d420b7905e7b8525f5420a4531f085f3c17360be90ec5982cc29961cab48a4d8f6c3ea1e14984b282de4179e0a456fc47f926140608830ac185f5c2fe20965041987ffc395a1ead0a97bd1243d6617970e878267c11be17bf04bf874242e661cbf0467876bc18c24deb04c69d5fc184e1e27041d854ec2e76170705d382c1d1402a401040f9162cd755f44984578285c9bd60c2705138789c10760a3b0a9d85dec2e0e168705838305c105e1ea133f0878bc908ee5a105bc8313cd6961d2f0a7bbd285bf131dcf05e794f2c96b617cee7c4f0fc43d42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3f9f4d8825942dca3db140fc878ac649eebe0cefcc30042cba1fff0ee6a73e585f2ccf90ea0826a42f521fa906348779c2fce16d70ffb8283c2e1e0a8f05c7830f42a1e0aad5f7cb4be418c281f91676993a303f3096504f298af37df315650619823dc3eb21cfb057d85bec3df6083b051d878ec2a7617bb0ec38731c3b8e0a6704d38211c154e08671390829343fa664f30be974be612ca0a450422b6e8413edc2f98600825943ffe15416e7cc72a5a9b19cf98b26856b519f2ccf99484b536319f30c0104b2859743ffe09a90bd487ea410d20c690ef385f9c2dae09d70ffb8283c2e1e0a8f05c785e0414821ca9707cc559597720a0306218290c11ee1cf77a3ca1de4122a1ea9139085aa42f76083b0a5d85fec568a089105ec61de612ca15650619b69e4144a15250f92827dc148a2ced64bc821cd86f2083b04739926b86f3096504dd85e1c174e1d675b3c85bdd8af21fbb051d85a1c96b61df7242d82a954af328c575f0715e6ea961ea10be3b55a4a0ba0b3b0efb8261c96b5c97985338599c2ace083b051d82cec3d42173b0b5d85fec2f0e16070b43829ec15c24b5b1395877dc90b616f6db3cc30cc10e65a010b038781c1476153b0fdd82b9cfce5da798ff88559418661c95251d85e1c3f0e0847041d828ec3c7617bb0ee38299c3ff61f3b0edd85f6417b20ae10be187444b295f47984b2855942fca0c150fdc825942aca1fff403c827dc148a098d0630b55a5e5522c050efb853c43f4a1585225585a1c506a47cac03cc2c4c2b62e5a10b8387c1c110e083b051d878ec2f761d8705338239c2b761f870bd385d9c17e27e7305e991f2c2ee20a530f3272ee62aca316137a3a7ae4a9861ff104b2855943eb208f70e7ba1ce413ee0a450b1ab56643d420ae16ab4afae4177216f74ecc9ed1c3fa60a670b338559c3c26083b051d82cec2ff61607053db86e42fca17255dd0786e62acaf73905ec8319429a2bb20df5ce62e55d72f738cf5cc5cecee8e08bad75cc7fc42aca0c33755c820ec2f760a673da385e9c14761ffb05ec85f643a2217c33aa07aae62fe21ff104b285fec174e0bd93da385f4c3a2214d10b338559c580a1563051d82cec14f616495e0c857242dee485b05f485894c16616890515878ac3b16084b0e5592ccb31731ff10ab2828942fca17250f92a9ce4a0ba16f74eccacc84f68e083b0b338559c2e760a3b059d82b842c0e0a7b5dd07dce62aca4a3b0e4a9ed1c4c621786d39ccb015ee421df6c39cc55941626c3210a9299f0b367315650bffb53642aae0a770f478777c17bed6d96f6c85b1412ca15650bff87ffc12a2f8391ac8a92a4174e17a70fd3820ec14761e3b0bdd8241c150e0c2705338239c3cf608475d6cb1b644e4216cf0f50826343f72172f7cecb55a5fc72152557507f8e62aca0c330bff82bbc16f2a4390f0fbcaa4c7c20b9b062d8762c3c9614cb0e558592c11a21f51060898f6c10de0879591c87c945b82c238d91cc559418661c956e1c8299447f1c2398ab2830cc2fca1f254f90770e63fe2156506198725418ca0a650b24912ac10e616b110e6978eb4873156525ad820558541f83984b285ffc1406ced90ecc87ee43d42172f0b2e85ffc3ffebad904c6be765aad2fdd90577bcaa43c3e15530a78b1f64174e083b047d8241c150ea3d905bc857f51b51c7d98ab28597417a6151326ae827f42bfaa3d9041d826ed3db20bf1518082335b14247cad1ecc241c150e0b790ac27f7662aca165d05898549523b20bd30f29935743f7ae5a10b8387c1c10760a3b0bdd856ed7db1f9d984b2855942ffe0a45042282bbc3c3e0b130a928554c17a691d985d38319c10760b3b0bdd82eed7db32721575077b66395a1ffecf6cc30544e422931260373b662aca17ff0b6782b158db1d6d98ab285ffc2d8ab2d9636cca09cf726ccd90b2e6eb6769b24880ed6cc5ffc137e15650b62bd3642ffed2d9596cfa6c42d9dd2d98b2e8f6b43fb6163b0e9d820ec3c760b3b05d38799c124e3131666cc7a0c3f061f3cfa6cc2ab43ffdb4d998caaea83a9b30c010ab2859743d16d019054a87654172a17950fca82a5c3d2e1f370a5b8303c2e3e089f0e6f82b7c13be15df041f830fc3f021641041e878f48ca2b0190ab2ae6656ab20a0306218290c2f460b4f0b629b8bc2d6ae39904b2855943ffe09510630ba6c43f721cad055687d7c145eea19048a89c842d528a810bdd820ec2976177b0bfd822445f49b559b71785ad429ea1d8d05c6b8e642aca16f10b6287a843ffe815958ac87d7c155aabe17df06c5662c9a31617f2c9ed1d54b27fef053360567f5d20964ff2cc30cc174e17a70fd3820ec14761e3b0bdd8771c14ce09c704138211d173216cd1df885fb47c4a087304858294c3a59aa5984b29ed1c449a17d361908299c2cce15670f718294c2aa61d6f041d828ec167617ef0e7d85e1c3d8e1fc705c38531c178e0a7b0fc2a2e6462ba16cd1df885ec42ee2092d0f248f894394a1e650e518598c3e1a16c30548852e43eb20a6943cc8762c867a30630f12b6a643bb60bdb0bc58212c399615cb0535b2e6416a1879984b28532c3d96086b0fa882d4429cacb998b088a82317331ff10b58857c42c92089d059678e66295af71974d8a6f8414daf0910faf776662e4a2cd6ceccc2e9c2f4e1fa7041d828ec3c7617bb21c3756662aca0c15048a89c8494760a7b112a9ed1b733315656b8c82d3c14860ac50fd6bc2643ffe1ea1594c82ab43ebe31612be18758c145e1fc30be192e1c10761cfb0bc387c9c174e17d33da38294c2aa61667051d853ec170e14c74d4c76a664d6a1ffecd4cc55943946dfa10acc87254e08e1f58d94cef2655a42abe105af87d7c62c20a2f0fe18758b7933c4990b26bc24416be57870fe9828bc3f861d630e53828ec3e8e08271ec77126612ca1f5f18b095f0c3ac61ca30f5785ee537e2393b05177c2662aca0c33060a824544e424a3b0bdd829ec2fa61fd3041d82cec294e15670eb1956042ac5f719d5f0856b43ebdd7198ab2876655232) (ReplayFast.packedGroup 6 0x80104b28297410661fff45d285d8c11c614e30a59879dc2aba1f5d1b2d91d544b9e175b0fad8236c29b61cdb0ec585e2c10960a4b0f258562c13961f2b06358566c17d60c2b75f0831745e361f350b9a87bb42caa15810b9887484b0aa0a590a729ebc3174bb10504dba50948391d3a5ced2b0e93274b1ff70b8782e3d9c09c3a58bff87bfc14ee1f9f053fa44133b4bf8256412b536412bee584c6d2c5ffd154ac5a56cd2a56963fee1f9f6a6c8257b8b4b0c010bff82505790a1d56ecd2f26942dae170f05c7a7113934b17ff68d282f7da9b2163ee8d2c5ffd3d4a1eff053b829fd388981a58bff826fc14daaf855ac267a962acab3057c12b5365904ac28566c282ddc2b9e17770bbf8557cfd0e64070e62a6f84bc5edbf10b378a6f4295d8aa58bf88234d054a17090f84879dc3b9a1ea1204360a97394a1ff70b8782e3d8b099ca58bffbd2943dfe1f9f053fa0613e94b1dcd0ab2820cd464a0b630a59872cc3eae15770b2f820fc2afe1cff0f67ae0943cf2095104b285594398a1dad141391e0c3d423dad0bb0879843fb60c3b0b1d824ec10760a3b0f1d854ec137617070bc38291c3d8e1f270a5387a9c29ce087b0f3382c1c4e423c012cfb85ee418de74fb0f9768c97fa4a1d9f0fdfb1613fa4b17f10ab2820cc3ffe8c257612bc0943d8a09c50ae28225c3a6e1e9f052f854243e66094f0f3ca0894485e085d054f85594398a1dad141391e0c3f9e09651ed685d843cc21fdb061d858ec1276083b051d878ec2a7609bb0b8385e1c148e1ec70f938529c3d4e14e7043d8799c160e27211e00853d4a8f674fb0b8e825bc395e0a9b0b2285ee47b0982258f4d8762c2b160b9b4df08fe4bd84b41c93243b12443d358c258b8f8737d8b09b4258e7d8ce95252194258f4d8762c2b160b9b75f08fe4bf04bd4d905bf6e09614ba08330bb18238c8eaa15bee412f53643bfd8825ea6c82bfbe04b09650fffb40963e16c584c812c25943ffeffc50a5685eb5dd09ffc584b2855942cba0c330fff8254439521e8d0fdcb2714292a0c15048a87c544e4224dd0bdd87eec10f60a7b041d828ec3c760b3b0eb385a1c3a0e15670f50bd2a4295e99a131f082efd950a8a8504f782de5594214f17c42826143bd20b530ba98596410e61f3d0b55831cc2e26084b369d82b2c7cb1c9c58ab29033c1802156566c882efdf58a0c61050a8f005e95216670f3398f8414761e3b0b438741d43428a8504f782de5594214f10b4282285b909fac58b26bf5142c6a0c617a5498f84295e8f456962856c5a281d2c58ab2827bd594214f1726285eec18f6083b0a9d826ec2f0e0bfb05f8872542d6209b10bd2873645289e4c58ff88559418667c7f05f88c574137615bb0edd820ec14761e3b04fd8241c150e1ffb05b38211c7bf21c95043985e943f4a17c30e6c8592575d25c86c7a2c30042aca0c330bf2854942e4a1f2504f7ab28429e2617f24bf826c41076173b0a5d826ec2ef617fb057082284980ef4850f1d82d4c74a9fd4584b282115250a1d1f0ad8853c417e2315d04dd820ec2c6a0c6144d09e5134a8b09650bff87ffc13fe1d5705ef87eb43952a9458600825942aca17ff0fffad614142a15150a4a916f414ce16670f33820ec14761e3b0f50826ec2e0e0a470b43858ec3a0e20d972c287a343f720aad04dfbd2a4c7c2e24572d082c4cbbb615b14ac282d042942c120f122c25942ffe0aef05bc8291496b6f2a90f0f671162ffe8c450b3bb0be42eed8c458ab285ffd908a080f0f8785a3c131e178f0427a068411ee0a430f3c9dc05508b1fad69027211612ca17ff0fffb3e1413fe1d57042f82f7c2cfe08ff0aff85b3c3f5aaf850e54ad6135f0b3de722de73e162acadd851484b5365660abc8566c285bfc2c7e155f0ae78a0e4398ac3850b1aa2e15970b625739fd62e16fd0e9be12f17a6fc5e1220bbf104b9b7eb870b14ad0ed69fa1df9220bbeeec2c25943ffeed85ee7c85dfb5b0bd4d90bbf736162acad4d90f3c8573b6b0bdad90b26a6ce32b0b5c150b2e796163b32bd04d2c2d08057141c5859c87b3a130b0b1fff0b46aa6147b6273cf152e9d10b530b0a5d0515878ac3b16084b04f587e2c3f3635dd3a219061b030b09650fff872a55a429be113257ba163b321ca95e8273a1612ca1fff0e5487a35ad0b1ea1132565a163fe2165d0fea87634f59e17550f9e85c8c3a1a090d0e9487943950b15b1411062a1612ca92850b27859142b9d928584b282514148a09eee142f53642dfd82858b58826c4c385bc85ea6c8735bb90b3c014e42c30043cce315d0f1d857047651f4858fff85ad5120a14ad055682efd9e0ab8850a577e2173db21564dc42c559417e209b10b5882245410a17e5050a85e947a0a7c7f226e87363410b156506199301c959e1e3b0a8a87c943cce506f043973c162aca1ea91ad68758414c20bf1061d85ac4147661c30b4387e943b09db058fffba6c4131ab900d582e3644d539cb058fffa2c162d5ae9b0f982caf949a9db305ea6c82ffba60b084f40d09dc056009a30584b287d9439caa5792bb76f41612ca1fff44828742c3e16f5050b46b3813ea0b08010bf885ffc3ffe81050b46a08642da215d10f9b856dc3f6e0a7705bba3445c1e189058fff87a35620ba1057b02a44179c0a8105410c684162ffebe05053b604162ffed6050aab6f8179c0af6056a6cb581416ee8218e702c779c2dae8218fb02c31844c95b605cb0282593ac0bd4d90a6b658163f7217510a6582b2c2d961d8b04258292c17360adb046d98f0c3b365be15902f648413a5d2058469b2fe5400a82050ee6a73e3040b0c0104b2859743ffeccf904d485ea43f521de70b6b87fdc141e170f054782e3c2a1e1ca904c6ba6c557c208f74df0bc2443eb2594f0f077c017d7c25da8d802c7ffc395a0aad467c8543b400b0c0104b2859743ffe1ca96a6c826a42f521fa90434831a43bce17e70b6b8275c3fee0a0f0b8782a3c171e17810520872b4155ae0f90a8772fe6111a9df8c5fcc76743d366b450ec58562dd7c1)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc30e518258c142a1515506a644d7426a1fbf312b684d62cba0c33524a8750c29861cc305618323d8529ae35f5eaa40d5046a390f041985ffca00ee235551a8750c15660a57043b821fc3efe14ff460a6a8d7606aa2352343b5f557faa1ed77a5282adbc46b1643401a688d62fe20c89601a608d62ffe1f9f0b218e43d4fa99c358ab285ffde7aaebd5481aa90d43a6e1f9f052f879e57fa9a435dc1a876dc10eec585055b6e0d62aca390f3d4391a1dafaa1e795fea853fd606b097f7812822fb206b1ec504cf82e7d3e29c035e2c28265b006b17ff053fa5f537fab1ce11c87a9f54f50e46876beab6f543a86c585059f75f562ffe97d58fbfb16142e7da7d58b8b82fdc163e159f45528527bb7ab7a872343bbc53d7ab0897042b8795d8b0a1596f9eaf4f54721ecdd4e9eac55942ffe1ec50f8b8525c166e17f70f8f8267c173e085f0f3cbc2539bab15650bffbe7542dc21ee70fcb8595c2aae17570f3c9095bf3ab17ff4baa827fc3aae16770f4787e7c3bbe0a7f0b3f87dfc11fec1d50edc97b3b83ab1ff104b285594186617ff0e62879842ec23dad0fed830ec2c761d3b2f67820ec14761e3b059d82b942f72167b0e7d85e1c2a4e1d7b0b03821ec3cce092776ca85cbc10de272104dfafd5569aa17e50f9285c9410e616493a4387274c7d1b4d58ab2830cd81aa88d5063287255d1aab0d50eb9821cc101663e8f46ac7d642b720aa31080623563fe2ff550b246c3562cba09590b8c8e2143e79a0d58adcb03562ca274877faae0a1459adbf558ab28597418660823061187cf410e60aa30b8c829945a9997558ab2879e5152aeb5579aa879b410ae1db704bf9095bd6ab08970e9b87a7c14be4256f9aad401d46aa1e57043b853fd4929a355860087fc412ca15650619b455417c217e10ff08204414920be7046b85634bd9e0ae50bdcbb654142e1e1705cb87f0cf4fa2fd5354791c3c3eaa1ded053293c03a2abc1550f6b8763d4929a155b82787adb82ab09650ac6b5955492a3dad0fed820ecbd9e14a70bdc822bcda9e0a6eeb2ac30043fe209650ab2830cc3ba20bd10be887f4410921d772b2187314bd9e0ae50bdc85f5c106e1fc35a128728c686a7843128d8529c394e083b051d8281c150e08c70ee38569c14ce1ffb0f838271c3a4e09a705b38f005ab2a09590bb4823a4146e8d9576ca87addfb2a16d969caade5410e61ded05799aa3c299a0bf1060a856e43c1a160d05966de562aca0c330fff856cc14ca22d5064985a143be21e370f66823b418ba159b13ce8212c11b67d7ce9cac30cca10e0873064988b543be209ccfecac55942d720c150ed682fc3db2b1fff51f2b6144e8858d958ab285f9415b25a3aeacac55942cba0c330fff9153c3a3217190f1b87cf4117a279d042e83174143a08ed5b4a824542fca1f250a9282fc410e6e3210ed6828b44cca0a930b86855f42e721e750fec6da561866256b15a2830e43ff21df10b9c82c343cea172d0abe85b343ea615b3054962a5612ae0c771ed687f6c107614a70ac689d2b852b15650fff82d642d5a8585059f8f6b42b1a1fdb041d85fec294e09630597854545689a49584b287ffdde2a17f70f8f82e7c2cbec8e50f85a7c54c4aef0958f508e43c12ca3dad0fed820ecbd9e14a70bdc820bcda9e0aaecf8af1614393def158ff88259418661fff630a875b416da1f6d05878537c10fe157f05c4ab6143e16390f312bb2c53562b9be12f6772c562aca1cc50e70b58542b1a1ea11ed6879842ec214e10fed830ec2c761d3b041d828ec3c760b3b0bbd873ec2e8e14a7055d8581c298e1dfb0493b7854157ea9150ae18b6eb522b15650b2e87cf52c2a22d70b919153c3f8615630586857a4142a21b50f287785612ca5a471138ba2442a5e17b90fe18d0d4175dd615c6d2854fb2c2b165d0b918200c1219c615840082975942a1e957b32a68563ffe16ad550ac7a847c31ca15de0a852b5a42a1ce1460a7485639c215650e62a7793442b17857e72708566532368d53507f0562f1a91e4de0ac58d4e126f7e5460a85594398ad414c60ae209583cacde50e9f7505612ca1fff292ba40541616170b0f8587d9439ca1ee50af2ad995a9b26a3b1462852fd37c240bac80ae00556ccad4d94f52852fb002bc585104b825943d4259f70bdc826bc2c5e625714de7df9612ca0a5d041987ffc13ba08b3641287c2ca4ae8aa50f9f76f962b161f8b0b258762c10961e4b0f4d85d6c3db60c5b3a21b779347cb22712d23a6f85d3ca37cb362377797640a15d2cef2ce43da9b21dff65c27379612ca15650fffa20942d5adc510e67879e525ca17b90bd7874bc3f86209727097a7963ffe09eb0f4d85d6c3e6a0c5d0f268574b23cb20d921009a08499a1c1e584b2855943ffed6e50e8a872a54b0a15650fff85ab5b8a21cc50e6775b9612ca1fff0e5487ffc2d5a15654d72997654b0adc50cd72c5594399e1e790fff87a34c4aee2e50e70a4b963d42710ef172c25942f7217af14de874bbf9cb17ff41b2852b589ca1ff7040785c3c3e1e168f04c782e3c2f1ec5852161b4c1389cb17ff4472a83943d8a099f042f8597d8b0ac8e5ea6c8557b11cb17ff044b8215c3aae1f5762c2af21341cb17ff0fffb1d943dfe1557053b859dc3d1e1f9f0eef829fc2cfe08ff68b2857fd188a1cad52a271d96721ef8255b32a8595020ab3056142b2095a9b20b77051f858fc2eee177f4622876643b9a9024c1b2c5fc42ffeb5650b8487c242dae0a770f3bb1615eacbd4d905bb6d59612ca17ff0fffbc5942f2e1d0f0b878237c14fef825046982514119e1ce10b46bd293e2cb1fff0f46b0593a2cb17ff0f7f87e7d8b09a1658bffa569382cba6654f32b5a1417ee0b1f6d32679962ffeb6656d328283c3bbef665ea6c828fb6ccb17ff04d487a3da9b21f8ed332c29743dba09dd6d327e9962cf214f6dd32cb4d410b1da658bf8858d5a4ca088906448779c16aed6854082749962fe209650419a3695274ad3a504a285c0d68ca09c50ae28317c18c209650fdc9934368cb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9454f3a8733b169bfd4d69a682ddd7a99d34d84b2825157a9a09e70f9baae34396dfd4d8b5aa88537a9b8d4d0f8b85fdc3e3e165f6626b23931a9bd94d0effb16956ccaf70d0b7f828fc2c7e177766c8ae537c61a15ceeca6c2594128a894d041fb25373cea1ecec4a6f4534152eb14dcf3a87f9ba29ba14d064787b7d9899a14d8ab2b9934111aee4d0f3c8753c3eeecc4cf726ed934152a1697045ba21d43a9db64de2c2856342c1ecc4cf326c55943ffe8a4d662682f9c3dae0c0f0fbb879e58c2ab00d4e74629362aca1fff054a85a5c116e1d4f0f3cb70358c29824d84d48779c2dae0a0f054782e3c109ecc4d8fff82635dde9f44d86008597411a6b6657b86b53642f521fa90b6b8203c141e0a8f0b4782e3d1099c84dfe728783b109b15650fff858d52f22e9b104c68280c11eeb70d0f3ca7ed43eb1df8d84b287ffc395217ff79c68279c2dae1f370bdb829dc3ceef56504b2b21d5571a1d990b8187ee418c25400d5c6c55942bae1e79683a7ce362aca0a5d0bffa3035a31a1edd04ee82d5c3eae157705c78597c107e1cff0f7fb20946cb6175b046d8762c1096158b2328ba635b31a1e794cc67663708ea998d95f287b3bd31bb18d423a87b3c12ca1fb92ea76c6363b72684ee8c6c20042aca0a5d0bff87ffd591a098104d4856a43b5215e705f387b5c2fee0c0f05878223c191e1e8f5b328234d551a1f770f3cbbc55351b1e8d77fa8583b551b1d994146b16142c1e1ea16146ac0343b7252c70fcc70a365a6a4e2ec146c22342aca1fff0f468583df4cab00cd646c5ffda21ac5a57b86bc2342cee098f042f8777c17be167f0fbf823fdb11b15ff74d885ffc2d9e1fad57c2b6b63e11bc08d04078283c3e1e0a8f7786b1433811b88256a6cbd99591caad855786bbc362b1abb0cd786ec5d4297dcf0de6c2a92542b9df70d8ef3a04136e1ba70d050782a3da4ca1e0ed386e2095a9b2f6656932852fb761b850d4186a2095850a81056a6cbd99522ea163f7186ba6c42b9de30d8ab287ffc3cf2a6f4c186c30042aca165d0bd487ea43bce0a0f054785a3c109ec50d663a879e41486bfb50fac7143762ea1e0ec286c5595921a1de7050782a3c109e0ac5663a72437104a81057b32ba6c44809d10d8ab2829742ffe1fff0469ba83415ba1d43052b8795c10ee0a8f05cf8277c10fe1f7f60f2874fdf41a1d990f3c826359429fa0d8ab28733ccbb2fc156e287a836100217f1410682a043dc209e10ef382a5c8ca2b6056106ec1d43fcd820d8400829750feacef4ee06c7a35601a1d5ef606c227c16becc0d8ac6ac033181b165d0bff874f4167a0b630bab8763c3fbe14ff04ffacc1411a6a80d74d88273b501b1d994f3a7203612ca09457806e79d4139db00d840082595cfea098105f387b5c181e0b0f77fab7fd6128a9e750fbb7bfd7f82a1fff04a88263508ea1f77169a83184885de7f584008297577ea87f58f4a919455429bbf586008597543ea1d9505ca85e543d2e14b7056f87fc412ca1ea1232897b3c15ca17b976ca828bc3d5e1f5f0fe18728d73ea3c0104b18529c394e083b051d85eec118e1f4748fa6e7d63fe20a670b338559c10760a3b059d85d1c298e0a7b48faf3c84fc5e1d0cd0fac25955dea0ae55f7a7fbd6131aa494df7ac7ffc131a9ef58f5097b3bddebabe1558a6bbd71deacef5a328bb6531debc6f5062b82eddcdea96f5f4d88533bcdeb1fff537ac263508e9c6f5f4d8be5d526ea9e750fa78775c18021ff104b287ffc131adbe5558a882942f721fc305278728c4a36dc7557ba8798cb3867dc30a538729c10760a3b0abd823ec140e08c705338239c3cf61f7b0ffd8591c3e8e0b671e00b7dd47cca2d5505a0b3c84138257db0b249421c2ca27bbd5e9077dd62aca17e50ff29d6bb5eeb15650ed6972fc12c67edf0a538729c10760a3b0fed855ec11f60a0704638771c2b4e1e7b3d2fb76643fe216492cde9aebb26eba5750fa782d548d9e2f010ec18320d92420c270b13820ec3c76177b0bfd8759c3bf61e674b908313b4aeb164315caa85558429f975cf3a8205b72ebee75563a765d77cea1ffeccbac25943f722539396899344782a176ad8bac7ffc2d1ada64c8baf53642eede175bf8690b347e62dde4c0bac5974167ab304df3ac2a3518eaf004cf3ad194560e9ee758bf88259414ba08330fff8562c17161f8b0b259cb3c3b16178b04258792c2ed61e9b0aad85d6c2d361edb062d96f84dd8615d304e9877751a42a52104c992fb41425dc758ab285254e0de2720d63afaf855609cc75f4d8823db18eb158b0fc58592c3b16084b0f2587a6c2eb6b874c23ac7665de29f8758eccba1d370eb1edb062d96f85bbc9e875e30ab41d590ebc5850e5b621d62e6e08df778a6c1d63d4297b4e83ac5ffc15a215370adb87edc14ee0977292b6fed639f633a52ca767ed639f616fb041d878ec14ce0aa71e0085634a68597b58ab2820cc2ffef3b505b1852cc39660b570fab855dc39fe1eff0f3ca9253e76b17ff4e1a8280c2eb21559571a8e43d5b6a08970e9b8767c3f3e0a5f312b6b6d62ffe5007725a827fc2aae1d570b3b87a3c10be0a7f0b3f87dfc11fea9b5194c8c0050a41a9b584b2855942cba0c330bff879842ec23dad0fed830ec2c765ecf041d828ec3c760ae50bdc859ec3d8e17270eb3875ec2c0e087b0f33a8f942e5e086f1390826fc3b5aecb5055185a8c3c86087305de85ef42e261f250ef682bcc2b9a88d5606a828542be22240f65ac5595696a17e50b929d21c2b71b4b58ab2a235581aa270cf25aee2d53e6a1f17059b8797d2269b8b5860087fc412ca16e10bf087f8417ce08570f2b8255c11ae47830513828ecbd9e16070bdc8f13c3c2d9f35c79a87b9c2cae1757312b63cd63fe20965799a821243dae1db7043b831dc3aee47830ac697b3c2f7217d7041b87f0c3946251af99ac25942aca0c33489a876cc3b1e097f0a7f856343cc217611ed687f6c1876163b2f67820ec14761e3b057285ee42cf614a70b03821ed47ca08af053789c843b7e) (ReplayFast.packedGroup 5 0x17ff0b9e82a5c3e6e171f0e6f8277c2bbe0bdf041f830fc52121565580ca31b358db1fff4582a4ab318db09650fffa4ab411a61f0b0b56b1615d819c46d8ab2831b54b0a0895040a8785412f20c7921008258441b21fdb061d858ec3a76083b051d878ec16761e47055d8531c168e09270ec69c33c156a9684dbd6c20042fe215650bff82b44161209e70b6b854dc3e6e15b70fdb829dc12ee1e010604a96b42bae6d0d4956a56b54b0ae5857ed6c5c0c8ca209650fffb88b5255a1f0b0fdc83184919a73e370ba656b63ffe16ad4956696b62aca1e7904b287ffd255a1f0b2328be1d3d35b09650fffb4095255989ad84b2830cc3ffe1e6d0fd987e5c18ae15b705db82c3c3e1e1e9f0a6f82b7c10fe0c7f0abf875fc395215650fffa4ab5f55a1e7945828533bf55b09650fffa4ab411a61f0b0b56a5bd508ea088d0b46ac0342a7d92ad84b287ffd045a0c010ff8855942ffe1fff7116a2cb43dfe09ff0eab829dc2cee1e8f04c787e7c10be1ddf05ef829fc2cfe1f7f047f826fc2bfe16c505368a4256b0a81a50e85828542a2a149522de85b3c14ce16670f338559c10760a3b0f1d82cec1376167b0ebd858ec14f6e9b10e56aacb4b75e16490bb88ce3d3909ab2d8bffaa5142e7d8b2d8b1ab78b412be0bff0bbf82dfc3bfe0b77057f85bfc147e155f0b1f85ddc109e1cd70fc7b54b45212b94cea96c766412ca15650fffb88b412a21ca904c6ba6c418c21fb90a56872b4295e16796d8285ad502b2f4a94812bf534c7c20b455650b0683bc5b1565711687a2d645accf904d485b5c3fee080f050785c3c151e168f05c785e3c2a1e16c5053690b0d600ad2050521b8fe411edb22d84b287ffc3e1eed84f116c7ffc2c9a0aad5e16608b63bce1ca940826f0b612ca17ff0fffa4f343a161f0b0f72857943bcac5a55b32bdc3542cac02d0b6b8203c141e1f0f054785a3c131e0b8f0bc78213c85861565663a82b141486a844e016c5ffd679adfcd441287dfbbf9b465153e6a05d5eacad4d97c12a45d5904af6650b1fa8c159e19a7cd8bff87bfc13fe0a770b3b8217c3bbe0bdf053f859fc2bfe1fad5ac26cf362ffec285047f64f362fe20965041987ffd939a09c50ae285c5c126e0bf70ffb82c7c2e3e159f062fa673411a61ca904c6be73532ead9ccfce6c2594128ad9cdd83a8253b339b09650fff872a542c9c9cd8bf8820cc2ffed2cd04b6855b42f2e09b70e8785c3c11be1cdf0bdf829fc3cfe1fff0f508a425f04a179d046987a6c2b361d8b04258562c173616ab046d91945e59a1d9979da72b368ca28bf90fff7cb36119e2335798274b3612ca17ff6fc685e1415ca16e57c6687bfc13fe15570eab829dc2cee1e8f04c78217c3bbe0bdf0b3f87dfc11fecc4d6c467e3362cba88cd0e9e82cf412eeb3050469b2033119b09650ab2830cd8e9a1fb30fcb8315c2b6e0bb70f8782b7c10fe0c7f0abfab615fa9a08d304a2854fc299e1e79524a822356019c74d84b2bd135049a8b4d0bdb8277c15fe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x92ad0f8582795959987ed84b287ffc119edbed8e54a55b337dbb5ed04b2855943ffe92ad6536ab7b43e2e1537059b8203c2f3e1e5f517685b94128a154f0f3cbfbd35bdbe5ed0bab825dc52129f6cdaf6c7fc4189208d772f6c300412ca15650fffa4ab411a61f0b517685e142dca09457ea6afbb4128216e104f38255c102e15970f3c8563577e9beed8400825943ffe92ad046987c2d94dafaed4b7682205629996ede536a7db415a21fb752d68575bf5db0c0104b2859743ffe92ad0f8585ea43f5208690ef385b5c2d1ea76d642668bb6521208010bf8adeb5f1da1de70b008282581da09650fffa4ab411a61f0b6536b13b4131ac20ce276ff6b5255984ede536b11b3f1db17ff54768203c3e1e9f6d04c76a3b7a1da17ff5876ab1b42d9db0ed8ecca55b3a1db89ad74d8a55b42a9e9f6ce076c25943ffe92ad0f8585ad562e99f6d860085975fada17a90fd4821a42d1e178f53b6ba6b43c1da76d8ab287ffd255a16ad75b6879e5960a08f6f5b6c25943ffe92ad0f85826342b1a9ef504b285ee42dee1cf70fe19930bfadbf56d04b287ffd255a08d30f85b29b558daf00cfab6f65b558da0acf4ab6c25943ffe92ad046987c2d94da098d583a765b742daac6d04b287ffd255a08d30f85b29b42d5ab1754f3a85d3b42db16b50ab2a4ab411a6fa6d0edc879e51cda46510f50bcd031cdb096549568251412ca1fff495687c2c2d5ad9755cba7e9b612ca1fff49568234c3e1616ad6606729b62cba) (ReplayFast.packedGroup 3 0x9370ffb8567c18be8d1d04a2825943ffe92ad0f85872a532e98d1d84a782595b7da1ffeea8ec25942ffe92ad448e87bfc14ee098f053f87dfd45da16e504a2a55b42d9d891d8419b88b5135a961d0ea182acc14ae1e570bdb821dc151e0b9f0a7f85afd09da09650fffb29b43952098d460a658761066c81d05b1852cc16ae1f570f3b855dc171e1cff04b2855943ffee22d495687c2d883a365b0bad8762c14563db16076ab0743cf230b70f676b07612ca1fff7116a4ab43e1630b70fffb29b5fdea1ecee20ec25943ffe92ad046987c2d94da16e504a2b2533903b17f104b2820cc3ffe92ad046987c2d94da9bed04b6855b42f2e09b70b87bdfb42dca09454f3a8233befdb87ed5636825943ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17f70e8782c3c111e0c8f0f478563c3b1ed89d0b72b7fd3b13b92ad4f8e87ddc2e064651404eb4274cb0eba64e84ec25943ffee22d495687c2c496d809d84b2827947b623675042c67c7612ca15650fffa4ab43e16ca6d0f3c8a425351af874f38ec200414ba92ad758e87a54163e08df2328a6853d63b17f104b2820cd255ad51d04e2857142e2e) (ReplayFast.packedGroup 1 0x7ffd255a16ad04008259414ba17ff0fffa4ab411a61f0b6536b9c74130209a90ad4876a42bce0be7056b87b5c17ee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| neg 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 73 ||| 2 ^ 137 ||| 2 ^ 153 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h73, h137, h153, h207, h215]
      rfl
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b103 b107
